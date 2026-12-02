/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.IPFunctor.Free.Basic
public import PolyFun.IPFunctor.Notation.Common

/-!
# `do`-notation for `IPFunctor.FreeM`

`IPFunctor.FreeM P s α` has a state-polymorphic bind:

```
IPFunctor.FreeM.bind :
    IPFunctor.FreeM P s α
  → ((s' : I) → α → IPFunctor.FreeM P s' β)
  → IPFunctor.FreeM P s β
```

The continuation must accept the per-leaf post-state `s'`, and a standard
`Bind (IPFunctor.FreeM P s)` instance cannot express that. This file plugs
into Lean's extensible do-elaborator (`@[doElem_elab …]`) to make
ordinary `do { let x ← e; … }` blocks elaborate to the right
`IPFunctor.FreeM.bind`-tree, threading a fresh post-state through each step.

## Main definitions

* `IPFunctor.FreeMNotation.isFreeMMonad?`: recognizes the monad `IPFunctor.FreeM P s`.
* `IPFunctor.FreeMNotation.mkBindUnlessPureFreeM`: builds the state-polymorphic bind of one
  step and the rest of the block.
* `IPFunctor.FreeMNotation.elabFreeMExpr`, `IPFunctor.FreeMNotation.elabFreeMLetArrow`: the
  overrides of the `doExpr` and `doLetArrow` elaborators.

## Supported subset

* `let x ← e; …` and `let x : T ← e; …` (single-identifier `doIdDecl`).
* `let _ ← e; …` (anonymous bind, the simple underscore form).
* `e1; e2` (sequencing).
* Terminal `pure x` / `return x` (uses the existing
  `Pure (IPFunctor.FreeM P s)`).
* Plain `let x := v` and `have x := v` (non-monadic binders).
* `do { … }` nested inside an `IPFunctor.FreeM` do-block.
* `if c then e1 else e2` and `match x with | … => …`, *provided every
  arm lands at the same post-state*. This is a structural property of the
  extensible elaborator (`if`/`match` produces a single `m γ` for both branches)
  and cannot be relaxed from a `doElem` hook alone.

## Unsupported

* `let mut`, `:=` reassignment, `for`/`break`/`continue`, `try`/`catch`,
  `dbg_trace`, `assert!`: all require typeclasses (`Bind`, `Monad`,
  `MonadExcept`, `ForIn`) that `IPFunctor.FreeM P s` does not provide.
* Pattern bindings in `let (a, b) ← e` (the default desugaring uses
  `Bind`).

## Error messages

Two custom diagnostics are emitted when elaboration of an
`IPFunctor.FreeM` do-block fails for the common reasons:

* **State mismatch**: when `let x ← e` is written at a step whose
  pre-state does not unify with the previous step's post-state. The
  message names both states.
* **Non-polymorphic remainder**: when the rest of the block forces the
  fresh post-state metavariable to a concrete value that the framework
  cannot abstract over. The message asks the user to pattern-match on
  the previous step's response or use `IPFunctor.FreeM.bind` explicitly.

## When the constraint bites: alternatives

Because `IPFunctor.FreeM.bind`'s continuation is universally quantified
over the post-state, only *polymorphic* tails compose. For chains where
each step lands at a concrete state, see one of the parallel notation
files:

* [`PolyFun/IPFunctor/Notation/Indexed.lean`](Notation/Indexed.lean):
  `do`-notation for `IPFunctor.FreeM₂`, the two-index variant whose bind
  threads pre/post-states statically with no universal quantifier.
* [`PolyFun/IPFunctor/Notation/Deterministic.lean`](Notation/Deterministic.lean):
  `do`-notation for single-index `IPFunctor.FreeM` under the class
  `IPFunctor.DeterministicTransitions P` (defined in `PolyFun/IPFunctor/Basic.lean`), which
  specializes `IPFunctor.FreeM.lift`-style steps to a concrete post-state.

## Implementation notes

Lean has two `do` elaborators, an extensible one and a non-extensible one. The extensible
elaborator is the default (`backward.do.legacy` is `false`), and no option is needed to use
this module. Setting `backward.do.legacy true` selects the non-extensible elaborator, where
these overrides are unavailable.

Other monads in the same file still work: the elaborators check the expected type and call
`throwUnsupportedSyntax` for monads other than `IPFunctor.FreeM`, which falls back to the
builtin.
-/

@[expose] public section

namespace IPFunctor.FreeMNotation

open Lean Lean.Meta Lean.Elab Lean.Elab.Do Lean.Elab.Term Lean.Parser.Term

/-! ## Monad-info detection -/

/--
If `m` is (definitionally) `@IPFunctor.FreeM I P s` for some `I, P, s`,
return those three arguments together with the universe levels on the
`FreeM` constant; otherwise `none`. Called at the top of every
elaborator override so that non-`FreeM` monads fall through to the
builtin via `throwUnsupportedSyntax`.

The single-index notations of this file and of
`PolyFun/IPFunctor/Notation/Deterministic.lean` share this detector, and therefore recognize
exactly the same monad shapes.

The detector runs `whnf` at `.reducible` transparency. The `IPFunctor.FreeM` head is a plain
(non-`@[reducible]`) `def` aliasing the primitive `IPFunctor.IFreeM`, and it therefore survives
without being unfolded.
-/
meta def isFreeMMonad? (m : Expr) :
    MetaM (Option (Expr × Expr × Expr × List Level)) := do
  let m ← Meta.withTransparency .reducible <| whnf m
  let fn := m.getAppFn
  unless fn.isConstOf ``IPFunctor.FreeM do return none
  let args := m.getAppArgs
  unless args.size = 3 do return none
  return some (args[0]!, args[1]!, args[2]!, fn.constLevels!)

/-! ## State-polymorphic bind builder -/

/--
Build `@IPFunctor.FreeM.bind` for `e : FreeM P s α` followed by the
continuation in `dec`, abstracting the fresh post-state `s'` into the
continuation lambda. Mirrors `DoElemCont.mkBindUnlessPure` (without the
`pure`-contraction shortcuts) but swaps `monadInfo.m` to `FreeM P s'`
while elaborating the body, so further `let ←` steps see the new
pre-state and our overrides keep firing.
-/
meta def mkBindUnlessPureFreeM
    (dec : DoElemCont) (lvls : List Level)
    (I P s e : Expr) : DoElabM Expr := do
  let xType := dec.resultType
  let declKind := Lean.LocalDeclKind.ofBinderName dec.resultName
  withLocalDeclD `s' I fun s'FVar => do
    let newM := mkAppN (mkConst ``IPFunctor.FreeM lvls) #[I, P, s'FVar]
    withLocalDecl dec.resultName .default xType (kind := declKind) fun xFVar => do
      let β := (← read).doBlockResultType
      let body ← withReader (fun c =>
          { c with monadInfo := { c.monadInfo with m := newM } }) do
        let bodyRaw ← dec.k
        let bodyTyped ← Term.ensureHasType (mkApp newM β) bodyRaw
        -- Force any pending typeclass synthesis (most importantly `Pure
        -- (FreeM P s'FVar)` for a terminal `pure x`) before exiting the
        -- `withLocalDeclD` scope, since postponed synthesis would later
        -- run in a context where `s'FVar` is out of scope.
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars bodyTyped
      let kLam ← try
        mkLambdaFVars #[s'FVar, xFVar] body
      catch _ =>
        throwError "FreeM `do`-notation: non-polymorphic continuation \
          after `let {dec.resultName} ← …`.\n\
          The remainder of this `do`-block requires a specific post-state, \
          but `FreeM.bind` provides a fresh post-state per branch. If the \
          previous step's post-state depends on a response, pattern-match \
          on the response first, or write the `FreeM.bind` explicitly."
      return mkAppN (mkConst ``IPFunctor.FreeM.bind lvls)
        #[I, P, xType, β, s, e, kLam]

/-! ## Elaborators -/

/--
Override of `doExpr` (terminal monadic expression, also the RHS of
`let x ← rhs` once it bottoms out at a term). When the expected monad
is `FreeM P s α`, elaborate the term at that type and chain the rest
of the block through our state-polymorphic bind builder. On a type
mismatch where the actual type is `FreeM P s' α` for a different `s'`,
emit a *state mismatch* diagnostic naming the two pre-states.
-/
@[doElem_elab Lean.Parser.Term.doExpr]
meta def elabFreeMExpr : DoElab := fun stx dec => do
  let some (I, P, s, lvls) ← isFreeMMonad? (← read).monadInfo.m
    | throwUnsupportedSyntax
  let `(doExpr| $e:term) := stx | throwUnsupportedSyntax
  let mα ← mkMonadApp dec.resultType
  -- Elaborate the term, throwing instead of sorry-ifying on type errors so
  -- we can catch a state mismatch and emit a friendlier diagnostic. On
  -- success, this incurs no extra cost vs. the default elaboration path.
  let eExpr ← try
    Term.withoutErrToSorry <| Term.elabTermEnsuringType e mα
  catch ex =>
    let saved ← saveState
    let actual? : Option Expr ← try
      let e' ← Term.elabTerm e none
      -- `.reducible` so the plain-`def` `IPFunctor.FreeM` head survives intact.
      let t ← Meta.withTransparency .reducible <| whnf (← inferType e')
      match (← isFreeMMonad? t.appFn!) with
      | some (_, _, sActual, _) => pure (some sActual)
      | none => pure none
    catch _ => pure none
    saved.restore (restoreInfo := true)
    match actual? with
    | some sActual =>
      let sExpected ← instantiateMVars s
      let sActualN ← instantiateMVars sActual
      unless ← Lean.Meta.isDefEq sExpected sActualN do
        let expectedExpl :=
          if sExpected.isFVar then
            m!"expected pre-state: any post-state of the previous \
               `let ← …` step (bound here as `{sExpected}`; \
               `FreeM.bind` quantifies over it universally)"
          else
            m!"expected pre-state: {sExpected}"
        throwErrorAt e
          "FreeM `do`-notation: state mismatch in this `do`-block step.\n  \
           {expectedExpl}\n  \
           actual pre-state:   {sActualN}\n\
           `FreeM.bind`'s continuation has type `(s' : I) → α → FreeM P s' β`, \
           so every step after a `let ← …` must typecheck for an arbitrary \
           post-state — but this step is fixed at the concrete state above. \
           Use a state-polymorphic helper, pattern-match on the previous \
           response, or write `FreeM.bind` explicitly."
    | none => pure ()
    throw ex
  mkBindUnlessPureFreeM dec lvls I P s eExpr

/--
Override of `doLetArrow` for the `doIdDecl` form `let x ← rhs` and
`let x : T ← rhs`. The actual `FreeM.bind` is constructed inside
`mkBindUnlessPureFreeM`, invoked by `elabFreeMExpr` when `rhs` resolves
to a term. All bind-construction logic is therefore in one place.

Pattern bindings (`let (a, b) ← e`) and `mut` bindings fall through to
the builtin, which fails informatively. The simple underscore form
`let _ ← e` is handled here too.
-/
@[doElem_elab Lean.Parser.Term.doLetArrow]
meta def elabFreeMLetArrow : DoElab := fun stx dec => do
  IPFunctor.DoNotation.elabLetArrow
    (fun m => return (← isFreeMMonad? m).isSome) stx dec

end IPFunctor.FreeMNotation
