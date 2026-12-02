/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.IPFunctor.Free.Indexed
public import PolyFun.IPFunctor.Notation.Common

/-!
# `do`-notation for `IPFunctor.FreeM₂`

The two-index variant `IPFunctor.FreeM₂ P s t α` tracks both pre- and
post-state statically. Its bind has signature

```
IPFunctor.FreeM₂ P s t α → (α → IPFunctor.FreeM₂ P t u β) → IPFunctor.FreeM₂ P s u β
```

with no universal quantification over the post-state. Arbitrarily long
chains therefore compose naturally under ordinary `do`-notation.

Like the single-index variant in `PolyFun/IPFunctor/Notation.lean`, this
file plugs into Lean's extensible do-elaborator, which is Lean's default. No option is
required. The overrides check the expected type
and fall through (`throwUnsupportedSyntax`) for any monad other than
`IPFunctor.FreeM₂ P s t`.

## Main definitions

* `IPFunctor.FreeM₂Notation.isFreeM₂Monad?`: recognizes the monad `IPFunctor.FreeM₂ P s t`.
* `IPFunctor.FreeM₂Notation.mkBindFreeM₂`: builds the bind of one step and the rest of the
  block.
* `IPFunctor.FreeM₂Notation.elabFreeM₂Expr`, `IPFunctor.FreeM₂Notation.elabFreeM₂LetArrow`: the
  overrides of the `doExpr` and `doLetArrow` elaborators.

## Choosing a notation

* [`PolyFun/IPFunctor/Notation.lean`](../Notation.lean): single-index
  `IPFunctor.FreeM` with the universal-quantification constraint. Bind
  continuation is `(s' : I) → α → IPFunctor.FreeM P s' β`; the remainder
  of the `do`-block must typecheck for *every* leaf state. Useful when
  the tail of the block is state-polymorphic (typically just `pure`).
* This file: `IPFunctor.FreeM₂`. Bind continuation is
  `α → IPFunctor.FreeM₂ P t u β`. The intermediate state `t` is
  statically tracked, single-valued, and recoverable from `e`'s actual
  type via unification. Chains of any length compose naturally. Use
  when every step's tree has a single converging post-state.
* [`Deterministic.lean`](Deterministic.lean): single-index
  `IPFunctor.FreeM` under the class `IPFunctor.DeterministicTransitions P`, defined in
  `PolyFun/IPFunctor/Basic.lean`. The notation specializes `IPFunctor.FreeM.lift`-style steps
  to a concrete post-state via the class, and chains compose without switching to
  `IPFunctor.FreeM₂`. Useful when the surrounding code works with `IPFunctor.FreeM`.

The forgetful map `IPFunctor.FreeM₂.toFreeM` lets you embed an
`IPFunctor.FreeM₂` tree back into `IPFunctor.FreeM` if you mostly work
with the indexed variant but need to hand a value to an
`IPFunctor.FreeM`-shaped API.
-/

@[expose] public section

namespace IPFunctor.FreeM₂Notation

open Lean Lean.Meta Lean.Elab Lean.Elab.Do Lean.Elab.Term Lean.Parser.Term

/-! ## Monad-info detection -/

/--
If `m` is `@IPFunctor.FreeM₂ I P s t` for some `I, P, s, t`, return those
four arguments together with the universe levels on the `FreeM₂` constant;
otherwise `none`. Returning the levels here avoids a second `whnf` +
`getAppFn` walk in the elaborators that consume the detector's output.
-/
meta def isFreeM₂Monad? (m : Expr) : MetaM (Option (Expr × Expr × Expr × Expr × List Level)) := do
  -- Reducible-transparency `whnf` so the plain-`def` `FreeM₂` head is preserved without being
  -- unfolded into the underlying `IFreeM` form.
  let m ← Meta.withTransparency .reducible <| whnf m
  let fn := m.getAppFn
  unless fn.isConstOf ``IPFunctor.FreeM₂ do return none
  let args := m.getAppArgs
  unless args.size = 4 do return none
  return some (args[0]!, args[1]!, args[2]!, args[3]!, fn.constLevels!)

/-! ## Bind builder -/

/--
Build `@IPFunctor.FreeM₂.bind` for `e : FreeM₂ P s tStep α` followed by
the continuation in `dec`. Unlike the single-index case, the intermediate
post-state `tStep` is a *concrete value* (a metavariable assigned by
unification with `e`'s actual type), not a universally-quantified
binder. The continuation is elaborated at `FreeM₂ P tStep uOuter β`,
where `uOuter` is the do-block's overall post-state extracted from the
monadic context.
-/
meta def mkBindFreeM₂ (dec : DoElemCont) (lvls : List Level) (I P s tStep uOuter e : Expr) :
    DoElabM Expr := do
  let xType := dec.resultType
  let declKind := Lean.LocalDeclKind.ofBinderName dec.resultName
  let nextM := mkAppN (mkConst ``IPFunctor.FreeM₂ lvls) #[I, P, tStep, uOuter]
  withLocalDecl dec.resultName .default xType (kind := declKind) fun xFVar => do
    let β := (← read).doBlockResultType
    let body ← withReader (fun c =>
        { c with monadInfo := { c.monadInfo with m := nextM } }) do
      let bodyRaw ← dec.k
      Term.ensureHasType (mkApp nextM β) bodyRaw
    let kLam ← mkLambdaFVars #[xFVar] body
    mkAppOptM ``IPFunctor.FreeM₂.bind
      #[some I, some P, some xType, some β, some s, some tStep, some uOuter, some e, some kLam]

/-! ## Elaborators -/

/--
`doExpr` override for `FreeM₂`. Elaborates the term against the *current*
monad type `FreeM₂ P s uOuter α`, where `uOuter` is the do-block's
overall post-state. After elaboration, infer `e`'s actual type to read
off the intermediate post-state `tStep`, which becomes the pre-state of
the next step.

Using the concrete `uOuter` rather than a fresh metavariable lets
`Pure (FreeM₂ P s s)` resolve eagerly for terminal `pure x`: instance
synthesis only fires when both type arguments are concrete.
-/
@[doElem_elab Lean.Parser.Term.doExpr]
meta def elabFreeM₂Expr : DoElab := fun stx dec => do
  let some (I, P, s, uOuter, lvls) ← isFreeM₂Monad? (← read).monadInfo.m
    | throwUnsupportedSyntax
  let `(doExpr| $e:term) := stx | throwUnsupportedSyntax
  -- First attempt: assume this step is state-preserving (pre = post = s).
  -- Concrete on both type arguments, so `Pure (FreeM₂ P s s)` resolves
  -- eagerly for `pure x`/`return x`. A fresh post-state metavariable
  -- would postpone instance synthesis past the end of the do-block,
  -- leaving `Pure (FreeM₂ P s ?t)` stuck.
  let mαPreserve :=
    mkAppN (mkConst ``IPFunctor.FreeM₂ lvls) #[I, P, s, s] |>.app dec.resultType
  let saved ← saveState
  let attempt? : Option (Expr × Expr) ← try
    let eExpr ← Term.withoutErrToSorry <|
      Term.withSynthesize (postpone := .no) <|
      Term.elabTermEnsuringType e mαPreserve
    pure (some (s, eExpr))
  catch _ =>
    saved.restore
    pure none
  match attempt? with
  | some (tStep, eExpr) =>
    mkBindFreeM₂ dec lvls I P s tStep uOuter eExpr
  | none =>
    -- Second attempt: use a fresh metavariable for the post-state and let
    -- unification fix it from `e`'s actual type. Required for state-changing
    -- steps where pre ≠ post.
    let tFresh ← mkFreshExprMVar I (userName := `t)
    let stepM := mkAppN (mkConst ``IPFunctor.FreeM₂ lvls) #[I, P, s, tFresh]
    let mα := mkApp stepM dec.resultType
    let eExpr ← Term.elabTermEnsuringType e mα
    let tStep ← instantiateMVars tFresh
    mkBindFreeM₂ dec lvls I P s tStep uOuter eExpr

/--
`doLetArrow` override for `FreeM₂`. Recursively elaborate the RHS at the
binding's type, then bind the result to `x` in the continuation. Pattern
bindings (`let (a, b) ← e`) and `mut` bindings fall through.
-/
@[doElem_elab Lean.Parser.Term.doLetArrow]
meta def elabFreeM₂LetArrow : DoElab := fun stx dec => do
  IPFunctor.DoNotation.elabLetArrow
    (fun m => return (← isFreeM₂Monad? m).isSome) stx dec

end IPFunctor.FreeM₂Notation
