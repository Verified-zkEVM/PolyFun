/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
public meta import Batteries.Tactic.Lint.Basic
public meta import Lean.Meta.AppBuilder
public meta import Lean.Meta.Instances
public meta import Lean.Meta.Tactic.Simp.Attr

/-!
# Application lemmas for handlers

A handler built by its structure's constructor is used through the equation for its application, as
bundled morphisms are in Mathlib. Unfolding the handler instead makes `simp` traverse its whole body
at every occurrence. The environment linter `handlerApply` reports such a definition when it has no
application lemma (`@[simps]` generates one) or when it is reducible, since `simp` unfolds
reducible definitions without consulting their lemmas. `handlerApplyFor` is the check for other
one-field function structures. A library that wraps handlers can register its own check with it.

An application lemma is an equation whose left side applies the handler to a position, such as the
`foo_apply` that `@[simps]` generates or a hand-written `(foo a).run s = …`. An equation for the
handler itself (`foo = ⟨…⟩`) or for a whole program it runs does not count. The linter checks
definitions whose bodies apply the constructor directly under their parameters. An outer
conditional or recursor that returns a handler falls outside this check. It also skips instances
and automatically generated declarations. `PolyFun/PFunctor/Handler.lean` imports this module,
making the check available to linted roots that import the handler API.

## Main definitions

* `PolyFun.Lint.handlerApply`: the environment linter for definitions built by the constructor of
  `PFunctor.Handler`.
* `PolyFun.Lint.handlerApplyFor`: the same check for the constructors of a given list of
  structures, each paired with the projection that applies it.
-/

public meta section

open Lean Meta Batteries.Tactic.Lint

namespace PolyFun.Lint

/-- The projection of `declName`'s structure if `declName` is a definition whose value, under its
parameters, is the constructor of a structure in `structures` applied to all its arguments. -/
private def constructed? (structures : List (Name × Name)) (declName : Name) :
    MetaM (Option Name) := do
  let .defnInfo info ← getConstInfo declName | return none
  lambdaTelescope info.value fun _ body => do
    let body := body.consumeMData
    let .const c _ := body.getAppFn | return none
    let some (.ctorInfo ctor) := (← getEnv).find? c | return none
    if body.getAppNumArgs < ctor.numParams + ctor.numFields then return none
    return structures.lookup ctor.induct

/-- Whether the conclusion of `type` is an equation whose left side applies `declName` to a
position: it contains `proj (declName …) a …`, where `proj` takes `numParams` structure parameters.
An equation for `declName` itself, or one that mentions `⇑(declName …)` without applying it, is not
an application lemma. -/
private def isApplicationEquation (declName proj : Name) (numParams : Nat) (type : Expr) : Bool :=
  match type.getForallBody.eq? with
  | some (_, lhs, _) => (lhs.find? fun e =>
      e.isAppOf proj && e.getAppNumArgs > numParams + 1 &&
        (e.getArg! numParams).getAppFn.isConstOf declName).isSome
  | none => false

/-- Whether `declName` has an application lemma: a stated theorem of its own module or a `simp`
lemma whose left side applies it to a position. Equation lemmas that Lean derives from the
definition do not count. -/
private def hasApplicationLemma (declName proj : Name) : MetaM Bool := do
  let env ← getEnv
  let some info := env.getProjectionFnInfo? proj | return false
  let isLemma (name : Name) (type : Expr) : Bool :=
    !isReservedName env name && isApplicationEquation declName proj info.numParams type
  match env.getModuleIdxFor? declName with
  | some idx =>
    for n in env.header.moduleData[idx.toNat]!.constNames do
      -- A theorem imported into a module appears there as an axiom.
      match env.find? n with
      | some (.thmInfo thm) => if isLemma thm.name thm.type then return true
      | some (.axiomInfo ax) => if isLemma ax.name ax.type then return true
      | _ => pure ()
  | none =>
    let found := env.constants.foldStage2 (fun found _ info =>
      match info with
      | .thmInfo thm => found || isLemma thm.name thm.type
      | _ => found) false
    if found then return true
  let c ← mkConstWithFreshMVarLevels declName
  let (args, _, _) ← forallMetaTelescopeReducing (← inferType c)
  let e ← try mkAppM proj #[mkAppN c args] catch _ => return false
  let (ts, _, _) ← forallMetaTelescopeReducing (← inferType e)
  let some t := ts[0]? | return false
  for thm in ← (← getSimpTheorems).post.getUnify (mkApp e t) do
    if isApplicationEquation declName proj info.numParams (← inferType (← thm.getValue)) then
      return true
  return false

/-- The check for definitions built by the constructor of a structure in `structures`, given as
pairs of a structure and the projection that applies it. -/
def handlerApplyFor (structures : List (Name × Name)) : Linter where
  noErrorsFound := "Every constructed handler has an application lemma."
  errorsFound := "HANDLERS WITHOUT APPLICATION LEMMAS."
  test declName := do
    if (← isAutoDecl declName) || (← isInstance declName) then return none
    let some proj ← constructed? structures declName | return none
    if ← isReducible declName then
      return m!"is reducible, so `simp` unfolds it instead of using its application lemmas"
    if ← hasApplicationLemma declName proj then return none
    return m!"has no application lemma; add `@[simps]` or state its equations"

/-- Report handlers built by the constructor of `PFunctor.Handler` that have no application lemma or
are reducible. -/
@[env_linter] def handlerApply : Linter :=
  handlerApplyFor [(`PFunctor.Handler, `PFunctor.Handler.toFun)]

end PolyFun.Lint
