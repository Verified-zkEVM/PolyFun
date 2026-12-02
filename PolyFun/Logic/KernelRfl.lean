/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.AuxLemma
public meta import Lean.Meta.Tactic.Cleanup
public meta import Lean.Meta.Tactic.Revert

/-!
# Definitional equations checked by the kernel alone

`kernel_rfl` closes a goal `lhs = rhs`, possibly under hypotheses, `let`-bound hypotheses and
binders, with the proof `Eq.refl lhs`, and leaves the definitional check to the kernel. The
elaborator never compares the two sides. The tactic therefore proves equations that are cheap for
the kernel but exceed the elaborator's recursion depth or heartbeats, such as an equation lemma
that unfolds a large interpreted term. Core Lean has `decide +kernel` for decidable propositions
but no kernel-only `rfl`.

## Tactics

* `kernel_rfl`: close `lhs = rhs` with `Eq.refl lhs`, checked by the kernel alone.

## Implementation notes

The tactic works like core's `decide +kernel`: it reverts the local context, adds the closed
statement as an auxiliary lemma through `Lean.Meta.mkAuxLemma` and assigns the goal to it.
Lean may reuse a cached lemma. When it creates a lemma in a declaration, it uses the enclosing
declaration's name as the prefix. The lemma takes the universe parameters that occur in the
goal. The tactic disables asynchronous elaboration and `debug.skipKernelTC` to report a kernel
failure at the tactic.

A failed kernel check never leaves an axiom behind. `addDecl` adds a statement the kernel
rejects as an axiom, to avoid follow-up errors, and the environment keeps it even when the error
is caught. `KernelRfl.addKernelLemma` restores the environment from before the check and rethrows,
also when the kernel check runs out of heartbeats.

The kernel unfolds a definition from another module only if its body is exposed, so under the
module system `kernel_rfl` fails on equations that need a hidden body.
-/

public section

/-- `kernel_rfl` closes `lhs = rhs`, possibly under hypotheses, `let`-bound hypotheses and
binders, with `Eq.refl lhs`, which only the kernel checks. It fails when the kernel does not
accept the two sides as definitionally equal; nothing is added to the environment then. -/
syntax (name := kernelRfl) "kernel_rfl" : tactic

namespace PolyFun.Logic.KernelRfl

open Lean Meta Elab Tactic

/-- Options for a kernel check that cannot be deferred or skipped: asynchronous elaboration off
and `debug.skipKernelTC` off. -/
meta def checkedOptions (opts : Options) : Options :=
  (Elab.async.set opts false).setBool `debug.skipKernelTC false

/-- Add `value : type` as an auxiliary lemma with universe parameters `levels`, checked by the
kernel now. If the check fails, the environment is restored to its state before the call, which
removes the axiom `addDecl` adds in place of a rejected lemma, and the error is rethrown. The
handler also covers runtime exceptions, such as a heartbeat limit reached during the kernel check,
which `try … catch` lets pass. -/
meta def addKernelLemma (levels : List Name) (type value : Expr) : MetaM Name := do
  let env ← getEnv
  tryCatchRuntimeEx (withOptions checkedOptions <| mkAuxLemma levels type value) fun ex => do
    setEnv env
    throw ex

/-- The proof `fun xs => Eq.refl lhs` of a closed statement `∀ xs, lhs = rhs`. The telescope may
contain `let` binders, which reverting a `let`-bound hypothesis produces. The proof binds each one
with its value, so the kernel unfolds it as the statement does. `partial`, because the recursion
descends the telescope through `instantiate1`, which is not structural. -/
meta partial def reflProof (type : Expr) : MetaM Expr := do
  match type.cleanupAnnotations with
  | .forallE n d b bi =>
    withLocalDecl n bi d fun x => do mkLambdaFVars #[x] (← reflProof (b.instantiate1 x))
  | .letE n t v b nondep =>
    withLetDecl n t v (nondep := nondep) fun x => do
      mkLetFVars #[x] (← reflProof (b.instantiate1 x))
  | body =>
    let some (α, lhs, _) := body.eq?
      | throwError "kernel_rfl: the goal is not an equation{indentExpr body}"
    return mkApp2 (mkConst ``Eq.refl [← getLevel α]) α lhs

/-- Elaborate `kernel_rfl`. -/
@[tactic kernelRfl] meta def evalKernelRfl : Tactic := fun _ => do
  let levelNames ← Term.getLevelNames
  liftMetaFinishingTactic fun goal => do
    let goal ← goal.cleanup
    let (_, goal) ← goal.revert (clearAuxDeclsInsteadOfRevert := true)
      (← goal.getDecl).lctx.getFVarIds
    goal.withContext do
      let type ← instantiateMVars (← goal.getType)
      if type.hasMVar then
        throwError "kernel_rfl: the goal contains metavariables{indentExpr type}"
      let value ← reflProof type
      let used := (collectLevelParams {} type).params
      let levels := levelNames.reverse.filter used.contains
      let name ← addKernelLemma levels type value
      goal.assign (mkConst name (levels.map Level.param))

end PolyFun.Logic.KernelRfl
