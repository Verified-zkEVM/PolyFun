/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.ITree.ResumptionWithTau
public import PolyFun.PFunctor.Dynamical.DynComputation
public import PolyFun.PFunctor.Dynamical.Trajectory
public import PolyFun.PFunctor.Handler.Silent

/-!
# Interaction trees as machines

An interaction tree is itself a machine, in two ways. As a dynamical system, its state is the
tree and it exposes the head node. As a returning computation over `F + y`, it turns silent steps
into visible unit queries. The bounded, chunked and `IO` runners of `DynComputation` then apply
to interaction trees, and a silent step can be counted like any other query.

## Main definitions

* `ITree.toDynSystem`: the tree as a dynamical system over its raw polynomial `ITree.Poly F α`.
  The state is the tree, the exposed position is its head node, and an answer selects the child.
* `ITree.toDynComputation`: the tree as a returning computation over `F + y`, the
  resumption-with-tau encoding of `PolyFun.ITree.ResumptionWithTau`.
* `ITree.withSilentSteps`: lifts a handler of the visible events `F` to `F + y`, beside
  `PFunctor.Handler.silent`. It answers each silent step with `pure PUnit.unit` and never invokes
  the visible handler on one.

## Main statements

* `ITree.behavior_toDynSystem`: the behavior of `ITree.toDynSystem` is the raw M-type tree.
* `ITree.denote_toDynComputation`: the denotation of `ITree.toDynComputation` is
  `ITree.toResumptionWithTau`.

## Implementation notes

Each silent step consumes one unit of fuel in the bounded and chunked runners of
`ITree.toDynComputation`. A run that exhausts its budget at a query may still need more fuel.
With `ITree.withSilentSteps`, a tree that takes silent steps forever exhausts every finite
budget without reaching a return or invoking the visible handler.
-/

@[expose] public section

universe uA uB uα uM

namespace ITree

open PFunctor

variable {F : PFunctor.{uA, uB}} {α : Type uα}

/-- An interaction tree as a dynamical system over its raw polynomial: expose the head node of the
M-type representation and update to the selected child. -/
def toDynSystem : DynSystem (ITree F α) (ITree.Poly F α) where
  toFunA t := (M.dest t.toM).1
  toFunB t d := ⟨(M.dest t.toM).2 d⟩

/-- The behavior of `toDynSystem` is the raw M-type representation. -/
theorem behavior_toDynSystem :
    (toDynSystem (F := F) (α := α)).behavior = ITree.toM := by
  symm
  apply DynSystem.behavior_unique
  intro t
  rfl

/-- An interaction tree as a returning computation over `F + y`: silent steps become visible unit
queries. -/
def toDynComputation :
    DynSystem.DynComputation (F + PFunctor.y.{uA, uB}) (ITree F α) α :=
  DynSystem.DynComputation.ofResumption toResumptionWithTau

/-- The denotation of `toDynComputation` is the resumption-with-tau encoding. -/
@[simp] theorem denote_toDynComputation (t : ITree F α) :
    (toDynComputation (F := F)).denote t = toResumptionWithTau t :=
  DynSystem.DynComputation.denote_ofResumption _ _

/-- Extend `handler : PFunctor.Handler m F` to `F + y`. A visible call goes to `handler`, and a
silent step goes to `PFunctor.Handler.silent`, which answers `pure PUnit.unit` in `m`. Use it to
run `toDynComputation` with a handler for `F`. -/
def withSilentSteps {m : Type uB → Type uM} [Monad m] (handler : PFunctor.Handler m F) :
    PFunctor.Handler m (F + PFunctor.y.{uA, uB}) :=
  handler.sum PFunctor.Handler.silent

/-- Visible operations go to `handler`. The position is stated at the reduced type
`F.A ⊕ PUnit`, the form `simp` leaves the implicit arguments of `Sum.inl` in, so the lemma fires
under `simp`, `simp only` and `rw` alike. -/
@[simp] theorem withSilentSteps_visible {m : Type uB → Type uM} [Monad m]
    (handler : PFunctor.Handler m F) (operation : F.A) :
    withSilentSteps handler (Sum.inl operation : F.A ⊕ PUnit) = handler operation := rfl

/-- Silent steps are acknowledged without consulting `handler`; stated at `F.A ⊕ PUnit` for the
same reason as `withSilentSteps_visible`. -/
@[simp] theorem withSilentSteps_silent {m : Type uB → Type uM} [Monad m]
    (handler : PFunctor.Handler m F) :
    withSilentSteps handler (Sum.inr PUnit.unit : F.A ⊕ PUnit) = Pure.pure PUnit.unit := rfl

end ITree
