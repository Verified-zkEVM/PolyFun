/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.PFunctor.Free.Parallel
public import PolyFun.PFunctor.Dynamical.Responder.Lens
public import PolyFun.PFunctor.Dynamical.Responder.Parallel.Behavior

/-!
# Structural coherence of state-free parallel responder behavior

The structural parallel-sum lenses witness symmetry, both units, and
associativity of ordinary lockstep state-free behavior. The proofs factor
through explicit responder state maps so their scheduling content is visible
rather than hidden behind raw coinductive equality.
-/

@[expose] public section

universe uA₁ uA₂ uA₃ uB uC₁ uD₁ uC₂ uD₂ uC₃ uD₃

namespace PFunctor
namespace Responder

variable {P : PFunctor.{uA₁, uB}} {Q : PFunctor.{uA₂, uB}}

/-- The empty state-free responder behavior. -/
def zeroBehavior : PFunctor.M ((0 : PFunctor.{uA₁, uB}) ⊸ y.{uA₁, uB}) :=
  (Responder.zero : Responder PUnit.{1} (0 : PFunctor.{uA₁, uB})).behavior
    PUnit.unit

/-- Parallel behavior is symmetric after reindexing by the interface
braiding. -/
theorem mapBehavior_parallel_comm (left : PFunctor.M (P ⊸ y.{uA₁, uB}))
    (right : PFunctor.M (Q ⊸ y.{uA₂, uB})) :
    mapBehavior (PFunctor.Lens.parallelSumComm P Q) (parallelBehavior right left) =
      parallelBehavior left right :=
  (reindexBehavior_behavior _ _ _).trans <|
    behavior_eq_of_responderMap _ (parallel terminal terminal) Prod.swap
      (fun _ operation => by cases operation <;> rfl) (parallel_next_comm terminal terminal)
      (left, right)

/-- The right zero interface is a unit for state-free parallel behavior after
reindexing by the structural unitor. -/
theorem mapBehavior_parallel_zero_right (left : PFunctor.M (P ⊸ y.{uA₁, uB})) :
    mapBehavior (PFunctor.Lens.parallelSumZero P :
        PFunctor.Lens (P ∥ (0 : PFunctor.{uA₂, uB})) P) left =
      parallelBehavior left (zeroBehavior : PFunctor.M
        ((0 : PFunctor.{uA₂, uB}) ⊸ y.{uA₂, uB})) :=
  behavior_eq_of_responderMap (reindex _ terminal) (parallel terminal terminal) Prod.fst
    (fun | _, .left _ => rfl | _, .right q => q.elim | _, .both _ q => q.elim)
    (fun | _, .left _ => rfl | _, .right q => q.elim | _, .both _ q => q.elim)
    (left, zeroBehavior)

/-- The left zero interface is a unit for state-free parallel behavior after
reindexing by the structural unitor. -/
theorem mapBehavior_parallel_zero_left (right : PFunctor.M (P ⊸ y.{uA₁, uB})) :
    mapBehavior (PFunctor.Lens.zeroParallelSum P :
        PFunctor.Lens ((0 : PFunctor.{uA₂, uB}) ∥ P) P) right =
      parallelBehavior (zeroBehavior : PFunctor.M
        ((0 : PFunctor.{uA₂, uB}) ⊸ y.{uA₂, uB})) right :=
  behavior_eq_of_responderMap (reindex _ terminal) (parallel terminal terminal) Prod.snd
    (fun | _, .left q => q.elim | _, .right _ => rfl | _, .both q _ => q.elim)
    (fun | _, .left q => q.elim | _, .right _ => rfl | _, .both q _ => q.elim)
    (zeroBehavior, right)

/-- Parallel state-free behavior associates after reindexing by the interface
associator. -/
theorem mapBehavior_parallel_assoc {R : PFunctor.{uA₃, uB}} (left : PFunctor.M (P ⊸ y.{uA₁, uB}))
    (middle : PFunctor.M (Q ⊸ y.{uA₂, uB})) (right : PFunctor.M (R ⊸ y.{uA₃, uB})) :
    mapBehavior (PFunctor.Lens.parallelSumAssoc P Q R)
        (parallelBehavior left (parallelBehavior middle right)) =
      parallelBehavior (parallelBehavior left middle) right := by
  let associator := PFunctor.Handler.ofLens (PFunctor.Lens.parallelSumAssoc P Q R)
  let rightAssociated := parallel (terminal (P := P))
    (parallel (terminal (P := Q)) (terminal (P := R)))
  let leftAssociated := parallel (parallel (terminal (P := P)) (terminal (P := Q)))
    (terminal (P := R))
  calc
    _ = reindexBehavior associator (rightAssociated.behavior (left, (middle, right))) := by
      rw [parallel_behavior, terminal_behavior]
      rfl
    _ = (reindex associator rightAssociated).behavior (left, (middle, right)) :=
      reindexBehavior_behavior _ _ _
    _ = leftAssociated.behavior ((left, middle), right) :=
      behavior_eq_of_responderMap (reindex associator rightAssociated) leftAssociated
        (fun state => (state.1.1, (state.1.2, state.2)))
        (fun _ operation => by rcases operation with (_ | _ | _) | _ | ⟨_ | _ | _, _⟩ <;> rfl)
        (parallel_next_assoc terminal terminal terminal) ((left, middle), right)
    _ = parallelBehavior (parallelBehavior left middle) right := by
      rw [parallel_behavior, terminal_behavior]
      rfl

end Responder
end PFunctor
