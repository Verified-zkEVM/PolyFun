/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.SetTheory.Cardinal.Finite
public import PolyFun.PFunctor.Free.Path.Execution

/-!
# Odd counts force a path to visit every input bit

If every accepting path missed a bit, flipping one such bit chosen from the path would
pair up the accepted inputs. An odd count therefore forces a full visit on some accepting run.
-/

public section

universe u v w

namespace PFunctor.FreeM.Path

variable {P : PFunctor.{u, v}} {α : Type w}

/-- Changing bit `i` may change the section only at `addr i`. If acceptance depends only on
the selected path and an odd number of inputs are accepted, one accepted input visits every
designated position. A predicate of the program output satisfies `stable` by path equality. -/
theorem exists_forall_mem_positions_of_odd_card {I : Type*} (addr : I → P.A)
    (H : (I → Bool) → (a : P.A) → P.B a) (p : FreeM P α) (E : (I → Bool) → Prop)
    (locality : ∀ (x y : I → Bool) (i : I), (∀ j, j ≠ i → y j = x j) →
      ∀ a, a ≠ addr i → H y a = H x a)
    (stable : ∀ x y, ofHandler (H y) p = ofHandler (H x) p → E x → E y)
    (odd : Odd (Nat.card (Subtype E))) :
    ∃ x, E x ∧ ∀ i, addr i ∈ positions p (ofHandler (H x) p) := by
  classical
  by_contra none
  have miss (x : Subtype E) : ∃ i, addr i ∉ positions p (ofHandler (H x.val) p) :=
    not_forall.mp fun h => none ⟨x.val, x.property, h⟩
  have nonzero : Nat.card (Subtype E) ≠ 0 := fun h => Nat.not_odd_zero (h ▸ odd)
  obtain ⟨⟨x₀⟩, hfin⟩ := Nat.card_ne_zero.mp nonzero
  let _ : Nonempty I := ⟨(miss x₀).choose⟩
  let unread (r : Path p) := Classical.epsilon fun i => addr i ∉ positions p r
  let pick (x : Subtype E) := unread (ofHandler (H x.val) p)
  let toggle (x : Subtype E) := Function.update x.val (pick x) (!(x.val (pick x)))
  have samePath (x : Subtype E) : ofHandler (H (toggle x)) p = ofHandler (H x.val) p := by
    have hu : addr (pick x) ∉ positions p (ofHandler (H x.val) p) :=
      Classical.epsilon_spec (miss x)
    refine ofHandler_eq_of_agree_positions _ _ _ fun a ha => ?_
    refine locality x.val (toggle x) (pick x) ?_ a (fun e => hu (e ▸ ha))
    exact fun j hj => Function.update_of_ne hj (!(x.val (pick x))) x.val
  let pair (x : Subtype E) : Subtype E :=
    ⟨toggle x, stable _ _ (samePath x) x.property⟩
  have sameBit (x : Subtype E) : pick (pair x) = pick x := congrArg unread (samePath x)
  have twice : Function.Involutive pair := by
    intro x
    apply Subtype.ext
    change Function.update (toggle x) (pick (pair x)) (!(toggle x (pick (pair x)))) = x.val
    rw [sameBit]
    simp only [toggle, Function.update_self, Bool.not_not, Function.update_idem,
      Function.update_eq_self]
  let side (x : Subtype E) := x.val (pick x) = true
  have swaps (x : Subtype E) : side x ↔ ¬ side (pair x) := by
    change x.val (pick x) = true ↔ ¬ toggle x (pick (pair x)) = true
    rw [sameBit]
    simp [toggle]
  let e : Subtype side ≃ {x // ¬ side x} := Equiv.subtypeEquiv (twice.toPerm pair) swaps
  apply Nat.not_even_iff_odd.mpr odd
  rw [← Nat.card_congr (Equiv.sumCompl side), Nat.card_sum, Nat.card_congr e]
  exact ⟨_, rfl⟩

end PFunctor.FreeM.Path
