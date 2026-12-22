/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.CostD.TimedSim
public import Mathlib.Data.ENat.Basic

/-!
# Composition of timed simulations

Checks for `IPFunctor.CostD.TimedSim.trans` on programs whose first answer decides whether they ask
a second question. Both translations flip answers, so the final program makes the same decision as
the source.

* With a tick in the intermediate and the final program, the composite has the allowance `b + 5 • a`
  that the final tick spends. The check fails if the composite stops scaling the first allowance by
  the second factor.
* The composite of two graphs is the graph of the composite after `TimedSim.imp`, so the erased
  programs agree under a handler that can fail.
* With factor zero the source charge does not count.
* Sharing a repeated call is not a timed simulation at any allowance.
-/

public section

open PFunctor IPFunctor.CostD

namespace PolyFunTest.TimedSim

/-- One question with a Boolean answer. -/
abbrev P : PFunctor.{0, 0} := ⟨Unit, fun _ => Bool⟩

/-- Keep the question and negate the answer. -/
def flipAnswer : Lens P P := ⟨id, fun _ => Bool.not⟩

/-- Questions are free. -/
abbrev free : P.A → ℕ∞ := fun _ => 0

/-- Ask once, and ask again if `f` holds of the answer. -/
def probe (f : Bool → Bool) : FreeM (Ticked P ℕ∞) Unit := do
  let b ← call ()
  if f b then
    let _ ← call ()
    pure ()
  else pure ()

private theorem flip (f g : Bool → Bool) (h : ∀ b, f (!b) = g b) (K : ℕ) :
    TimedSim flipAnswer free free Eq K 0 (probe f) (probe g) := by
  have hz : (0 : ℕ∞) + (⨆ _ : Bool, (0 : ℕ∞)) ≤ 0 + K • (0 : ℕ∞) := by simp
  unfold probe
  refine TimedSim.call_bind (l := flipAnswer) (q := free) (q' := free) ()
      (fun _ => 0) (fun b => ?_) (by exact hz)
  simp only [flipAnswer, h]
  split
  · refine TimedSim.call_bind (l := flipAnswer) (q := free) (q' := free) ()
      (fun _ => 0) (fun _ => .pure rfl) ?_
    exact hz
  · exact .pure rfl

/-- Two flips, with a tick of `a` in the intermediate program and one of `b + 5 • a` in the final
program. The composite allowance is exactly the final tick. -/
theorem twice (a b : ℕ∞) :
    TimedSim (flipAnswer ∘ₗ flipAnswer) free free (Relation.Comp Eq Eq)
      (5 * 2) (b + 5 • a) (probe id) (tick (b + 5 • a) >>= fun _ => probe id) := by
  have h₁ := (flip id Bool.not (fun _ => rfl) 2).tick_right (w := a) (n := a)
    (by rw [zero_add])
  have h₂ := ((flip Bool.not id (by simp) 5).tick_right
    (w := b + 5 • a) (n := b + 5 • a) (by rw [zero_add])).tick_left (n := b) (w := a)
  exact h₁.trans h₂

/-- The composite bounds the cost of the final program. -/
example (a b : ℕ∞) :
    cost free (tick (b + 5 • a) >>= fun _ => probe id) ≤
      b + 5 • a + (5 * 2 : ℕ) • cost free (probe id) :=
  (twice a b).cost_le

/-- The composite relates leaves by a graph, so the erased programs agree under any handler. -/
example (h : (i : P.A) → Option (P.B i)) (a b : ℕ∞) :
    (erase (tick (b + 5 • a) >>= fun _ => probe id)).liftM h = (erase (probe id)).liftM h := by
  have ht := (twice a b).imp (R' := fun x y => id x = y) (by rintro _ _ ⟨_, rfl, rfl⟩; rfl)
  rw [ht.liftM_erase h, id_map]
  congr 1
  funext i
  cases h i <;> simp [Lens.comp, flipAnswer]

/-- A composite with factor zero and allowance zero. -/
example : TimedSim (flipAnswer ∘ₗ Lens.id P) free free (Relation.Comp Eq Eq)
    (0 * 1) (0 + 0 • (0 : ℕ∞)) (probe id) (probe Bool.not) :=
  (TimedSim.refl (q := free) (probe id)).trans (flip id Bool.not (fun _ => rfl) 0)

/-- Ask `n` times. -/
private def repeatCall : ℕ → FreeM (Ticked P ℕ∞) Unit
  | 0 => pure ()
  | n + 1 => call () >>= fun _ => repeatCall n

private theorem same_count {n m : ℕ} {a : ℕ∞}
    (h : TimedSim (Lens.id P) free free Eq 1 a (repeatCall n) (repeatCall m)) : n = m := by
  induction n generalizing m a with
  | zero =>
    cases m with
    | zero => rfl
    | succ m => rw [repeatCall, repeatCall] at h; cases h
  | succ n ih =>
    cases m with
    | zero => rw [repeatCall, repeatCall] at h; cases h
    | succ m =>
      rw [repeatCall, repeatCall] at h
      cases h with
      | call _ _ hk _ => exact congrArg Nat.succ (ih (hk false))

/-- Sharing a request can preserve a deterministic observation while breaking timed simulation.
No allowance makes up for the missing call. -/
example (a : ℕ∞) :
    (erase (repeatCall 3)).liftM (P := P) (m := Id) (fun _ => true) =
      (erase (repeatCall 2)).liftM (P := P) (m := Id) (fun _ => true) ∧
    ¬ TimedSim (Lens.id P) free free Eq 1 a (repeatCall 3) (repeatCall 2) :=
  ⟨rfl, fun h => (by decide : 3 ≠ (2 : ℕ)) (same_count h)⟩

end PolyFunTest.TimedSim
