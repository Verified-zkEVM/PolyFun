/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Do
public import PolyFun.Control.Do.Spec
public import PolyFun.PFunctor.Handler.Charge

/-!
# Charges for core `vcgen`

This file gives two ways to prove cost bounds on free programs with core `vcgen`. A charge
`c : P.A → ω` assigns a cost to each operation. A charge bound caps the amount spent at each
leaf and immediately after charging each call, even a call with no answers
(`PFunctor.FreeM.IsChargeBound`, defined in `PolyFun/PFunctor/Free/Cost.lean`).

**The budget reading.** `FreeM.budgetWPMonad c B` interprets free programs over predicates on
the amount spent. Its weakest precondition is the fold of `OpSpec.budget c B`. A triple from
"`s` spent" to "at most `B` spent" is therefore exactly `IsChargeBound`
(`isChargeBound_iff_triple`). Its call rule `Spec.lift_budget` asks `s + c a ≤ B` and continues
from `s + c a`. The rule is stated with the lattice connectives `⊓` and `⨅` that `vcgen` splits,
and `vcgen` therefore proceeds call by call. Unlike the upper-bound reading of `OpSpec.charge`,
there is no supremum to stop at. The reading fixes `c` and `B`. It is therefore installed locally
with `attribute [local instance]`, and its call rule is passed to `vcgen` or registered locally
with `attribute [local spec]`.

**The instrumented reading.** `Handler.withCharge h c a` is `modify (· + c a)` followed by `h a`
(`withCharge_eq_modify`, which can be registered for `vcgen` with `attribute [local spec]`).
The amount spent is therefore ordinary `StateT` state, and core's
state rules and loop invariants apply in any base interpretation. Under the demonic
reading of the base, a triple for a program run through the instrumented identity handler is a
statement about every completed path and the amount spent along it
(`triple_liftM_id_withCharge_iff`), which turns a `vcgen` proof into a completed-path cost bound.

## Main definitions

* `PFunctor.FreeM.budgetWPMonad c B`: the budget reading of the charge `c` with bound `B`.

## Main statements

* `PFunctor.FreeM.isChargeBound_iff_triple`: a charge bound is a triple of the budget reading.
* `PFunctor.FreeM.Spec.lift_budget`: the call rule of the budget reading.
* `PFunctor.Handler.withCharge_eq_modify`: an instrumented call adds its charge to the state and
  then runs the handler.
* `PFunctor.Handler.triple_liftM_id_withCharge_iff`: under the demonic reading, a triple for the
  instrumented identity handler is a statement about every completed path and its cost.
-/

@[expose] public section

universe uA uB v

open Std.WP

namespace PFunctor

namespace FreeM

variable {P : PFunctor.{uA, uB}} {ω : Type uB} [Add ω] [LE ω]

/-- The budget reading interprets free programs over predicates on the amount spent.
Install it locally for the chosen charge `c` and bound `B`. At a call at `a`, it checks
`s + c a ≤ B` even if the call has no answers. Each continuation starts at `s + c a`. -/
@[instance_reducible]
def budgetWPMonad (c : P.A → ω) (B : ω) : WPMonad (FreeM P) (ω → Prop) EStack⟨⟩ :=
  (OpSpec.budget c B).toWPMonad (OpSpec.budget_mono c B)

/-- The budget reading's `wp` is the fold of the budget spec. Not `@[simp]`: core's `wp` is the
normal form. -/
theorem budgetWPMonad_wp (c : P.A → ω) (B : ω) {α : Type uB} (x : FreeM P α)
    (post : α → ω → Prop) (epost : EStack⟨⟩) :
    ((budgetWPMonad c B).toWP α).wp x post epost = wpFold (OpSpec.budget c B) x post :=
  OpSpec.toWPMonad_wp _ _ x post epost

/-- A charge bound is a triple of the budget reading from "`s` spent" to "at most `B` spent". -/
theorem isChargeBound_iff_triple [Zero ω] (c : P.A → ω) (B : ω) {α : Type uB} (x : FreeM P α)
    (s : ω) :
    x.IsChargeBound c B s ↔
      @Triple (ω → Prop) EStack⟨⟩ (FreeM P α) α _ _ x ((budgetWPMonad c B).toWP α)
        (fun t => t = s) (fun _ t => t ≤ B) ⊥ := by
  rw [WP.triple_iff, budgetWPMonad_wp]
  exact ⟨fun h t ht => ht ▸ h, fun h => h s rfl⟩

namespace Spec

/-- Under the budget reading, a call at `a` asks `s + c a ≤ B` and continues from `s + c a`. The
precondition is stated with the lattice connectives `⊓` and `⨅`, which `vcgen` splits, so it
proceeds call by call. -/
theorem lift_budget (c : P.A → ω) (B : ω) (a : P.A) (Q : P.B a → ω → Prop) (E : EStack⟨⟩) :
    @Triple (ω → Prop) EStack⟨⟩ (FreeM P (P.B a)) (P.B a) _ _ (FreeM.lift (P := P) a)
      ((budgetWPMonad c B).toWP _)
      (Lean.Order.meet (fun s => s + c a ≤ B) (Lean.Order.iInf fun b => fun s => Q b (s + c a)))
      Q E := by
  refine WP.triple_of_le_wp _ fun s hs => ?_
  rw [budgetWPMonad_wp, FreeM.wpFold_lift]
  simp only [Lean.Order.meet_apply, Lean.Order.iInf_apply] at hs
  have h₁ : Lean.Order.PartialOrder.rel _ _ := Lean.Order.meet_le_left (s + c a ≤ B)
    (Lean.Order.iInf fun i => Q i (s + c a))
  have h₂ : Lean.Order.PartialOrder.rel _ _ := Lean.Order.meet_le_right (s + c a ≤ B)
    (Lean.Order.iInf fun i => Q i (s + c a))
  exact ⟨h₁ hs, fun b => Lean.Order.iInf_le (fun i => Q i (s + c a)) b (h₂ hs)⟩

end Spec

end FreeM

namespace Handler

variable {P : PFunctor.{uA, uB}} {ω : Type uB}

/-- An instrumented call adds its charge to the state and then runs the handler. -/
theorem withCharge_eq_modify {m : Type uB → Type v} [Monad m] [LawfulMonad m] [Add ω]
    (h : Handler m P) (c : P.A → ω) (a : P.A) :
    h.withCharge c a = (modify (· + c a) >>= fun _ => StateT.lift (h a) : StateT ω m (P.B a)) := by
  refine StateT.ext fun s => ?_
  simp [Handler.run_withCharge]

section Demonic

open scoped FreeM.DemonicWP

/-- **From `vcgen` to cost bounds.** Under the demonic reading of the base, a triple for a program
run through the identity handler instrumented with a charge says that every completed path meets
the postcondition at its output and the amount spent along it. -/
theorem triple_liftM_id_withCharge_iff [AddMonoid ω] (c : P.A → ω) {α : Type uB}
    (x : FreeM P α) (s : ω) (post : α → ω → Prop) :
    Triple (x.liftM ((Handler.id P).withCharge c)) (fun t => t = s) post ⊥ ↔
      ∀ p : FreeM.Path x, post (FreeM.output x p) (s + FreeM.Path.charge c x p) := by
  rw [Triple.iff]
  have key : ∀ t, wp (x.liftM ((Handler.id P).withCharge c)) post ⊥ t ↔
      ∀ z ∈ MonadAttach.support ((x.liftM ((Handler.id P).withCharge c)).run t), post z.1 z.2 := by
    intro t
    rw [StateT.wp_apply_eq, FreeM.DemonicWP.wp_eq_allOutputs,
      MonadAttach.allOutputs_iff_forall_support]
  constructor
  · intro h p
    exact (key s).1 (h s rfl) _ (by rw [support_run_liftM_id_withCharge]; exact ⟨p, rfl⟩)
  · intro h t ht
    subst ht
    refine (key t).2 fun z hz => ?_
    rw [support_run_liftM_id_withCharge] at hz
    obtain ⟨p, rfl⟩ := hz
    exact h p

end Demonic

end Handler

end PFunctor
