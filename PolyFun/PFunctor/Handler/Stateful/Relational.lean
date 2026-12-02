/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import PolyFun.Control.Monad.Algebra.Relational
public import PolyFun.PFunctor.Bound
public import PolyFun.PFunctor.Handler.Stateful

/-!
# Relational lifts of stateful handlers up to a bad event

Two stateful handlers `h₁ : Stateful m₁ S₁ P` and `h₂ : Stateful m₂ S₂ P` answer the same
interface `P` with different state types. A state relation `R : S₁ → S₂ → Prop` and a predicate
`bad : S₁ → Prop` on the left state describe a simulation that may break once `bad` holds.
The postcondition of the lift is `bad z₁.2 ∨ (z₁.1 = z₂.1 ∧ R z₁.2 z₂.2)`. It says that either
the left run ended in a bad state, or both runs returned the same value in related states.

`Stateful.relWP_run_until_bad` lifts the per-query judgment, which it needs only from related
states that are not bad, to every finite program. It is stated in an arbitrary relational
algebra `MAlgRelOrdered m₁ m₂ Prop` and uses only the `pure`, monotonicity and `bind` rules of
that algebra. After the bad step the two sides continue with different programs, so the lift
also takes the run-level obligation `afterBad`. The three lemmas
`Stateful.relWP_run_pure_unit_of_absorbing`, `Stateful.relWP_pure_unit_run` and
`Stateful.relWP_run_run_of_bad` derive `afterBad` from two one-sided per-query judgments. With
`bad` everywhere false, `Stateful.relWP_run` is the plain relational lift.
`Stateful.relWP_run_until_bad_of_isRollBound` is the budgeted form. Its state relation depends on a
roll budget, and it covers the programs within that budget (`FreeM.IsRollBound`). Its `afterBad`
obligation covers only programs within budget, which matters when a handler fails on requests
that the budget forbids. `Stateful.relWP_run_until_bad` is its special case with a budget that
admits every request.

The coupling interpretation of these statements is in
`PolyFun.PFunctor.Handler.Stateful.Relational.Measure`.
-/

public section

universe w₁ w₂ uA

namespace PFunctor
namespace Handler
namespace Stateful

open MAlgRelOrdered

variable {m₁ : Type → Type w₁} {m₂ : Type → Type w₂} [Monad m₁] [Monad m₂]
variable {P : PFunctor.{uA, 0}} {S₁ S₂ : Type}

/-- **Budgeted relational lift up to a bad event.** The state relation `Rb b` depends on a budget
`b`. Consider each query admitted at budget `b` (`canRoll q b`), run from states related by `Rb b`
whose left state is not bad. Suppose that each such run ends with the left state bad or with equal
answers in states related by `Rb (cost q b)`. Suppose also that `afterBad` holds and that every
`Rb b` implies `R₀`. Here `afterBad` is needed only for programs within budget: from a bad left
state, any two programs within the same budget are related by the bad postcondition. Now consider
every program within budget `b` (`IsRollBound`), run from states related by `Rb b` or from a bad
left state. Then each such run ends with the left state bad or with equal values in states
related by `R₀`. -/
theorem relWP_run_until_bad_of_isRollBound [MAlgRelOrdered m₁ m₂ Prop] {B : Type*}
    {canRoll : P.A → B → Prop} {cost : P.A → B → B}
    (h₁ : Stateful m₁ S₁ P) (h₂ : Stateful m₂ S₂ P) (Rb : B → S₁ → S₂ → Prop)
    (R₀ : S₁ → S₂ → Prop) (bad : S₁ → Prop) (drop : ∀ b t₁ t₂, Rb b t₁ t₂ → R₀ t₁ t₂)
    (step : ∀ (q : P.A) (b : B) (s₁ : S₁) (s₂ : S₂), canRoll q b → Rb b s₁ s₂ → ¬bad s₁ →
      RelWP ((h₁ q).run s₁) ((h₂ q).run s₂)
        (fun r₁ r₂ => bad r₁.2 ∨ (r₁.1 = r₂.1 ∧ Rb (cost q b) r₁.2 r₂.2)))
    (afterBad : ∀ {α : Type} (p₁ p₂ : FreeM P α) (b : B) (t₁ : S₁) (t₂ : S₂),
      p₁.IsRollBound b canRoll cost → p₂.IsRollBound b canRoll cost → bad t₁ →
      RelWP (h₁.run p₁ t₁) (h₂.run p₂ t₂) (fun z₁ _ => bad z₁.2))
    {α : Type} (p : FreeM P α) (b : B) (hp : p.IsRollBound b canRoll cost) (s₁ : S₁) (s₂ : S₂)
    (hs : bad s₁ ∨ Rb b s₁ s₂) :
    RelWP (h₁.run p s₁) (h₂.run p s₂) (fun z₁ z₂ => bad z₁.2 ∨ (z₁.1 = z₂.1 ∧ R₀ z₁.2 z₂.2)) := by
  induction p generalizing b s₁ s₂ with
  | pure x =>
    change RelWP (pure (x, s₁) : m₁ _) (pure (x, s₂) : m₂ _) _
    rw [relWP_pure]
    exact hs.imp_right fun h => ⟨rfl, drop b s₁ s₂ h⟩
  | lift_bind q k ih =>
    have hp' := (FreeM.isRollBound_liftBind_iff q k b canRoll cost).1 hp
    by_cases hb : bad s₁
    · exact relWP_mono (l := Prop) _ _ (post := fun (z₁ : _ × S₁) _ => bad z₁.2) (fun _ _ => Or.inl)
        (afterBad _ _ b s₁ s₂ hp hp hb)
    · have hR : Rb b s₁ s₂ := hs.resolve_left hb
      change RelWP (h₁.run (FreeM.liftBind q k) s₁) (h₂.run (FreeM.liftBind q k) s₂) _
      rw [run_liftBind, run_liftBind]
      refine relWP_bind_le (l := Prop) _ _ _ _ _
        (relWP_mono (l := Prop) _ _ ?_ (step q b s₁ s₂ hp'.1 hR hb))
      rintro ⟨a₁, t₁⟩ ⟨a₂, t₂⟩ (hbad | ⟨rfl, hR'⟩)
      · exact relWP_mono (l := Prop) _ _ (post := fun (z₁ : _ × S₁) _ => bad z₁.2)
          (fun _ _ => Or.inl) (afterBad _ _ (cost q b) t₁ t₂ (hp'.2 a₁) (hp'.2 a₂) hbad)
      · exact ih a₁ (cost q b) (hp'.2 a₁) t₁ t₂ (Or.inr hR')

/-- **Relational lift up to a bad event.** Consider each query run from related states whose left
state is not bad. Suppose that each such run ends with the left state bad or with equal answers in
related states. Suppose also that from a bad left state any two programs are related by the bad
postcondition. Now consider every program run from related states or from a bad left state. Then
each such run ends with the left state bad or with equal values in related states. -/
theorem relWP_run_until_bad [MAlgRelOrdered m₁ m₂ Prop]
    (h₁ : Stateful m₁ S₁ P) (h₂ : Stateful m₂ S₂ P) (R : S₁ → S₂ → Prop) (bad : S₁ → Prop)
    (step : ∀ (q : P.A) (s₁ : S₁) (s₂ : S₂), R s₁ s₂ → ¬bad s₁ →
      RelWP ((h₁ q).run s₁) ((h₂ q).run s₂)
        (fun r₁ r₂ => bad r₁.2 ∨ (r₁.1 = r₂.1 ∧ R r₁.2 r₂.2)))
    (afterBad : ∀ {α : Type} (p₁ p₂ : FreeM P α) (t₁ : S₁) (t₂ : S₂), bad t₁ →
      RelWP (h₁.run p₁ t₁) (h₂.run p₂ t₂) (fun z₁ _ => bad z₁.2))
    {α : Type} (p : FreeM P α) (s₁ : S₁) (s₂ : S₂) (hs : bad s₁ ∨ R s₁ s₂) :
    RelWP (h₁.run p s₁) (h₂.run p s₂) (fun z₁ z₂ => bad z₁.2 ∨ (z₁.1 = z₂.1 ∧ R z₁.2 z₂.2)) := by
  have hp : ∀ {β : Type} (p : FreeM P β), p.IsRollBound () (fun _ _ => True) (fun _ _ => ()) := by
    intro β p
    induction p with
    | pure x => trivial
    | lift_bind q k ih => exact (FreeM.isRollBound_liftBind_iff q k _ _ _).2 ⟨trivial, ih⟩
  exact relWP_run_until_bad_of_isRollBound h₁ h₂ (fun _ => R) R bad (fun _ _ _ h => h)
    (fun q _ s₁ s₂ _ hR hb => step q s₁ s₂ hR hb)
    (fun p₁ p₂ _ t₁ t₂ _ _ hb => afterBad p₁ p₂ t₁ t₂ hb) p () (hp p) s₁ s₂ hs

/-- **Plain relational lift.** If each query, run from related states, returns equal answers in
related states, then so does every program. No mass condition is needed. -/
theorem relWP_run [MAlgRelOrdered m₁ m₂ Prop]
    (h₁ : Stateful m₁ S₁ P) (h₂ : Stateful m₂ S₂ P) (R : S₁ → S₂ → Prop)
    (step : ∀ (q : P.A) (s₁ : S₁) (s₂ : S₂), R s₁ s₂ →
      RelWP ((h₁ q).run s₁) ((h₂ q).run s₂) (fun r₁ r₂ => r₁.1 = r₂.1 ∧ R r₁.2 r₂.2))
    {α : Type} (p : FreeM P α) (s₁ : S₁) (s₂ : S₂) (hs : R s₁ s₂) :
    RelWP (h₁.run p s₁) (h₂.run p s₂) (fun z₁ z₂ => z₁.1 = z₂.1 ∧ R z₁.2 z₂.2) := by
  have h := relWP_run_until_bad h₁ h₂ R (fun _ => False)
    (fun q s₁ s₂ hR _ => relWP_mono (l := Prop) _ _ (fun _ _ h => Or.inr h) (step q s₁ s₂ hR))
    (fun _ _ _ _ hb => hb.elim) p s₁ s₂ (Or.inr hs)
  exact relWP_mono (l := Prop) _ _ (fun _ _ h => h.resolve_left not_false) h

/-- **Absorption on the left.** If every query from a bad left state ends in a bad state, related
to the right computation `pure PUnit.unit`, then so does every program. -/
theorem relWP_run_pure_unit_of_absorbing [MAlgRelOrdered m₁ m₂ Prop] [LawfulMonad m₂]
    (h₁ : Stateful m₁ S₁ P) (bad : S₁ → Prop)
    (absorb : ∀ (q : P.A) (t : S₁), bad t →
      RelWP ((h₁ q).run t) (pure PUnit.unit : m₂ PUnit) (fun z _ => bad z.2))
    {α : Type} (p : FreeM P α) (t : S₁) (ht : bad t) :
    RelWP (h₁.run p t) (pure PUnit.unit : m₂ PUnit) (fun z _ => bad z.2) := by
  induction p generalizing t with
  | pure x =>
    change RelWP (pure (x, t) : m₁ _) (pure PUnit.unit : m₂ PUnit) _
    rw [relWP_pure]
    exact ht
  | lift_bind q k ih =>
    change RelWP (h₁.run (FreeM.liftBind q k) t) (pure PUnit.unit : m₂ PUnit) _
    rw [run_liftBind]
    refine relWP_bind_left_le (l := Prop) _ _ _ _ (relWP_mono (l := Prop) _ _ ?_ (absorb q t ht))
    rintro ⟨a, t'⟩ ⟨⟩ hbad
    exact ih a t' hbad

/-- **Mass on the right.** If every query, from every right state, is related to the left
computation `pure PUnit.unit` by the trivial postcondition, then so is every program. -/
theorem relWP_pure_unit_run [MAlgRelOrdered m₁ m₂ Prop] [LawfulMonad m₁]
    (h₂ : Stateful m₂ S₂ P)
    (total : ∀ (q : P.A) (t : S₂),
      RelWP (pure PUnit.unit : m₁ PUnit) ((h₂ q).run t) (fun _ _ => True))
    {α : Type} (p : FreeM P α) (t : S₂) :
    RelWP (pure PUnit.unit : m₁ PUnit) (h₂.run p t) (fun _ _ => True) := by
  induction p generalizing t with
  | pure x =>
    change RelWP (pure PUnit.unit : m₁ PUnit) (pure (x, t) : m₂ _) _
    rw [relWP_pure]
    trivial
  | lift_bind q k ih =>
    change RelWP (pure PUnit.unit : m₁ PUnit) (h₂.run (FreeM.liftBind q k) t) _
    rw [run_liftBind]
    refine relWP_bind_right_le (l := Prop) _ _ _ _ (relWP_mono (l := Prop) _ _ ?_ (total q t))
    rintro ⟨⟩ ⟨a, t'⟩ -
    exact ih a t'

/-- **The obligation after the bad step.** Assume left absorption from bad states
(`relWP_run_pure_unit_of_absorbing`) and right mass from every state (`relWP_pure_unit_run`).
Then any two programs run from a bad left state are related by the bad postcondition. This is
the hypothesis `afterBad` of `relWP_run_until_bad`. -/
theorem relWP_run_run_of_bad [MAlgRelOrdered m₁ m₂ Prop] [LawfulMonad m₁] [LawfulMonad m₂]
    (h₁ : Stateful m₁ S₁ P) (h₂ : Stateful m₂ S₂ P) (bad : S₁ → Prop)
    (absorb : ∀ (q : P.A) (t : S₁), bad t →
      RelWP ((h₁ q).run t) (pure PUnit.unit : m₂ PUnit) (fun z _ => bad z.2))
    (total : ∀ (q : P.A) (t : S₂),
      RelWP (pure PUnit.unit : m₁ PUnit) ((h₂ q).run t) (fun _ _ => True))
    {α : Type} (p₁ p₂ : FreeM P α) (t₁ : S₁) (t₂ : S₂) (ht : bad t₁) :
    RelWP (h₁.run p₁ t₁) (h₂.run p₂ t₂) (fun z₁ _ => bad z₁.2) := by
  rw [← bind_pure (h₁.run p₁ t₁), ← pure_bind PUnit.unit fun _ => h₂.run p₂ t₂]
  refine relWP_bind_le (l := Prop) _ _ _ _ _ (relWP_mono (l := Prop) _ _ ?_
    (relWP_run_pure_unit_of_absorbing h₁ bad absorb p₁ t₁ ht))
  intro z _ hz
  have hmap := relWP_map_left (fun _ => z) (pure PUnit.unit : m₁ PUnit) (h₂.run p₂ t₂)
    (fun z₁ _ => bad z₁.2)
    (relWP_mono (l := Prop) _ _ (fun _ _ _ => hz) (relWP_pure_unit_run h₂ total p₂ t₂))
  rwa [map_pure] at hmap

end Stateful
end Handler
end PFunctor
