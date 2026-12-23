/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/

module

public import PolyFun.Control.Monad.Measure.Event
public import PolyFun.Control.Monad.Measure.Relational.Algebra
public import PolyFun.PFunctor.Handler.Stateful.Relational
public import PolyFun.PFunctor.Handler.Stateful.Relational.Context

/-!
# Couplings of stateful handler runs up to a bad event

This file reads the relational lifts of `PolyFun.PFunctor.Handler.Stateful.Relational` in the
coupling algebra `ExpectationWP.couplingAlgebra m₁ m₂`, installed as a local instance. There a
relational judgment asks for a coupling of the two output measures under which the postcondition
holds almost everywhere. The coupling algebra takes these measures in the discrete structures on
the outputs.

`Stateful.relWP_run_until_bad_of_lossless` couples two runs up to a bad event of the left state.
Besides the per-query coupling from related states that are not bad, it needs three per-query
hypotheses after the bad step. The left handler is lossless from bad states. It also stays in bad
states almost surely. The right handler is lossless from every state. Losslessness is stated as
failure probability zero (`prFail`), which needs no measurable structure on the answers. A
coupling needs equal masses, and these hypotheses supply them after the bad step, where the two
sides may run different programs. Without left or right losslessness the conclusion can fail, and
equal per-query masses do not replace them. The regression tests give a counterexample for each
case. The three hypotheses are what the proof uses. They are not necessary for the conclusion: if
both handlers fail at every query, the conclusion holds. Under `LosslessEvalDistSemantics` both
mass hypotheses hold automatically (`Stateful.relWP_run_until_bad_of_losslessEvalDistSemantics`).

`Stateful.prEvent_run_le_add_prEvent_bad` and `Stateful.prEvent_run_right_le_add_prEvent_bad`
bound the probability of an event of the returned value on one side. The bound is its probability
on the other side plus the probability that the left run ends in a bad state. For every event they
bound the difference of the two event probabilities by the probability of the bad event.

`Stateful.prEvent_run_bind_le_add_prEvent_bad` compares the runs of `p >>= f₁` and `p >>= f₂` under
two handlers that answer every query alike from related states. If every pair of continuations is
coupled up to a bad event of the left outcome, the event bound holds for the two whole runs. It
passes the shared prefix `p` with `Stateful.relWP_run_bind_congr`.
`Stateful.prEvent_run_bind_le_add_prEvent_bad_self` is the case of one handler run twice from the
same state, where every query is coupled with itself by equality
(`ExpectationWP.relWP_refl_of_countableEvalDist`). Each has a form for the right side, with
`right` in its name.
-/

public section

open MeasureTheory MAlgRelOrdered

universe w₁ w₂ uA

namespace PFunctor
namespace Handler
namespace Stateful

attribute [local instance] ExpectationWP.couplingAlgebra

variable {m₁ : Type → Type w₁} {m₂ : Type → Type w₂} [Monad m₁] [Monad m₂]
  [LawfulMonad m₁] [LawfulMonad m₂] [EvalDistSemantics m₁] [EvalDistSemantics m₂]
  [LawfulEvalDistSemantics m₁] [LawfulEvalDistSemantics m₂]
  [CountableEvalDist m₁] [CountableEvalDist m₂]
variable {P : PFunctor.{uA, 0}} {S₁ S₂ : Type}

/-- **Coupling of two runs up to a bad event.** In the coupling algebra, consider each query from
related states whose left state is not bad. Suppose that each such query is coupled so that the
left state becomes bad or the answers agree in related states. Suppose also that from a bad left
state the left handler never fails (`prFail` zero) and stays in bad states almost surely. Suppose
finally that the right handler never fails from any state. Now consider the runs of every program
from related states, or from a bad left state. Then these runs are coupled so that the left run
ends in a bad state or both return the same value in related states. -/
theorem relWP_run_until_bad_of_lossless
    (h₁ : Stateful m₁ S₁ P) (h₂ : Stateful m₂ S₂ P) (R : S₁ → S₂ → Prop) (bad : S₁ → Prop)
    (step : ∀ (q : P.A) (s₁ : S₁) (s₂ : S₂), R s₁ s₂ → ¬bad s₁ →
      RelWP ((h₁ q).run s₁) ((h₂ q).run s₂)
        (fun r₁ r₂ => bad r₁.2 ∨ (r₁.1 = r₂.1 ∧ R r₁.2 r₂.2)))
    (lossless₁ : ∀ (q : P.A) (t : S₁), bad t → prFail ((h₁ q).run t) = 0)
    (absorb₁ : ∀ (q : P.A) (t : S₁), bad t →
      letI : MeasurableSpace (P.B q × S₁) := ⊤
      ∀ᵐ z ∂evalDist ((h₁ q).run t), bad z.2)
    (lossless₂ : ∀ (q : P.A) (t : S₂), prFail ((h₂ q).run t) = 0)
    {α : Type} (p : FreeM P α) (s₁ : S₁) (s₂ : S₂) (hs : bad s₁ ∨ R s₁ s₂) :
    RelWP (h₁.run p s₁) (h₂.run p s₂) (fun z₁ z₂ => bad z₁.2 ∨ (z₁.1 = z₂.1 ∧ R z₁.2 z₂.2)) := by
  refine relWP_run_until_bad h₁ h₂ R bad step (relWP_run_run_of_bad h₁ h₂ bad ?_ ?_) p s₁ s₂ hs
  · intro q t ht
    let _ : MeasurableSpace (P.B q × S₁) := ⊤
    let _ : MeasurableSpace PUnit := ⊤
    change ExpectationWP.CouplingPost (evalDist ((h₁ q).run t))
      (evalDist (pure PUnit.unit : m₂ PUnit)) (fun z _ => bad z.2)
    have hl : evalDist ((h₁ q).run t) Set.univ = 1 :=
      le_antisymm (evalDist_apply_univ_le_one _) (tsub_eq_zero_iff_le.1
        ((prFail_eq_one_sub_evalDist_univ _).symm.trans (lossless₁ q t ht)))
    rw [evalDist_pure]
    exact (ExpectationWP.couplingPost_dirac_right_iff MeasurableSet.of_discrete).2
      ⟨hl, absorb₁ q t ht⟩
  · intro q t
    let _ : MeasurableSpace (P.B q × S₂) := ⊤
    let _ : MeasurableSpace PUnit := ⊤
    change ExpectationWP.RelWP (pure PUnit.unit : m₁ PUnit) ((h₂ q).run t) (fun _ _ => True)
    have hl : evalDist ((h₂ q).run t) Set.univ = 1 :=
      le_antisymm (evalDist_apply_univ_le_one _) (tsub_eq_zero_iff_le.1
        ((prFail_eq_one_sub_evalDist_univ _).symm.trans (lossless₂ q t)))
    rw [ExpectationWP.relWP_true_iff, evalDist_pure, measure_univ, hl]

/-- This is `relWP_run_until_bad_of_lossless` for lossless semantics. The per-query coupling from
related states that are not bad and almost sure absorption of the left handler in bad states
suffice. -/
theorem relWP_run_until_bad_of_losslessEvalDistSemantics
    [LosslessEvalDistSemantics m₁] [LosslessEvalDistSemantics m₂]
    (h₁ : Stateful m₁ S₁ P) (h₂ : Stateful m₂ S₂ P) (R : S₁ → S₂ → Prop) (bad : S₁ → Prop)
    (step : ∀ (q : P.A) (s₁ : S₁) (s₂ : S₂), R s₁ s₂ → ¬bad s₁ →
      RelWP ((h₁ q).run s₁) ((h₂ q).run s₂)
        (fun r₁ r₂ => bad r₁.2 ∨ (r₁.1 = r₂.1 ∧ R r₁.2 r₂.2)))
    (absorb₁ : ∀ (q : P.A) (t : S₁), bad t →
      letI : MeasurableSpace (P.B q × S₁) := ⊤
      ∀ᵐ z ∂evalDist ((h₁ q).run t), bad z.2)
    {α : Type} (p : FreeM P α) (s₁ : S₁) (s₂ : S₂) (hs : bad s₁ ∨ R s₁ s₂) :
    RelWP (h₁.run p s₁) (h₂.run p s₂) (fun z₁ z₂ => bad z₁.2 ∨ (z₁.1 = z₂.1 ∧ R z₁.2 z₂.2)) :=
  relWP_run_until_bad_of_lossless h₁ h₂ R bad step
    (fun _ _ _ => prFail_eq_zero_of_lossless _) absorb₁
    (fun _ _ => prFail_eq_zero_of_lossless _) p s₁ s₂ hs

/-- **Event bound up to a bad event, left side.** Assume the hypotheses of
`relWP_run_until_bad_of_lossless`, and let `E` be an event of the returned value. Then the
probability of `E` for the left run is at most a sum. The sum adds the probability of `E` for the
right run and the probability that the left run ends in a bad state. -/
theorem prEvent_run_le_add_prEvent_bad
    (h₁ : Stateful m₁ S₁ P) (h₂ : Stateful m₂ S₂ P) (R : S₁ → S₂ → Prop) (bad : S₁ → Prop)
    (step : ∀ (q : P.A) (s₁ : S₁) (s₂ : S₂), R s₁ s₂ → ¬bad s₁ →
      RelWP ((h₁ q).run s₁) ((h₂ q).run s₂)
        (fun r₁ r₂ => bad r₁.2 ∨ (r₁.1 = r₂.1 ∧ R r₁.2 r₂.2)))
    (lossless₁ : ∀ (q : P.A) (t : S₁), bad t → prFail ((h₁ q).run t) = 0)
    (absorb₁ : ∀ (q : P.A) (t : S₁), bad t →
      letI : MeasurableSpace (P.B q × S₁) := ⊤
      ∀ᵐ z ∂evalDist ((h₁ q).run t), bad z.2)
    (lossless₂ : ∀ (q : P.A) (t : S₂), prFail ((h₂ q).run t) = 0)
    {α : Type} (E : α → Prop) (p : FreeM P α) (s₁ : S₁) (s₂ : S₂) (hs : bad s₁ ∨ R s₁ s₂) :
    prEvent ((fun z => E z.1) <$> h₁.run p s₁) ≤
      prEvent ((fun z => E z.1) <$> h₂.run p s₂) +
        prEvent ((fun z => bad z.2) <$> h₁.run p s₁) := by
  have h := relWP_run_until_bad_of_lossless h₁ h₂ R bad step lossless₁ absorb₁ lossless₂ p s₁ s₂ hs
  let _ : MeasurableSpace (α × S₁) := ⊤
  let _ : MeasurableSpace (α × S₂) := ⊤
  refine ((ExpectationWP.couplingAlgebra_relWP_iff _ _ _).1 h).prEvent_le_add
    .of_discrete .of_discrete .of_discrete ?_
  rintro ⟨a₁, t₁⟩ ⟨a₂, t₂⟩ (hb | ⟨rfl, -⟩) hE
  · exact Or.inr hb
  · exact Or.inl hE

/-- **Event bound up to a bad event, right side.** Assume the hypotheses of
`relWP_run_until_bad_of_lossless`, and let `E` be an event of the returned value. Then the
probability of `E` for the right run is at most a sum. The sum adds the probability of `E` for the
left run and the probability that the left run ends in a bad state. -/
theorem prEvent_run_right_le_add_prEvent_bad
    (h₁ : Stateful m₁ S₁ P) (h₂ : Stateful m₂ S₂ P) (R : S₁ → S₂ → Prop) (bad : S₁ → Prop)
    (step : ∀ (q : P.A) (s₁ : S₁) (s₂ : S₂), R s₁ s₂ → ¬bad s₁ →
      RelWP ((h₁ q).run s₁) ((h₂ q).run s₂)
        (fun r₁ r₂ => bad r₁.2 ∨ (r₁.1 = r₂.1 ∧ R r₁.2 r₂.2)))
    (lossless₁ : ∀ (q : P.A) (t : S₁), bad t → prFail ((h₁ q).run t) = 0)
    (absorb₁ : ∀ (q : P.A) (t : S₁), bad t →
      letI : MeasurableSpace (P.B q × S₁) := ⊤
      ∀ᵐ z ∂evalDist ((h₁ q).run t), bad z.2)
    (lossless₂ : ∀ (q : P.A) (t : S₂), prFail ((h₂ q).run t) = 0)
    {α : Type} (E : α → Prop) (p : FreeM P α) (s₁ : S₁) (s₂ : S₂) (hs : bad s₁ ∨ R s₁ s₂) :
    prEvent ((fun z => E z.1) <$> h₂.run p s₂) ≤
      prEvent ((fun z => E z.1) <$> h₁.run p s₁) +
        prEvent ((fun z => bad z.2) <$> h₁.run p s₁) := by
  have h := relWP_run_until_bad_of_lossless h₁ h₂ R bad step lossless₁ absorb₁ lossless₂ p s₁ s₂ hs
  let _ : MeasurableSpace (α × S₁) := ⊤
  let _ : MeasurableSpace (α × S₂) := ⊤
  refine ((ExpectationWP.couplingAlgebra_relWP_iff _ _ _).1 h).prEvent_right_le_add
    .of_discrete .of_discrete .of_discrete ?_
  rintro ⟨a₁, t₁⟩ ⟨a₂, t₂⟩ (hb | ⟨rfl, -⟩) hE
  · exact Or.inr hb
  · exact Or.inl hE

/-- **Event bound after a shared prefix.** Suppose that each query, run from related states,
returns equal answers in related states. Suppose also that for every value `b` of the prefix, the
runs of `f₁ b` and `f₂ b` from related states are coupled so that the left outcome is bad, or `E₁`
on the left implies `E₂` on the right. Then `E₁` has at most the probability in the run of
`p >>= f₁` that `E₂` has in the run of `p >>= f₂`, plus the probability that the first run ends in
a bad outcome. An outcome is a returned value with a final state. -/
theorem prEvent_run_bind_le_add_prEvent_bad
    (h₁ : Stateful m₁ S₁ P) (h₂ : Stateful m₂ S₂ P) (R : S₁ → S₂ → Prop)
    (step : ∀ (q : P.A) (s₁ : S₁) (s₂ : S₂), R s₁ s₂ →
      RelWP ((h₁ q).run s₁) ((h₂ q).run s₂) (fun r₁ r₂ => r₁.1 = r₂.1 ∧ R r₁.2 r₂.2))
    {β α₁ α₂ : Type} (p : FreeM P β) {f₁ : β → FreeM P α₁} {f₂ : β → FreeM P α₂}
    {bad E₁ : α₁ × S₁ → Prop} {E₂ : α₂ × S₂ → Prop}
    (hf : ∀ (b : β) (s₁ : S₁) (s₂ : S₂), R s₁ s₂ →
      RelWP (h₁.run (f₁ b) s₁) (h₂.run (f₂ b) s₂) (fun z₁ z₂ => bad z₁ ∨ (E₁ z₁ → E₂ z₂)))
    (s₁ : S₁) (s₂ : S₂) (hs : R s₁ s₂) :
    prEvent (E₁ <$> h₁.run (p >>= f₁) s₁) ≤
      prEvent (E₂ <$> h₂.run (p >>= f₂) s₂) + prEvent (bad <$> h₁.run (p >>= f₁) s₁) := by
  have h := relWP_run_bind_congr h₁ h₂ R step p hf s₁ s₂ hs
  let _ : MeasurableSpace (α₁ × S₁) := ⊤
  let _ : MeasurableSpace (α₂ × S₂) := ⊤
  exact ((ExpectationWP.couplingAlgebra_relWP_iff _ _ _).1 h).prEvent_le_add
    .of_discrete .of_discrete .of_discrete fun _ _ h hE => (h.imp_right fun h => h hE).symm

/-- **Event bound after a shared prefix, right side.** This is `prEvent_run_bind_le_add_prEvent_bad`
with the two runs exchanged and the bad event still on the left. If the left outcome is bad, or `E₂`
on the right implies `E₁` on the left, then `E₂` has at most the probability of `E₁` plus the
probability that the first run ends in a bad outcome. -/
theorem prEvent_run_bind_right_le_add_prEvent_bad
    (h₁ : Stateful m₁ S₁ P) (h₂ : Stateful m₂ S₂ P) (R : S₁ → S₂ → Prop)
    (step : ∀ (q : P.A) (s₁ : S₁) (s₂ : S₂), R s₁ s₂ →
      RelWP ((h₁ q).run s₁) ((h₂ q).run s₂) (fun r₁ r₂ => r₁.1 = r₂.1 ∧ R r₁.2 r₂.2))
    {β α₁ α₂ : Type} (p : FreeM P β) {f₁ : β → FreeM P α₁} {f₂ : β → FreeM P α₂}
    {bad E₁ : α₁ × S₁ → Prop} {E₂ : α₂ × S₂ → Prop}
    (hf : ∀ (b : β) (s₁ : S₁) (s₂ : S₂), R s₁ s₂ →
      RelWP (h₁.run (f₁ b) s₁) (h₂.run (f₂ b) s₂) (fun z₁ z₂ => bad z₁ ∨ (E₂ z₂ → E₁ z₁)))
    (s₁ : S₁) (s₂ : S₂) (hs : R s₁ s₂) :
    prEvent (E₂ <$> h₂.run (p >>= f₂) s₂) ≤
      prEvent (E₁ <$> h₁.run (p >>= f₁) s₁) + prEvent (bad <$> h₁.run (p >>= f₁) s₁) := by
  have h := relWP_run_bind_congr h₁ h₂ R step p hf s₁ s₂ hs
  let _ : MeasurableSpace (α₁ × S₁) := ⊤
  let _ : MeasurableSpace (α₂ × S₂) := ⊤
  exact ((ExpectationWP.couplingAlgebra_relWP_iff _ _ _).1 h).prEvent_right_le_add
    .of_discrete .of_discrete .of_discrete fun _ _ h hE => (h.imp_right fun h => h hE).symm

omit [LawfulMonad m₁] in
/-- A query run twice from one state is coupled with itself by equality. -/
private theorem relWP_query_self (h : Stateful m₁ S₁ P) (q : P.A) (s₁ s₂ : S₁) (hs : s₁ = s₂) :
    RelWP ((h q).run s₁) ((h q).run s₂) (fun r₁ r₂ => r₁.1 = r₂.1 ∧ r₁.2 = r₂.2) := by
  subst hs
  let _ : MeasurableSpace (P.B q × S₁) := ⊤
  exact relWP_mono (l := Prop) _ _ (fun _ _ => Prod.ext_iff.1)
    (ExpectationWP.relWP_refl_of_countableEvalDist ((h q).run s₁))

/-- **Event bound after a shared prefix, one handler.** Run one handler `h` on `p >>= f₁` and
`p >>= f₂` from the same state. Suppose that for every value `b` of the prefix and every state, the
runs of `f₁ b` and `f₂ b` are coupled so that the left outcome is bad or the two outcomes are
equal. Then every event `E` of the outcome has at most its probability for the second run plus the
probability that the first run ends in a bad outcome. -/
theorem prEvent_run_bind_le_add_prEvent_bad_self
    (h : Stateful m₁ S₁ P) {β α : Type} (p : FreeM P β) {f₁ f₂ : β → FreeM P α}
    {bad : α × S₁ → Prop}
    (hf : ∀ (b : β) (s : S₁),
      RelWP (h.run (f₁ b) s) (h.run (f₂ b) s) (fun z₁ z₂ => bad z₁ ∨ z₁ = z₂))
    (E : α × S₁ → Prop) (s : S₁) :
    prEvent (E <$> h.run (p >>= f₁) s) ≤
      prEvent (E <$> h.run (p >>= f₂) s) + prEvent (bad <$> h.run (p >>= f₁) s) := by
  refine prEvent_run_bind_le_add_prEvent_bad h h (· = ·) (relWP_query_self h) p ?_ s s rfl
  rintro b s _ rfl
  exact relWP_mono (l := Prop) _ _ (fun _ _ => Or.imp_right fun h hE => h ▸ hE) (hf b s)

/-- **Event bound after a shared prefix, one handler, right side.** Under the hypothesis of
`prEvent_run_bind_le_add_prEvent_bad_self`, every event `E` of the outcome has at most its
probability for the first run plus the probability that the first run ends in a bad outcome. The two
theorems together bound the difference of the two probabilities by that of the bad event. -/
theorem prEvent_run_bind_right_le_add_prEvent_bad_self
    (h : Stateful m₁ S₁ P) {β α : Type} (p : FreeM P β) {f₁ f₂ : β → FreeM P α}
    {bad : α × S₁ → Prop}
    (hf : ∀ (b : β) (s : S₁),
      RelWP (h.run (f₁ b) s) (h.run (f₂ b) s) (fun z₁ z₂ => bad z₁ ∨ z₁ = z₂))
    (E : α × S₁ → Prop) (s : S₁) :
    prEvent (E <$> h.run (p >>= f₂) s) ≤
      prEvent (E <$> h.run (p >>= f₁) s) + prEvent (bad <$> h.run (p >>= f₁) s) := by
  refine prEvent_run_bind_right_le_add_prEvent_bad h h (· = ·) (relWP_query_self h) p ?_ s s rfl
  rintro b s _ rfl
  exact relWP_mono (l := Prop) _ _ (fun _ _ => Or.imp_right fun h hE => h ▸ hE) (hf b s)

end Stateful
end Handler
end PFunctor
