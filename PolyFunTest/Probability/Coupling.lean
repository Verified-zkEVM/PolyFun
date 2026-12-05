/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Control.Monad.Measure.Relational.Algebra
public import PolyFun.Control.Monad.Measure.Relational.Deterministic
public import PolyFun.PFunctor.Free.Measure.Support

/-!
# Couplings and relational reasoning

Regression tests for measure couplings, the coupling predicates `ExpectationWP.CouplingPost` and
`ExpectationWP.RelWP`, countable support, and the relational algebra
`ExpectationWP.couplingAlgebra`. They cover equality in distribution to and from the diagonal
coupling, graph couplings, couplings concentrated on a graph, the trivial relation on equal
masses, deterministic carriers, and a relational proof about a fair coin through PolyFun's generic
relational triple rules.

They also cover the coupling constructors: strengthening a postcondition on the left, couplings
from domination with equal mass, and couplings from a joint computation. Boundary cases are zero
measures and the empty event. Infinite measures show that domination needs finite mass. A
two-point type with the trivial σ-algebra shows that it needs a measurable diagonal on the right.
-/

public section

open MeasureTheory ProbabilityTheory PFunctor ExpectationWP

namespace PolyFunTest.Probability.Coupling

/-! ## Measure couplings -/

section Measures

variable {α : Type} [MeasurableSpace α]

/-- A coupling concentrated on the diagonal has equal marginals. -/
example {μ ν : Measure α} (h : CouplingPost μ ν (· = ·)) : μ = ν := h.eq

/-- Finite measures of equal total mass are related by the trivial relation. -/
example (x y : Bool) :
    CouplingPost (2 • Measure.dirac x) (2 • Measure.dirac y) fun _ _ ↦ True :=
  couplingPost_true_iff.2 (by simp)

/-- Measures of different total mass have no coupling. -/
example (x : Bool) : ¬CouplingPost (Measure.dirac x) (0 : Measure Bool) fun _ _ ↦ True := by
  rw [couplingPost_true_iff]
  simp

/-- A coupling composes with the graph coupling of a measurable map. -/
example {μ ν : Measure Bool} (h : CouplingPost μ ν (· = ·)) :
    CouplingPost μ (ν.map not) fun a b ↦ b = !a :=
  h.trans_graph measurable_from_top ⟨⟨_, Measure.IsCoupling.graph ν measurable_from_top⟩,
    (ae_map_iff (measurable_id.prodMk measurable_from_top).aemeasurable
      MeasurableSet.of_discrete).2 (Filter.Eventually.of_forall fun _ ↦ rfl)⟩
    MeasurableSet.of_discrete fun _ _ h ↦ h ▸ rfl

/-- A coupling concentrated on the graph of `not` is the graph coupling of its first marginal. -/
example {μ ν : Measure Bool} {c : Measure (Bool × Bool)} (h : c.IsCoupling μ ν)
    (hc : ∀ᵐ z ∂c, z.2 = !z.1) : c = μ.map fun a ↦ (a, !a) :=
  h.joint_eq_map_of_ae_eq measurable_from_top hc

/-- The diagonal coupling of `ν` composes with the graph coupling of `not`, which is concentrated
on the graph of `not`. -/
example (ν : Measure Bool) :
    ((ν.map fun a ↦ (a, a)).map fun z ↦ (z.1, !z.2)).IsCoupling ν (ν.map not) :=
  (Measure.IsCoupling.refl ν).trans_of_ae_eq (Measure.IsCoupling.graph ν measurable_from_top)
    measurable_from_top
    ((ae_map_iff (measurable_id.prodMk measurable_from_top).aemeasurable
      MeasurableSet.of_discrete).2 (Filter.Eventually.of_forall fun _ ↦ rfl))

/-! ### Coupling constructors -/

/-- A predicate that holds almost everywhere on the left joins the postcondition. -/
example (x : Bool) {ν : Measure Bool} {R : Bool → Bool → Prop}
    (h : CouplingPost (Measure.dirac x) ν R) :
    CouplingPost (Measure.dirac x) ν fun a b ↦ a = x ∧ R a b :=
  h.and_of_ae_left ((ae_dirac_iff MeasurableSet.of_discrete).2 rfl)

/-- Under zero measures, the restriction may even make the postcondition false. -/
example : CouplingPost (0 : Measure Bool) (0 : Measure Bool) fun _ _ ↦ False :=
  ((couplingPost_true_iff.2 rfl).and_of_ae_left (p := fun _ ↦ False) (by simp)).mono
    fun _ _ h ↦ h.1

/-- Domination with equal mass in the form of a bad event. Off the bad event, the right outcome is
the left answer with `f` applied to the left state. -/
example {A S₁ S₂ : Type} [MeasurableSpace A] [MeasurableSpace S₁] [MeasurableSpace S₂]
    [MeasurableEq (A × S₂)] {μ₁ : Measure (A × S₁)} {μ₂ : Measure (A × S₂)} [IsFiniteMeasure μ₂]
    {bad : S₁ → Prop} (hbad : MeasurableSet {s | bad s}) {f : S₁ → S₂} (hf : Measurable f)
    (hle : (μ₁.restrict {z | ¬bad z.2}).map (fun z ↦ (z.1, f z.2)) ≤ μ₂)
    (hmass : μ₁ Set.univ = μ₂ Set.univ) :
    CouplingPost μ₁ μ₂ fun z₁ z₂ ↦ bad z₁.2 ∨ (z₁.1 = z₂.1 ∧ z₂.2 = f z₁.2) := by
  refine (couplingPost_of_map_restrict_le (hbad.compl.preimage measurable_snd)
    (measurable_fst.prodMk (hf.comp measurable_snd)) hle hmass).mono fun z₁ z₂ h ↦ ?_
  by_cases hb : bad z₁.2
  · exact Or.inl hb
  · obtain rfl := h hb
    exact Or.inr ⟨rfl, rfl⟩

/-- With the empty event, domination is vacuous and equal finite masses suffice. -/
example {μ ν : Measure Bool} [IsFiniteMeasure ν] (h : μ Set.univ = ν Set.univ) :
    CouplingPost μ ν fun a b ↦ a ∈ (∅ : Set Bool) → b = a :=
  couplingPost_of_map_restrict_le MeasurableSet.empty measurable_id
    (by simpa using Measure.zero_le ν) h

/-- An infinite Dirac mass at `true`. -/
noncomputable abbrev infTrue : Measure Bool := (⊤ : ENNReal) • Measure.dirac true

/-- Domination holds for `infTrue` and `infTrue` plus a Dirac mass at `false`, and their total
masses agree. -/
example : (infTrue.restrict Set.univ).map id ≤ infTrue + Measure.dirac false ∧
    infTrue Set.univ = (infTrue + Measure.dirac false) Set.univ := by
  refine ⟨?_, by simp [infTrue]⟩
  rw [Measure.restrict_univ, Measure.map_id]
  exact Measure.le_add_right le_rfl

/-- Yet no coupling of these measures relates every point to itself, so the finite mass in
`couplingPost_of_map_restrict_le` is needed. -/
example : ¬CouplingPost infTrue (infTrue + Measure.dirac false)
    fun a b ↦ a ∈ Set.univ → b = id a := by
  intro h
  have heq := congrArg (fun μ : Measure Bool ↦ μ {false})
    (h.mono fun _ _ hab ↦ (hab trivial).symm).eq
  simp [infTrue] at heq

/-- A joint computation with zero mass couples two failures. -/
example : RelWP (none : Option ℕ) (none : Option Bool) fun _ _ ↦ False :=
  relWP_of_joint (m₃ := Option) none rfl rfl (by simp)

/-- A joint computation whose components are the two sides couples them. -/
example : RelWP (some (2 : ℕ)) (some true) fun a b ↦ a = 2 ∧ b = true := by
  refine relWP_of_joint (m₃ := Option) (some ((2 : ℕ), true)) rfl rfl ?_
  change ∀ᵐ z ∂evalDist (pure ((2 : ℕ), true) : Option _), _
  rw [evalDist_pure, ae_dirac_eq]
  exact Filter.eventually_pure.2 ⟨rfl, rfl⟩

/-- A two-point type with the trivial σ-algebra. Its diagonal is not measurable. -/
structure TrivBool where
  /-- The underlying Boolean. -/
  val : Bool

instance : MeasurableSpace TrivBool := ⊥

/-- Every measurable set of `Unit × TrivBool` is empty or the whole space. -/
theorem measurableSet_unit_trivBool {s : Set (Unit × TrivBool)} (hs : MeasurableSet s) :
    s = ∅ ∨ s = Set.univ := by
  have hle : (inferInstance : MeasurableSpace (Unit × TrivBool)) ≤ ⊥ := by
    refine sup_le ?_ ?_
    · rintro _ ⟨u, -, rfl⟩
      rw [MeasurableSpace.measurableSet_bot_iff]
      by_cases hu : () ∈ u
      · exact Or.inr (Set.eq_univ_of_forall fun ⟨(), _⟩ ↦ hu)
      · exact Or.inl (Set.eq_empty_of_forall_notMem fun ⟨(), _⟩ ↦ hu)
    · rintro _ ⟨t, ht, rfl⟩
      rw [MeasurableSpace.measurableSet_bot_iff]
      rcases MeasurableSpace.measurableSet_bot_iff.1 ht with rfl | rfl
      · exact Or.inl Set.preimage_empty
      · exact Or.inr Set.preimage_univ
  exact MeasurableSpace.measurableSet_bot_iff.1 (hle s hs)

/-- The Dirac measure at `()`, the constant map to `false` and the Dirac measure at `false` in
`TrivBool` satisfy domination with equal finite mass. -/
example : ((Measure.dirac ()).restrict Set.univ).map (fun _ : Unit ↦ (⟨false⟩ : TrivBool)) ≤
      Measure.dirac (⟨false⟩ : TrivBool) ∧
    (Measure.dirac ()) Set.univ = (Measure.dirac (⟨false⟩ : TrivBool)) Set.univ := by
  refine ⟨le_of_eq ?_, by simp⟩
  rw [Measure.restrict_univ, Measure.map_const]
  simp

/-- Yet no coupling of these measures relates `()` to `false` almost surely. So
`couplingPost_of_map_restrict_le` needs `MeasurableEq` on the right side. -/
example : ¬CouplingPost (Measure.dirac ()) (Measure.dirac (⟨false⟩ : TrivBool))
    fun a b ↦ a ∈ Set.univ → b = (fun _ : Unit ↦ (⟨false⟩ : TrivBool)) a := by
  rintro ⟨c, hc⟩
  obtain ⟨t, hst, ht, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hc)
  rcases measurableSet_unit_trivBool ht with rfl | rfl
  · exact Set.notMem_empty _ (hst (a := ((), (⟨true⟩ : TrivBool)))
      fun h ↦ Bool.noConfusion (congrArg TrivBool.val (h (Set.mem_univ _))))
  · have h1 : c.joint Set.univ = 1 := by
      rw [← Measure.fst_univ, c.isCoupling.fst_eq]
      simp
    exact one_ne_zero (h1 ▸ h0)

end Measures

/-! ## Deterministic carriers -/

example : CountableEvalDist Id := inferInstance

example : CountableEvalDist Option := inferInstance

example : CountableEvalDist (Except String) := inferInstance

example (a b : ℕ) : RelWP (some a) (some b) (· ≤ ·) ↔ a ≤ b := by simp

example : RelWP (none : Option ℕ) (none : Option ℕ) fun _ _ ↦ False :=
  ⟨⟨0, by constructor <;> simp⟩, by simp⟩

/-- A failure and a success have different masses, so no relation holds between them. -/
example (R : ℕ → ℕ → Prop) : ¬RelWP (none : Option ℕ) (some 0) R :=
  not_relWP_of_mass_ne _ _ (by simp) R

/-- A coupling of two output measures concentrated on the diagonal gives equality in
distribution. -/
example {mx : Option ℕ} {my : Id ℕ} {c : Measure (ℕ × ℕ)}
    (hc : c.IsCoupling (evalDist mx) (evalDist my)) (hdiag : ∀ᵐ z ∂c, z.1 = z.2) :
    EvalDistEq mx my :=
  EvalDistEq.of_coupling hc hdiag

/-- Equality in distribution across carriers is the diagonal coupling. -/
example (n : ℕ) : EvalDistEq (some n) (pure n : Id ℕ) :=
  (evalDistEq_iff_relWP_eq (α := ℕ)).2
    ((relWP_pure_pure_iff (m₁ := Option) (m₂ := Id) n n _).2 rfl)

/-! ## A fair coin -/

/-- One operation whose answer is a bit. -/
@[expose, reducible] def Coin : PFunctor.{0, 0} := ⟨Unit, fun _ ↦ Bool⟩

/-- A fair coin: uniform answers on the two-point type. -/
noncomputable instance : Coin.AnswerMeasure := AnswerMeasure.uniformOfFiniteNonempty Coin

/-- One flip. -/
@[expose] def flip : FreeM Coin Bool := FreeM.lift (P := Coin) ()

example : CountableEvalDist (FreeM Coin) := inferInstance

/-- Every coin program is related to itself by equality. -/
example (program : FreeM Coin ℕ) : RelWP program program (· = ·) :=
  relWP_refl_of_countableEvalDist program

/-- Two lossless programs are related by the trivial relation. -/
example (program : FreeM Coin ℕ) (program' : FreeM Coin Bool) :
    RelWP program program' fun _ _ ↦ True :=
  (relWP_true_iff _ _).2 (by simp only [measure_univ])

/-- A program is related to its image under a map by the graph of the map. -/
example (program : FreeM Coin Bool) (f : Bool → Bool) :
    RelWP program (f <$> program) fun a b ↦ b = f a := by
  rw [RelWP, evalDist_map_of_discrete]
  exact ⟨⟨_, Measure.IsCoupling.graph _ measurable_from_top⟩,
    (ae_map_iff (measurable_id.prodMk measurable_from_top).aemeasurable
      MeasurableSet.of_discrete).2 (Filter.Eventually.of_forall fun _ ↦ rfl)⟩

/-- A coupling judgment about a coin program can require its left result to be a possible
output. -/
example (program : FreeM Coin ℕ) :
    RelWP program program fun a b ↦ a ∈ MonadAttach.support program ∧ a = b :=
  FreeM.relWP_and_mem_support_left (relWP_refl_of_countableEvalDist program)

/-- The generic relational rules of `MAlgRelOrdered` apply to coupling judgments: two coin
programs combining their flips in opposite orders are related by equality, step by step. -/
theorem xor_comm_triple :
    letI := couplingAlgebra (FreeM Coin) (FreeM Coin)
    MAlgRelOrdered.Triple True
      (do let a ← flip; let b ← flip; pure (xor a b))
      (do let a ← flip; let b ← flip; pure (xor b a)) (· = ·) := by
  let := couplingAlgebra (FreeM Coin) (FreeM Coin)
  have hflip : MAlgRelOrdered.Triple True flip flip (· = ·) := fun _ ↦
    (couplingAlgebra_relWP_iff flip flip _).2 (relWP_refl_of_countableEvalDist flip)
  refine MAlgRelOrdered.triple_bind hflip fun a a' ↦ ?_
  refine MAlgRelOrdered.triple_bind (cut := fun b b' ↦ a = a' ∧ b = b') (fun ha ↦ ?_)
    fun b b' ↦ MAlgRelOrdered.triple_pure fun ⟨ha, hb⟩ ↦ by subst ha hb; exact Bool.xor_comm _ _
  exact (couplingAlgebra_relWP_iff flip flip _).2
    (relWP_mono (relWP_refl_of_countableEvalDist flip) fun _ _ hb ↦ ⟨ha, hb⟩)

/-- The relational proof gives equality in distribution. -/
example :
    EvalDistEq (do let a ← flip; let b ← flip; pure (xor a b))
      (do let a ← flip; let b ← flip; pure (xor b a)) :=
  EvalDistEq.of_relWP_eq ((couplingAlgebra_relWP_iff _ _ _).1 (xor_comm_triple trivial))

/-! ## Universes -/

section Universes

variable {P : PFunctor.{0, 1}} [∀ a, MeasurableSpace (P.B a)] [∀ a, DiscreteMeasurableSpace (P.B a)]
  [∀ a, Countable (P.B a)] [P.AnswerMeasure]

example : CountableEvalDist (FreeM.{0, 0, 1} P) := inferInstance

example : CountableEvalDist (FreeM.{2, 0, 1} P) := inferInstance

/-- The relational algebra applies to programs whose answers live in `Type 1`. -/
noncomputable example : MAlgRelOrdered (FreeM.{0, 0, 1} P) (FreeM.{0, 0, 1} P) Prop :=
  couplingAlgebra _ _

end Universes

end PolyFunTest.Probability.Coupling
