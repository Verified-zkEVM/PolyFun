/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Elias Judin
-/

module

public import Cslib.Computability.Machines.Turing.SingleTape.Deterministic

/-!
# The output of a single-tape machine is unique

CSLib's `SingleTapeTM.Outputs` is a relation between an input and an output. The transition relation
is a partial function and leaves no halting configuration, so a machine has at most one output on
each input.

## Main statements

* `Relation.ReflTransGen.unique_of_deterministic`: under a deterministic relation, two irreducible
  points reachable from one source coincide.
* `Cslib.Turing.BiTape.mk₁_injective`: distinct lists give distinct initial tapes.
* `Cslib.Turing.SingleTapeTM.Outputs_unique`: the output of a halting run is unique.
* `Cslib.Turing.SingleTapeTM.PolyTimeComputable.outputs`: a polynomial-time witness outputs its
  function on every input.
-/

public section

namespace Cslib.Turing.SingleTapeTM

/-- In a relation that is a partial function (deterministic), two irreducible points
reachable from a common source coincide. -/
theorem _root_.Relation.ReflTransGen.unique_of_deterministic
    {α : Type*} {R : α → α → Prop}
    (hdet : ∀ {a b c : α}, R a b → R a c → b = c)
    {a b c : α} (hb : Relation.ReflTransGen R a b) (hc : Relation.ReflTransGen R a c)
    (hbf : ∀ y, ¬ R b y) (hcf : ∀ y, ¬ R c y) : b = c := by
  induction hb using Relation.ReflTransGen.head_induction_on with
  | refl =>
      rcases hc.cases_head with h | ⟨y, hy, _⟩
      · exact h
      · exact absurd hy (hbf y)
  | head h' _ ih =>
      rename_i a' _
      rcases hc.cases_head with h | ⟨y, hy, hyc⟩
      · exact absurd (h ▸ h') (hcf a')
      · rw [hdet h' hy] at ih; exact ih hyc

/-- Distinct input lists give distinct initial/halting tapes: `BiTape.mk₁` is injective. -/
theorem _root_.Cslib.Turing.BiTape.mk₁_injective {Symbol : Type} :
    Function.Injective (Cslib.Turing.BiTape.mk₁ : List Symbol → Cslib.Turing.BiTape Symbol) := by
  intro l₁ l₂ h
  cases l₁ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t => simp [Cslib.Turing.BiTape.mk₁, Cslib.Turing.BiTape.nil] at h
  | cons a s =>
    cases l₂ with
    | nil => simp [Cslib.Turing.BiTape.mk₁, Cslib.Turing.BiTape.nil] at h
    | cons b t =>
      simp only [Cslib.Turing.BiTape.mk₁, Cslib.Turing.BiTape.mk.injEq, Option.some.injEq] at h
      obtain ⟨hab, -, hst⟩ := h
      have : (s.map some) = (t.map some) := by
        have := congrArg Cslib.Turing.StackTape.toList hst
        simpa [Cslib.Turing.StackTape.mapSome] using this
      have hst' : s = t := List.map_injective_iff.mpr (Option.some_injective _) this
      rw [hab, hst']

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- A halting configuration is irreducible: no transition leaves the halting state. -/
theorem not_transitionRelation_haltCfg (tm : SingleTapeTM Symbol) (l : List Symbol)
    (y : tm.Cfg) : ¬ tm.TransitionRelation (tm.haltCfg l) y := by
  intro hy
  simp only [TransitionRelation, haltCfg, step] at hy
  exact absurd hy (by simp)

/-- The output list of a halting machine run is unique: the machine is deterministic. -/
theorem Outputs_unique (tm : SingleTapeTM Symbol) {l l₁ l₂ : List Symbol}
    (h1 : tm.Outputs l l₁) (h2 : tm.Outputs l l₂) : l₁ = l₂ := by
  have hcfg : tm.haltCfg l₁ = tm.haltCfg l₂ := by
    refine Relation.ReflTransGen.unique_of_deterministic (R := tm.TransitionRelation)
      (fun {a b c} hab hac => ?_) h1 h2 (not_transitionRelation_haltCfg tm l₁)
      (not_transitionRelation_haltCfg tm l₂)
    rw [TransitionRelation] at hab hac
    rw [hab] at hac
    exact Option.some.inj hac
  have := congrArg Cfg.BiTape hcfg
  simp only [haltCfg] at this
  exact Cslib.Turing.BiTape.mk₁_injective this

/-- A polynomial-time machine halts with the correct output on every input. -/
theorem PolyTimeComputable.outputs {f : List Symbol → List Symbol}
    (h : PolyTimeComputable f) (a : List Symbol) : h.tm.Outputs a (f a) := by
  obtain ⟨m, _, hm⟩ := h.outputsFunInTime a
  exact hm.reflTransGen

end Cslib.Turing.SingleTapeTM
