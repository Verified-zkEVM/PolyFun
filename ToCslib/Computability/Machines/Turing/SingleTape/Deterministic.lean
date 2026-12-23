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
* `Cslib.Turing.SingleTapeTM.outputs_unique`: the output of a halting run is unique.
* `Cslib.Turing.SingleTapeTM.PolyTimeComputable.outputs`: a polynomial-time witness outputs its
  function on every input.
-/

public section

namespace Cslib.Turing.SingleTapeTM

/-- In a relation that is a partial function (deterministic), two irreducible points
reachable from a common source coincide. -/
theorem _root_.Relation.ReflTransGen.unique_of_deterministic {α : Type*} {R : α → α → Prop}
    (hdet : ∀ {a b c : α}, R a b → R a c → b = c) {a b c : α} (hb : Relation.ReflTransGen R a b)
    (hc : Relation.ReflTransGen R a c) (hbf : ∀ y, ¬ R b y) (hcf : ∀ y, ¬ R c y) : b = c := by
  rcases hb.total_of_right_unique @hdet hc with h | h
  · exact ((Relation.reflTransGen_iff_eq hbf).1 h).symm
  · exact (Relation.reflTransGen_iff_eq hcf).1 h

/-- Distinct input lists give distinct initial/halting tapes: `BiTape.mk₁` is injective. -/
theorem _root_.Cslib.Turing.BiTape.mk₁_injective {Symbol : Type} :
    Function.Injective (Cslib.Turing.BiTape.mk₁ : List Symbol → Cslib.Turing.BiTape Symbol) :=
  Function.LeftInverse.injective (g := fun t => (t.head :: t.right.toList).filterMap id) fun l => by
    cases l <;> simp [BiTape.mk₁, BiTape.nil, StackTape.mapSome]

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- A halting configuration is irreducible: no transition leaves the halting state. -/
theorem not_transitionRelation_haltCfg (tm : SingleTapeTM Symbol) (l : List Symbol) (y : tm.Cfg) :
    ¬ tm.TransitionRelation (tm.haltCfg l) y :=
  nofun

/-- The output list of a halting machine run is unique: the machine is deterministic. -/
theorem outputs_unique (tm : SingleTapeTM Symbol) {l l₁ l₂ : List Symbol}
    (h1 : tm.Outputs l l₁) (h2 : tm.Outputs l l₂) : l₁ = l₂ :=
  have hcfg : tm.haltCfg l₁ = tm.haltCfg l₂ :=
    Relation.ReflTransGen.unique_of_deterministic
      (fun hab hac => Option.some.inj (hab.symm.trans hac)) h1 h2
      (not_transitionRelation_haltCfg tm l₁) (not_transitionRelation_haltCfg tm l₂)
  BiTape.mk₁_injective (congrArg Cfg.BiTape hcfg)

@[deprecated (since := "2026-12-23")] alias Outputs_unique := outputs_unique

/-- A polynomial-time machine halts with the correct output on every input. -/
theorem PolyTimeComputable.outputs {f : List Symbol → List Symbol}
    (h : PolyTimeComputable f) (a : List Symbol) : h.tm.Outputs a (f a) :=
  let ⟨_, _, hm⟩ := h.outputsFunInTime a
  hm.reflTransGen

end Cslib.Turing.SingleTapeTM
