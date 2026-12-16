/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Open.ActivationObservation
public import PolyFun.Interaction.Open.EmulatesWithin
public import PolyFun.Interaction.Open.OpenProcessModel
public import PolyFun.Interaction.Open.OpenSyntax.AtomSubTheory

/-!
# Sub-theory examples

Checks that the allowed-systems layer behaves as intended:

* strict plug/wire factorization makes every sub-theory plug-closed by instance search, and
  `SubTheory.top` is plug-closed over any theory,
* the lattice notation reduces to `SubTheory.top`, `SubTheory.inf` and `SubTheory.le`,
* the relativized `plug` theorem elaborates on the process-backed `openTheory`, and the
  relativized `par` and `wire` theorems need no plug-closure there, and
* a simulator that replaces every allowed context with a forbidden atom does not preserve
  allowedness.
-/

@[expose] public section

universe u v w w'

namespace Interaction.Open.SubTheoryExamples

/-!
### Plug closure by instance search

Every sub-theory of a theory with strict plug/wire factorization is plug-closed by instance
search, and so is `SubTheory.top` over any theory. These checks fail if either instance gains a
hypothesis or stops firing.
-/

/-- The class allowing everything is plug-closed without any assumption on the
theory. -/
example {T : OpenTheory.{u}} : (SubTheory.top T).IsPlugClosed := inferInstance

/-- Strict plug/wire factorization gives *every* sub-theory plug-closure, so
instance synthesis needs no help on a compact-closed theory. -/
example {S : OpenTheory.{u}} [OpenTheory.HasPlugWireFactor S] (E : SubTheory S) :
    E.IsPlugClosed := inferInstance

/-!
### Lattice notation

`⊤`, `⊓` and the lattice order reduce to `SubTheory.top`, `SubTheory.inf` and `SubTheory.le` at
instance transparency, where `top_mem`, `inf_mem` and the order lemmas are stated. These checks
fail if the lattice instances are rebuilt so that the notation does not reduce to them.
-/

section Lattice

variable {T : OpenTheory.{u}} (D₁ D₂ : SubTheory T)

/-- Standard notation reduces to the named constructions. -/
example : (⊤ : SubTheory T) = SubTheory.top T := by with_reducible_and_instances rfl

example : D₁ ⊓ D₂ = SubTheory.inf D₁ D₂ := by with_reducible_and_instances rfl

/-- The order of the lattice instance is the order that the `SubTheory` lemmas state. -/
example : @LE.le (SubTheory T) Preorder.toLE D₁ D₂ ↔ SubTheory.le D₁ D₂ := by
  with_reducible_and_instances exact Iff.rfl

end Lattice

/-! ### The relativized `plug` theorem on the process model

`openTheory` has no `OpenTheory.HasPlugWireFactor` instance, so it cannot reach
the relativized `plug` theorem by strict factorization. It reaches it from
`Observation.RespectsPlugComm` alone, however that class is earned — which is
the point of stating the structural input on the observation rather than on the
theory. -/

section ProcessModel

variable (Party : Type u) (m : Type w → Type w') [Monad m]
    (schedulerSampler : m (ULift.{w, 0} Bool))
    (Obs : Observation (openTheory.{u, v, w, w'} Party m schedulerSampler))
    [Obs.RespectsPlugComm]
    (D : SubTheory (openTheory.{u, v, w, w'} Party m schedulerSampler))

example {Δ : PortBoundary}
    {real ideal : (openTheory.{u, v, w, w'} Party m schedulerSampler).Obj Δ}
    {K_real K_ideal : (openTheory.{u, v, w, w'} Party m schedulerSampler).Plug Δ}
    (hProt : EmulatesWithin D real ideal Obs) (hEnv : EmulatesWithin D K_real K_ideal Obs)
    (hKreal : D.mem K_real) (hIdeal : D.mem ideal) :
    Obs.rel ((openTheory.{u, v, w, w'} Party m schedulerSampler).close real K_real)
      ((openTheory.{u, v, w, w'} Party m schedulerSampler).close ideal K_ideal) :=
  EmulatesWithin.plug_compose hProt hEnv hKreal hIdeal

end ProcessModel

/-! ### The relativized `par` and `wire` theorems on the process model

`Observation.activation` respects factorization on `openTheory`, but an arbitrary allowed class
there is not plug-closed. These checks fail if `EmulatesWithin.par_compose` or `wire_compose`
comes to need plug-closure. -/

section ProcessModelActivation

variable (Party : Type u) (m : Type w → Type w') (schedulerSampler : m (ULift.{w, 0} Bool))
    (D : SubTheory (openTheory.{u, v, w, w'} Party m schedulerSampler))

/-- Instance search finds no plug-closure for `D` here, so `par_compose` applies without one. -/
example {Δ₁ Δ₂ : PortBoundary}
    {real₁ ideal₁ : (openTheory.{u, v, w, w'} Party m schedulerSampler).Obj Δ₁}
    {real₂ ideal₂ : (openTheory.{u, v, w, w'} Party m schedulerSampler).Obj Δ₂}
    (h₁ : EmulatesWithin D real₁ ideal₁
      (Observation.activation.{u, v, w, w'} Party m schedulerSampler))
    (h₂ : EmulatesWithin D real₂ ideal₂
      (Observation.activation.{u, v, w, w'} Party m schedulerSampler))
    (hReal₂ : D.mem real₂) (hIdeal₁ : D.mem ideal₁) :
    EmulatesWithin D ((openTheory.{u, v, w, w'} Party m schedulerSampler).par real₁ real₂)
      ((openTheory.{u, v, w, w'} Party m schedulerSampler).par ideal₁ ideal₂)
      (Observation.activation.{u, v, w, w'} Party m schedulerSampler) := by
  fail_if_success have : D.IsPlugClosed := inferInstance
  exact EmulatesWithin.par_compose h₁ h₂ hReal₂ hIdeal₁

example {Δ₁ Γ Δ₂ : PortBoundary}
    {real₁ ideal₁ :
      (openTheory.{u, v, w, w'} Party m schedulerSampler).Obj (PortBoundary.tensor Δ₁ Γ)}
    {real₂ ideal₂ : (openTheory.{u, v, w, w'} Party m schedulerSampler).Obj
      (PortBoundary.tensor (PortBoundary.swap Γ) Δ₂)}
    (h₁ : EmulatesWithin D real₁ ideal₁
      (Observation.activation.{u, v, w, w'} Party m schedulerSampler))
    (h₂ : EmulatesWithin D real₂ ideal₂
      (Observation.activation.{u, v, w, w'} Party m schedulerSampler))
    (hReal₂ : D.mem real₂) (hIdeal₁ : D.mem ideal₁) :
    EmulatesWithin D ((openTheory.{u, v, w, w'} Party m schedulerSampler).wire real₁ real₂)
      ((openTheory.{u, v, w, w'} Party m schedulerSampler).wire ideal₁ ideal₂)
      (Observation.activation.{u, v, w, w'} Party m schedulerSampler) :=
  EmulatesWithin.wire_compose h₁ h₂ hReal₂ hIdeal₁

end ProcessModelActivation

/-!
### A toy signature and a counting semantics

Fixtures for the check below. Interpreting atoms by their count of forbidden atoms shows that the
sub-theory generated by the allowed atoms excludes `ToyAtom.bad`.
-/

section Atoms

/-- A two-generator signature: one component we are willing to use and one we
are not. -/
inductive ToyAtom : PortBoundary → Type where
  /-- An allowed primitive component at boundary `Δ`. -/
  | good (Δ : PortBoundary) : ToyAtom Δ
  /-- A forbidden primitive component at boundary `Δ`. -/
  | bad (Δ : PortBoundary) : ToyAtom Δ

/-- The allowed-atom predicate: `good` yes, `bad` no. -/
def toyAllowed : ∀ {Δ : PortBoundary}, ToyAtom Δ → Prop
  | _, .good _ => True
  | _, .bad _ => False

/-- A quotient-respecting semantics that counts forbidden atoms. All boundary
operations preserve or add counts, so the open-theory equations preserve the
result. -/
structure AtomCountObj (Δ : PortBoundary) where
  count : Nat

abbrev atomCountTheory : OpenTheory where
  Obj := AtomCountObj
  map := fun _ n => ⟨n.count⟩
  par := fun n₁ n₂ => ⟨n₁.count + n₂.count⟩
  wire := fun n₁ n₂ => ⟨n₁.count + n₂.count⟩
  plug := fun n₁ n₂ => ⟨n₁.count + n₂.count⟩

instance : OpenTheory.HasPlugWireFactor atomCountTheory where
  map_id := by intro _ W; cases W; rfl
  map_comp := by intro _ _ _ _ _ W; cases W; rfl
  map_par := by intro _ _ _ _ _ _ W₁ W₂; cases W₁; cases W₂; rfl
  map_wire := by intro _ _ _ _ _ _ _ W₁ W₂; cases W₁; cases W₂; rfl
  map_plug := by intro _ _ _ W K; cases W; cases K; rfl
  unit := ⟨0⟩
  par_assoc := by
    intro _ _ _ W₁ W₂ W₃
    cases W₁; cases W₂; cases W₃
    simp [atomCountTheory, Nat.add_assoc]
  par_comm := by
    intro _ _ W₁ W₂
    cases W₁; cases W₂
    simp [atomCountTheory, Nat.add_comm]
  par_leftUnit := by intro _ W; cases W; simp [atomCountTheory]
  par_rightUnit := by intro _ W; cases W; simp [atomCountTheory]
  wire_assoc := by
    intro _ _ _ _ W₁ W₂ W₃
    cases W₁; cases W₂; cases W₃
    simp [atomCountTheory, Nat.add_assoc]
  wire_par_superpose := by
    intro _ _ _ _ W₁ W₂ W₃
    cases W₁; cases W₂; cases W₃
    simp [atomCountTheory, Nat.add_assoc]
  wire_comm := by
    intro _ _ _ W₁ W₂
    cases W₁; cases W₂
    simp [atomCountTheory, Nat.add_comm]
  idWire := fun _ => ⟨0⟩
  wire_idWire := by intro _ _ W; cases W; simp [atomCountTheory]
  wire_idWire_right := by intro _ _ W; cases W; simp [atomCountTheory]
  unit_eq := rfl
  plug_eq_wire := by intro _ W K; cases W; cases K; rfl
  plug_par_left := by
    intro _ _ W₁ W₂ K
    cases W₁; cases W₂; cases K
    simp [atomCountTheory, Nat.add_comm, Nat.add_left_comm]
  plug_wire_left := by
    intro _ _ _ W₁ W₂ K
    cases W₁; cases W₂; cases K
    simp [atomCountTheory, Nat.add_comm, Nat.add_left_comm]

/-- Interpret allowed atoms as zero and forbidden atoms as one. -/
def atomCount : ∀ {Δ : PortBoundary}, ToyAtom Δ → atomCountTheory.Obj Δ
  | _, .good _ => ⟨0⟩
  | _, .bad _ => ⟨1⟩

/-- The zero-count sub-theory of the counting semantics. -/
def zeroCountSubTheory : SubTheory atomCountTheory where
  mem n := n.count = 0
  mem_map _ h := h
  mem_par h₁ h₂ := by simp [h₁, h₂]
  mem_wire h₁ h₂ := by simp [h₁, h₂]

instance : zeroCountSubTheory.IsStructural where
  mem_unit := rfl
  mem_idWire _ := rfl

/-- Every atom accepted by `toyAllowed` has zero forbidden-atom count. -/
theorem atomCount_eq_zero_of_allowed {Δ : PortBoundary} (a : ToyAtom Δ)
    (ha : toyAllowed a) : zeroCountSubTheory.mem (atomCount a) := by
  cases a <;> simp_all [toyAllowed, atomCount, zeroCountSubTheory]

/-! ### A simulator that does not preserve allowedness -/

/-- A simulator that replaces every allowed context with a forbidden atom does
not preserve allowedness. -/
example :
    ¬(OpenSyntax.atomSubTheory ToyAtom toyAllowed).PreservesAllowedness
      (Δ := PortBoundary.empty)
      (fun _ => OpenSyntax.Expr.atom (ToyAtom.bad PortBoundary.empty)) := by
  intro h
  exact (show ¬(OpenSyntax.atomSubTheory ToyAtom toyAllowed).mem
      (OpenSyntax.Expr.atom (ToyAtom.bad PortBoundary.empty)) by
        intro hBad
        have hCount := OpenSyntax.mem_interpret_of_atoms ToyAtom toyAllowed
          zeroCountSubTheory atomCount atomCount_eq_zero_of_allowed hBad
        simp [zeroCountSubTheory, atomCount] at hCount)
    (h (OpenSyntax.Expr.atom (ToyAtom.good PortBoundary.empty))
      (OpenSyntax.atomSubTheory.mem_atom ToyAtom toyAllowed trivial))

end Atoms

end Interaction.Open.SubTheoryExamples
