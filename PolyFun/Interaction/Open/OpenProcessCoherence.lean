/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

-- import all: unfolds `IsSilentStep`, `OpenProcessActivationEquiv`, `IsSilentDecoration`,
--   `boundaryTrace`
import all PolyFun.Interaction.Open.OpenProcess
public import PolyFun.Interaction.Open.OpenProcessInterleave

/-!
# Coherence of interleaving up to activation equivalence

This module compares nestings of `OpenProcess.interleave` for arbitrary
activation-preserving context homs and silent scheduler nodes. The concrete
process model specializes these comparisons to its boundary maps and wiring
operations.

Activation equivalence erases packets and samplers, so these are structural
coherence facts. Sampler-aware strengthening lives separately. The silence
lemmas cover arbitrary routes; the coherence and congruence theorems concern
ordinary interleaving, where a step leaves the other component's state fixed.

## Main statements

* `Interaction.Open.OpenProcess.isSilentStep_interleaveRouted_left_iff`,
  `Interaction.Open.OpenProcess.isSilentStep_interleaveRouted_right_iff`: silence of a
  composite step is silence of the scheduled component's step, when the scheduler node is silent
  and the injection preserves activation.
* `Interaction.Open.interleave_assoc_activationEquiv`,
  `Interaction.Open.interleave_comm_activationEquiv`,
  `Interaction.Open.interleave_rehome_activationEquiv`,
  `Interaction.Open.interleave_unit_left_activationEquiv`,
  `Interaction.Open.interleave_unit_right_activationEquiv`: regrouping three components,
  swapping two, changing the homs and scheduler node of a fixed nesting, and absorbing a
  component with an inhabited state space all of whose steps are silent.
* `Interaction.Open.OpenProcess.interleave_congr_left`,
  `Interaction.Open.OpenProcess.interleave_congr_right`,
  `Interaction.Open.OpenProcess.mapHom_congr`: activation equivalence is a congruence for
  interleaving and re-decoration, which is what lets the shapes be chained through nested
  positions.
-/

public section

universe u v w w'

namespace Interaction
namespace Open

open Concurrent
open PFunctor.FreeM.Displayed (Decoration)

variable {m : Type w → Type w'} {Party : Type u}

/- Lean 4.33 compares assigned metavariable types at implicit transparency;
the proofs below rewrite through the interleaved dynamical model there.
`implicit_reducible` (unlike `reducible`) stays invisible to simp validation and
instance search. -/
attribute [local implicit_reducible] PFunctor.DynSystem.expose PFunctor.DynSystem.update
  PFunctor.DynSystem.mk' Concurrent.ProcessOver.interleave Concurrent.ProcessOver.interleaveRouted
  OpenProcess.mapHom OpenProcess.interleave OpenProcess.interleaveRouted

namespace OpenProcess

/-! ## Silence of a composite step -/

/-- A composite step scheduled to the left component is silent exactly when
the component's step is, provided the scheduler node is silent and the left
injection preserves activation. -/
theorem isSilentStep_interleaveRouted_left_iff {Δ₁ Δ₂ Δ : PortBoundary}
    (p₁ : OpenProcess.{u, v, w, w'} m Party Δ₁) (p₂ : OpenProcess.{u, v, w, w'} m Party Δ₂)
    {f₁ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₁)
      (OpenNodeContext.{u, w} Party Δ)}
    (f₂ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₂)
      (OpenNodeContext.{u, w} Party Δ))
    (hf₁ : OpenNodeContext.PreservesActivation f₁)
    {c : OpenNodeContext.{u, w} Party Δ (ULift.{w, 0} Bool)}
    (hc : c.boundary.isActivated = false) (σ : m (ULift.{w, 0} Bool))
    (r₁ : Route p₁ p₂.Proc) (r₂ : Route p₂ p₁.Proc)
    (s₁ : p₁.Proc) (s₂ : p₂.Proc) (tr : (p₁.step s₁).tree.Path) :
    IsSilentStep (p₁.interleaveRouted p₂ f₁ f₂ c σ r₁ r₂) (s₁, s₂) ⟨⟨true⟩, tr⟩ ↔
      IsSilentStep p₁ s₁ tr :=
  (and_iff_right hc).trans (isSilentDecoration_iff_map f₁ hf₁ _ tr)

/-- A composite step scheduled to the right component is silent exactly when
the component's step is. -/
theorem isSilentStep_interleaveRouted_right_iff {Δ₁ Δ₂ Δ : PortBoundary}
    (p₁ : OpenProcess.{u, v, w, w'} m Party Δ₁) (p₂ : OpenProcess.{u, v, w, w'} m Party Δ₂)
    (f₁ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₁)
      (OpenNodeContext.{u, w} Party Δ))
    {f₂ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₂)
      (OpenNodeContext.{u, w} Party Δ)}
    (hf₂ : OpenNodeContext.PreservesActivation f₂)
    {c : OpenNodeContext.{u, w} Party Δ (ULift.{w, 0} Bool)}
    (hc : c.boundary.isActivated = false) (σ : m (ULift.{w, 0} Bool))
    (r₁ : Route p₁ p₂.Proc) (r₂ : Route p₂ p₁.Proc)
    (s₁ : p₁.Proc) (s₂ : p₂.Proc) (tr : (p₂.step s₂).tree.Path) :
    IsSilentStep (p₁.interleaveRouted p₂ f₁ f₂ c σ r₁ r₂) (s₁, s₂) ⟨⟨false⟩, tr⟩ ↔
      IsSilentStep p₂ s₂ tr :=
  (and_iff_right hc).trans (isSilentDecoration_iff_map f₂ hf₂ _ tr)

/-- Silence of a left-scheduled step of a plain interleaving. -/
theorem isSilentStep_interleave_left_iff {Δ₁ Δ₂ Δ : PortBoundary}
    (p₁ : OpenProcess.{u, v, w, w'} m Party Δ₁) (p₂ : OpenProcess.{u, v, w, w'} m Party Δ₂)
    {f₁ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₁)
      (OpenNodeContext.{u, w} Party Δ)}
    (f₂ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₂)
      (OpenNodeContext.{u, w} Party Δ))
    (hf₁ : OpenNodeContext.PreservesActivation f₁)
    {c : OpenNodeContext.{u, w} Party Δ (ULift.{w, 0} Bool)}
    (hc : c.boundary.isActivated = false) (σ : m (ULift.{w, 0} Bool))
    (s₁ : p₁.Proc) (s₂ : p₂.Proc) (tr : (p₁.step s₁).tree.Path) :
    IsSilentStep (p₁.interleave p₂ f₁ f₂ c σ) (s₁, s₂) ⟨⟨true⟩, tr⟩ ↔
      IsSilentStep p₁ s₁ tr :=
  isSilentStep_interleaveRouted_left_iff p₁ p₂ f₂ hf₁ hc σ (fun _ _ s => s) (fun _ _ s => s)
    s₁ s₂ tr

/-- Silence of a right-scheduled step of a plain interleaving. -/
theorem isSilentStep_interleave_right_iff {Δ₁ Δ₂ Δ : PortBoundary}
    (p₁ : OpenProcess.{u, v, w, w'} m Party Δ₁) (p₂ : OpenProcess.{u, v, w, w'} m Party Δ₂)
    (f₁ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₁)
      (OpenNodeContext.{u, w} Party Δ))
    {f₂ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₂)
      (OpenNodeContext.{u, w} Party Δ)}
    (hf₂ : OpenNodeContext.PreservesActivation f₂)
    {c : OpenNodeContext.{u, w} Party Δ (ULift.{w, 0} Bool)}
    (hc : c.boundary.isActivated = false) (σ : m (ULift.{w, 0} Bool))
    (s₁ : p₁.Proc) (s₂ : p₂.Proc) (tr : (p₂.step s₂).tree.Path) :
    IsSilentStep (p₁.interleave p₂ f₁ f₂ c σ) (s₁, s₂) ⟨⟨false⟩, tr⟩ ↔
      IsSilentStep p₂ s₂ tr :=
  isSilentStep_interleaveRouted_right_iff p₁ p₂ f₁ hf₂ hc σ (fun _ _ s => s) (fun _ _ s => s)
    s₁ s₂ tr

end OpenProcess

/-! ## Branches of a composite step -/

namespace OpenProcess

variable {Δ₁ Δ₂ Δ Δ' : PortBoundary}
  (p₁ : OpenProcess.{u, v, w, w'} m Party Δ₁) (p₂ : OpenProcess.{u, v, w, w'} m Party Δ₂)
  (f₁ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₁)
    (OpenNodeContext.{u, w} Party Δ))
  (f₂ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₂)
    (OpenNodeContext.{u, w} Party Δ))
  (c : OpenNodeContext.{u, w} Party Δ (ULift.{w, 0} Bool)) (σ : m (ULift.{w, 0} Bool))
  (g : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ)
    (OpenNodeContext.{u, w} Party Δ'))
  (s₁ : p₁.Proc) (s₂ : p₂.Proc)

/-- A left-scheduled composite step is silent when the scheduler node is and
the re-decorated component step is. -/
theorem isSilentStep_interleave_left_iff_decoration (tr : (p₁.step s₁).tree.Path) :
    IsSilentStep (p₁.interleave p₂ f₁ f₂ c σ) (s₁, s₂) ⟨⟨true⟩, tr⟩ ↔
      c.boundary.isActivated = false ∧
        IsSilentDecoration (Decoration.map f₁ _ (p₁.step s₁).semantics) tr :=
  Iff.rfl

/-- A right-scheduled composite step is silent when the scheduler node is and
the re-decorated component step is. -/
theorem isSilentStep_interleave_right_iff_decoration (tr : (p₂.step s₂).tree.Path) :
    IsSilentStep (p₁.interleave p₂ f₁ f₂ c σ) (s₁, s₂) ⟨⟨false⟩, tr⟩ ↔
      c.boundary.isActivated = false ∧
        IsSilentDecoration (Decoration.map f₂ _ (p₂.step s₂).semantics) tr :=
  Iff.rfl

/-- Silence of the left branch of a re-decorated composite step. -/
theorem isSilentDecoration_map_interleave_left (tr : (p₁.step s₁).tree.Path) :
    IsSilentDecoration
        (Decoration.map g _ ((p₁.interleave p₂ f₁ f₂ c σ).step (s₁, s₂)).semantics)
        ⟨⟨true⟩, tr⟩ ↔
      (g _ c).boundary.isActivated = false ∧
        IsSilentDecoration (Decoration.map g _ (Decoration.map f₁ _ (p₁.step s₁).semantics)) tr :=
  Iff.rfl

/-- Silence of the right branch of a re-decorated composite step. -/
theorem isSilentDecoration_map_interleave_right (tr : (p₂.step s₂).tree.Path) :
    IsSilentDecoration
        (Decoration.map g _ ((p₁.interleave p₂ f₁ f₂ c σ).step (s₁, s₂)).semantics)
        ⟨⟨false⟩, tr⟩ ↔
      (g _ c).boundary.isActivated = false ∧
        IsSilentDecoration (Decoration.map g _ (Decoration.map f₂ _ (p₂.step s₂).semantics)) tr :=
  Iff.rfl

/-- The boundary trace of a left-scheduled composite step. -/
theorem boundaryTrace_interleave_left (tr : (p₁.step s₁).tree.Path) :
    OpenNodeContext.boundaryTrace _ ((p₁.interleave p₂ f₁ f₂ c σ).step (s₁, s₂)).semantics
        ⟨⟨true⟩, tr⟩ =
      c.boundary.emit ⟨true⟩ *
        OpenNodeContext.boundaryTrace _ (Decoration.map f₁ _ (p₁.step s₁).semantics) tr := by rfl

/-- The boundary trace of a right-scheduled composite step. -/
theorem boundaryTrace_interleave_right (tr : (p₂.step s₂).tree.Path) :
    OpenNodeContext.boundaryTrace _ ((p₁.interleave p₂ f₁ f₂ c σ).step (s₁, s₂)).semantics
        ⟨⟨false⟩, tr⟩ =
      c.boundary.emit ⟨false⟩ *
        OpenNodeContext.boundaryTrace _ (Decoration.map f₂ _ (p₂.step s₂).semantics) tr := by rfl

/-- The boundary trace of the left branch of a re-decorated composite step. -/
theorem boundaryTrace_map_interleave_left (tr : (p₁.step s₁).tree.Path) :
    OpenNodeContext.boundaryTrace _
        (Decoration.map g _ ((p₁.interleave p₂ f₁ f₂ c σ).step (s₁, s₂)).semantics)
        ⟨⟨true⟩, tr⟩ =
      (g _ c).boundary.emit ⟨true⟩ *
        OpenNodeContext.boundaryTrace _
          (Decoration.map g _ (Decoration.map f₁ _ (p₁.step s₁).semantics)) tr := by rfl

/-- The boundary trace of the right branch of a re-decorated composite step. -/
theorem boundaryTrace_map_interleave_right (tr : (p₂.step s₂).tree.Path) :
    OpenNodeContext.boundaryTrace _
        (Decoration.map g _ ((p₁.interleave p₂ f₁ f₂ c σ).step (s₁, s₂)).semantics)
        ⟨⟨false⟩, tr⟩ =
      (g _ c).boundary.emit ⟨false⟩ *
        OpenNodeContext.boundaryTrace _
          (Decoration.map g _ (Decoration.map f₂ _ (p₂.step s₂).semantics)) tr := by rfl

end OpenProcess

/-! ## The three coherence shapes -/

section Shapes

variable {Δ₁ Δ₂ Δ₃ Δ₁₂ Δ₂₃ Δ : PortBoundary}
  (p₁ : OpenProcess.{u, v, w, w'} m Party Δ₁)
  (p₂ : OpenProcess.{u, v, w, w'} m Party Δ₂)
  (p₃ : OpenProcess.{u, v, w, w'} m Party Δ₃)

open OpenProcess

/-- **Reassociation.** A left-nested interleaving of three processes is
activation equivalent to a right-nested one with arbitrary
activation-preserving injections and silent scheduler nodes on each side. -/
theorem interleave_assoc_activationEquiv
    {f₁ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₁)
      (OpenNodeContext.{u, w} Party Δ₁₂)}
    {f₂ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₂)
      (OpenNodeContext.{u, w} Party Δ₁₂)}
    {g₁ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₁₂)
      (OpenNodeContext.{u, w} Party Δ)}
    {g₂ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₃)
      (OpenNodeContext.{u, w} Party Δ)}
    {cIn : OpenNodeContext.{u, w} Party Δ₁₂ (ULift.{w, 0} Bool)}
    {cOut : OpenNodeContext.{u, w} Party Δ (ULift.{w, 0} Bool)}
    (σIn σOut : m (ULift.{w, 0} Bool))
    {f₁' : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₂)
      (OpenNodeContext.{u, w} Party Δ₂₃)}
    {f₂' : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₃)
      (OpenNodeContext.{u, w} Party Δ₂₃)}
    {g₁' : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₁)
      (OpenNodeContext.{u, w} Party Δ)}
    {g₂' : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₂₃)
      (OpenNodeContext.{u, w} Party Δ)}
    {dIn : OpenNodeContext.{u, w} Party Δ₂₃ (ULift.{w, 0} Bool)}
    {dOut : OpenNodeContext.{u, w} Party Δ (ULift.{w, 0} Bool)}
    (τIn τOut : m (ULift.{w, 0} Bool))
    (hf₁ : OpenNodeContext.PreservesActivation f₁) (hf₂ : OpenNodeContext.PreservesActivation f₂)
    (hg₁ : OpenNodeContext.PreservesActivation g₁) (hg₂ : OpenNodeContext.PreservesActivation g₂)
    (hf₁' : OpenNodeContext.PreservesActivation f₁')
    (hf₂' : OpenNodeContext.PreservesActivation f₂')
    (hg₁' : OpenNodeContext.PreservesActivation g₁')
    (hg₂' : OpenNodeContext.PreservesActivation g₂')
    (hcIn : cIn.boundary.isActivated = false) (hcOut : cOut.boundary.isActivated = false)
    (hdIn : dIn.boundary.isActivated = false) (hdOut : dOut.boundary.isActivated = false) :
    OpenProcessActivationEquiv
      ((p₁.interleave p₂ f₁ f₂ cIn σIn).interleave p₃ g₁ g₂ cOut σOut)
      (p₁.interleave (p₂.interleave p₃ f₁' f₂' dIn τIn) g₁' g₂' dOut τOut) := by
  -- silence of each leaf agrees between the two nestings
  have first : ∀ s₁ s₂ s₃ (tr : (p₁.step s₁).tree.Path),
      IsSilentStep ((p₁.interleave p₂ f₁ f₂ cIn σIn).interleave p₃ g₁ g₂ cOut σOut)
          ((s₁, s₂), s₃) ⟨⟨true⟩, ⟨⟨true⟩, tr⟩⟩ ↔
        IsSilentStep (p₁.interleave (p₂.interleave p₃ f₁' f₂' dIn τIn) g₁' g₂' dOut τOut)
          (s₁, (s₂, s₃)) ⟨⟨true⟩, tr⟩ := fun s₁ s₂ s₃ tr => by
    rw [isSilentStep_interleave_left_iff _ _ _ hg₁ hcOut,
      isSilentStep_interleave_left_iff _ _ _ hf₁ hcIn,
      isSilentStep_interleave_left_iff _ _ _ hg₁' hdOut]
  have second : ∀ s₁ s₂ s₃ (tr : (p₂.step s₂).tree.Path),
      IsSilentStep ((p₁.interleave p₂ f₁ f₂ cIn σIn).interleave p₃ g₁ g₂ cOut σOut)
          ((s₁, s₂), s₃) ⟨⟨true⟩, ⟨⟨false⟩, tr⟩⟩ ↔
        IsSilentStep (p₁.interleave (p₂.interleave p₃ f₁' f₂' dIn τIn) g₁' g₂' dOut τOut)
          (s₁, (s₂, s₃)) ⟨⟨false⟩, ⟨⟨true⟩, tr⟩⟩ := fun s₁ s₂ s₃ tr => by
    rw [isSilentStep_interleave_left_iff _ _ _ hg₁ hcOut,
      isSilentStep_interleave_right_iff _ _ _ hf₂ hcIn,
      isSilentStep_interleave_right_iff _ _ _ hg₂' hdOut,
      isSilentStep_interleave_left_iff _ _ _ hf₁' hdIn]
  have third : ∀ s₁ s₂ s₃ (tr : (p₃.step s₃).tree.Path),
      IsSilentStep ((p₁.interleave p₂ f₁ f₂ cIn σIn).interleave p₃ g₁ g₂ cOut σOut)
          ((s₁, s₂), s₃) ⟨⟨false⟩, tr⟩ ↔
        IsSilentStep (p₁.interleave (p₂.interleave p₃ f₁' f₂' dIn τIn) g₁' g₂' dOut τOut)
          (s₁, (s₂, s₃)) ⟨⟨false⟩, ⟨⟨false⟩, tr⟩⟩ := fun s₁ s₂ s₃ tr => by
    rw [isSilentStep_interleave_right_iff _ _ _ hg₂ hcOut,
      isSilentStep_interleave_right_iff _ _ _ hg₂' hdOut,
      isSilentStep_interleave_right_iff _ _ _ hf₂' hdIn]
  refine OpenProcessActivationEquiv.of_step_match (fun s t => (s.1.1, (s.1.2, s.2)) = t)
    (fun ⟨⟨s₁, s₂⟩, s₃⟩ => ⟨(s₁, (s₂, s₃)), rfl⟩) (fun ⟨s₁, ⟨s₂, s₃⟩⟩ => ⟨((s₁, s₂), s₃), rfl⟩)
    ?_ ?_ ?_ ?_
  all_goals rintro ⟨⟨s₁, s₂⟩, s₃⟩ _ rfl ⟨⟨_ | _⟩, tr⟩ h
  · exact .inl ⟨⟨⟨false⟩, ⟨⟨false⟩, tr⟩⟩, (third s₁ s₂ s₃ tr).mp h, rfl⟩
  · obtain ⟨⟨_ | _⟩, tr⟩ := tr
    · exact .inl ⟨⟨⟨false⟩, ⟨⟨true⟩, tr⟩⟩, (second s₁ s₂ s₃ tr).mp h, rfl⟩
    · exact .inl ⟨⟨⟨true⟩, tr⟩, (first s₁ s₂ s₃ tr).mp h, rfl⟩
  · exact ⟨⟨⟨false⟩, ⟨⟨false⟩, tr⟩⟩, (third s₁ s₂ s₃ tr).not.mp h, rfl⟩
  · obtain ⟨⟨_ | _⟩, tr⟩ := tr
    · exact ⟨⟨⟨false⟩, ⟨⟨true⟩, tr⟩⟩, (second s₁ s₂ s₃ tr).not.mp h, rfl⟩
    · exact ⟨⟨⟨true⟩, tr⟩, (first s₁ s₂ s₃ tr).not.mp h, rfl⟩
  · obtain ⟨⟨_ | _⟩, tr⟩ := tr
    · exact .inl ⟨⟨⟨false⟩, tr⟩, (third s₁ s₂ s₃ tr).mpr h, rfl⟩
    · exact .inl ⟨⟨⟨true⟩, ⟨⟨false⟩, tr⟩⟩, (second s₁ s₂ s₃ tr).mpr h, rfl⟩
  · exact .inl ⟨⟨⟨true⟩, ⟨⟨true⟩, tr⟩⟩, (first s₁ s₂ s₃ tr).mpr h, rfl⟩
  · obtain ⟨⟨_ | _⟩, tr⟩ := tr
    · exact ⟨⟨⟨false⟩, tr⟩, (third s₁ s₂ s₃ tr).not.mpr h, rfl⟩
    · exact ⟨⟨⟨true⟩, ⟨⟨false⟩, tr⟩⟩, (second s₁ s₂ s₃ tr).not.mpr h, rfl⟩
  · exact ⟨⟨⟨true⟩, ⟨⟨true⟩, tr⟩⟩, (first s₁ s₂ s₃ tr).not.mpr h, rfl⟩

/-- **Commutation.** Interleaving two processes in either order gives
activation-equivalent composites, for any activation-preserving injections
and silent scheduler nodes. -/
theorem interleave_comm_activationEquiv
    {f₁ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₁)
      (OpenNodeContext.{u, w} Party Δ)}
    {f₂ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₂)
      (OpenNodeContext.{u, w} Party Δ)}
    {c : OpenNodeContext.{u, w} Party Δ (ULift.{w, 0} Bool)} (σ : m (ULift.{w, 0} Bool))
    {g₁ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₂)
      (OpenNodeContext.{u, w} Party Δ)}
    {g₂ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₁)
      (OpenNodeContext.{u, w} Party Δ)}
    {d : OpenNodeContext.{u, w} Party Δ (ULift.{w, 0} Bool)} (τ : m (ULift.{w, 0} Bool))
    (hf₁ : OpenNodeContext.PreservesActivation f₁) (hf₂ : OpenNodeContext.PreservesActivation f₂)
    (hg₁ : OpenNodeContext.PreservesActivation g₁) (hg₂ : OpenNodeContext.PreservesActivation g₂)
    (hc : c.boundary.isActivated = false) (hd : d.boundary.isActivated = false) :
    OpenProcessActivationEquiv (p₁.interleave p₂ f₁ f₂ c σ) (p₂.interleave p₁ g₁ g₂ d τ) := by
  -- silence of each component's step agrees between the two orders
  have first : ∀ s₁ s₂ (tr : (p₁.step s₁).tree.Path),
      IsSilentStep (p₁.interleave p₂ f₁ f₂ c σ) (s₁, s₂) ⟨⟨true⟩, tr⟩ ↔
        IsSilentStep (p₂.interleave p₁ g₁ g₂ d τ) (s₂, s₁) ⟨⟨false⟩, tr⟩ := fun s₁ s₂ tr => by
    rw [isSilentStep_interleave_left_iff _ _ _ hf₁ hc,
      isSilentStep_interleave_right_iff _ _ _ hg₂ hd]
  have second : ∀ s₁ s₂ (tr : (p₂.step s₂).tree.Path),
      IsSilentStep (p₁.interleave p₂ f₁ f₂ c σ) (s₁, s₂) ⟨⟨false⟩, tr⟩ ↔
        IsSilentStep (p₂.interleave p₁ g₁ g₂ d τ) (s₂, s₁) ⟨⟨true⟩, tr⟩ := fun s₁ s₂ tr => by
    rw [isSilentStep_interleave_right_iff _ _ _ hf₂ hc,
      isSilentStep_interleave_left_iff _ _ _ hg₁ hd]
  refine OpenProcessActivationEquiv.of_step_match (fun s t => (s.2, s.1) = t)
    (fun ⟨s₁, s₂⟩ => ⟨(s₂, s₁), rfl⟩) (fun ⟨s₂, s₁⟩ => ⟨(s₁, s₂), rfl⟩) ?_ ?_ ?_ ?_
  all_goals rintro ⟨s₁, s₂⟩ _ rfl ⟨⟨_ | _⟩, tr⟩ h
  · exact .inl ⟨⟨⟨true⟩, tr⟩, (second s₁ s₂ tr).mp h, rfl⟩
  · exact .inl ⟨⟨⟨false⟩, tr⟩, (first s₁ s₂ tr).mp h, rfl⟩
  · exact ⟨⟨⟨true⟩, tr⟩, (second s₁ s₂ tr).not.mp h, rfl⟩
  · exact ⟨⟨⟨false⟩, tr⟩, (first s₁ s₂ tr).not.mp h, rfl⟩
  · exact .inl ⟨⟨⟨true⟩, tr⟩, (first s₁ s₂ tr).mpr h, rfl⟩
  · exact .inl ⟨⟨⟨false⟩, tr⟩, (second s₁ s₂ tr).mpr h, rfl⟩
  · exact ⟨⟨⟨true⟩, tr⟩, (first s₁ s₂ tr).not.mpr h, rfl⟩
  · exact ⟨⟨⟨false⟩, tr⟩, (second s₁ s₂ tr).not.mpr h, rfl⟩

/-- **Re-homing.** Changing the injections, scheduler node, and scheduler
sampler of an interleaving preserves activation equivalence. -/
theorem interleave_rehome_activationEquiv
    {f₁ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₁)
      (OpenNodeContext.{u, w} Party Δ)}
    {f₂ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₂)
      (OpenNodeContext.{u, w} Party Δ)}
    {c : OpenNodeContext.{u, w} Party Δ (ULift.{w, 0} Bool)} (σ : m (ULift.{w, 0} Bool))
    {g₁ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₁)
      (OpenNodeContext.{u, w} Party Δ)}
    {g₂ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₂)
      (OpenNodeContext.{u, w} Party Δ)}
    {d : OpenNodeContext.{u, w} Party Δ (ULift.{w, 0} Bool)} (τ : m (ULift.{w, 0} Bool))
    (hf₁ : OpenNodeContext.PreservesActivation f₁) (hf₂ : OpenNodeContext.PreservesActivation f₂)
    (hg₁ : OpenNodeContext.PreservesActivation g₁) (hg₂ : OpenNodeContext.PreservesActivation g₂)
    (hc : c.boundary.isActivated = false) (hd : d.boundary.isActivated = false) :
    OpenProcessActivationEquiv (p₁.interleave p₂ f₁ f₂ c σ) (p₁.interleave p₂ g₁ g₂ d τ) :=
  (interleave_comm_activationEquiv p₁ p₂ σ τ hf₁ hf₂ hg₂ hg₁ hc hd).trans
    (interleave_comm_activationEquiv p₂ p₁ τ τ hg₂ hg₁ hg₁ hg₂ hd hd)

end Shapes

section Units

variable {Δ₀ Δ : PortBoundary}

open OpenProcess

/-- **Left absorption.** Interleaving a process all of whose steps are silent
on the left is invisible to activation equivalence. -/
theorem interleave_unit_left_activationEquiv
    (u : OpenProcess.{u, v, w, w'} m Party Δ₀) [Inhabited u.Proc]
    (p : OpenProcess.{u, v, w, w'} m Party Δ)
    (hu : ∀ (s : u.Proc) (tr : (u.step s).tree.Path), IsSilentStep u s tr)
    {f₁ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₀)
      (OpenNodeContext.{u, w} Party Δ)}
    {f₂ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ)
      (OpenNodeContext.{u, w} Party Δ)}
    (hf₁ : OpenNodeContext.PreservesActivation f₁) (hf₂ : OpenNodeContext.PreservesActivation f₂)
    {c : OpenNodeContext.{u, w} Party Δ (ULift.{w, 0} Bool)}
    (hc : c.boundary.isActivated = false) (σ : m (ULift.{w, 0} Bool)) :
    OpenProcessActivationEquiv (u.interleave p f₁ f₂ c σ) p := by
  have right_iff := isSilentStep_interleave_right_iff u p f₁ hf₂ hc σ
  refine OpenProcessActivationEquiv.of_step_match (fun s₁ s₂ => s₁.2 = s₂)
    (fun ⟨_, s⟩ => ⟨s, rfl⟩) (fun s => ⟨⟨default, s⟩, rfl⟩) ?_ ?_ ?_ ?_
  all_goals rintro ⟨t, s⟩ _ rfl
  · rintro ⟨⟨_ | _⟩, tr⟩ hsilent
    · exact .inl ⟨tr, (right_iff t s tr).mp hsilent, rfl⟩
    · exact .inr rfl
  · rintro ⟨⟨_ | _⟩, tr⟩ hvisible
    · exact ⟨tr, (right_iff t s tr).not.mp hvisible, rfl⟩
    · exact absurd ((isSilentStep_interleave_left_iff u p f₂ hf₁ hc σ t s tr).mpr (hu t tr))
        hvisible
  · exact fun tr hsilent => .inl ⟨⟨⟨false⟩, tr⟩, (right_iff t s tr).mpr hsilent, rfl⟩
  · exact fun tr hvisible => ⟨⟨⟨false⟩, tr⟩, (right_iff t s tr).not.mpr hvisible, rfl⟩

/-- **Right absorption.** Interleaving a process all of whose steps are silent
on the right is invisible to activation equivalence. -/
theorem interleave_unit_right_activationEquiv
    (p : OpenProcess.{u, v, w, w'} m Party Δ) (u : OpenProcess.{u, v, w, w'} m Party Δ₀)
    [Inhabited u.Proc]
    (hu : ∀ (s : u.Proc) (tr : (u.step s).tree.Path), IsSilentStep u s tr)
    {f₁ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ)
      (OpenNodeContext.{u, w} Party Δ)}
    {f₂ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₀)
      (OpenNodeContext.{u, w} Party Δ)}
    (hf₁ : OpenNodeContext.PreservesActivation f₁) (hf₂ : OpenNodeContext.PreservesActivation f₂)
    {c : OpenNodeContext.{u, w} Party Δ (ULift.{w, 0} Bool)}
    (hc : c.boundary.isActivated = false) (σ : m (ULift.{w, 0} Bool)) :
    OpenProcessActivationEquiv (p.interleave u f₁ f₂ c σ) p :=
  (interleave_comm_activationEquiv p u σ σ hf₁ hf₂ hf₂ hf₁ hc hc).trans
    (interleave_unit_left_activationEquiv u p hu hf₂ hf₁ hc σ)

end Units

/-! ## Congruence -/

section Congruence

open OpenProcess Control

variable {Δ₁ Δ₂ Δ : PortBoundary}

/-- The activation label of a left-scheduled composite step is the component's label. -/
theorem OpenProcess.activationLTS_label_interleave_left
    (p₁ : OpenProcess.{u, v, w, w'} m Party Δ₁) (p₂ : OpenProcess.{u, v, w, w'} m Party Δ₂)
    {f₁ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₁)
      (OpenNodeContext.{u, w} Party Δ)}
    (f₂ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₂)
      (OpenNodeContext.{u, w} Party Δ))
    (hf₁ : OpenNodeContext.PreservesActivation f₁)
    {c : OpenNodeContext.{u, w} Party Δ (ULift.{w, 0} Bool)}
    (hc : c.boundary.isActivated = false) (σ : m (ULift.{w, 0} Bool))
    (s₁ : p₁.Proc) (s₂ : p₂.Proc) (tr : (p₁.step s₁).tree.Path) :
    (p₁.interleave p₂ f₁ f₂ c σ).activationLTS.label (s₁, s₂) ⟨⟨true⟩, tr⟩ =
      p₁.activationLTS.label s₁ tr := by
  classical exact if_congr (isSilentStep_interleave_left_iff p₁ p₂ f₂ hf₁ hc σ s₁ s₂ tr) rfl rfl

/-- The activation label of a right-scheduled composite step is the component's label. -/
theorem OpenProcess.activationLTS_label_interleave_right
    (p₁ : OpenProcess.{u, v, w, w'} m Party Δ₁) (p₂ : OpenProcess.{u, v, w, w'} m Party Δ₂)
    (f₁ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₁)
      (OpenNodeContext.{u, w} Party Δ))
    {f₂ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₂)
      (OpenNodeContext.{u, w} Party Δ)}
    (hf₂ : OpenNodeContext.PreservesActivation f₂)
    {c : OpenNodeContext.{u, w} Party Δ (ULift.{w, 0} Bool)}
    (hc : c.boundary.isActivated = false) (σ : m (ULift.{w, 0} Bool))
    (s₁ : p₁.Proc) (s₂ : p₂.Proc) (tr : (p₂.step s₂).tree.Path) :
    (p₁.interleave p₂ f₁ f₂ c σ).activationLTS.label (s₁, s₂) ⟨⟨false⟩, tr⟩ =
      p₂.activationLTS.label s₂ tr := by
  classical exact if_congr (isSilentStep_interleave_right_iff p₁ p₂ f₁ hf₂ hc σ s₁ s₂ tr) rfl rfl


/-! ### Lifting component steps to the composite -/

variable (p₁ : OpenProcess.{u, v, w, w'} m Party Δ₁) (p₂ : OpenProcess.{u, v, w, w'} m Party Δ₂)
  {f₁ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₁) (OpenNodeContext.{u, w} Party Δ)}
  {f₂ : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ₂) (OpenNodeContext.{u, w} Party Δ)}
  {c : OpenNodeContext.{u, w} Party Δ (ULift.{w, 0} Bool)}

/-- A step of the left component is a step of the composite. -/
theorem OpenProcess.activationLTS_step_interleave_left
    (hf₁ : OpenNodeContext.PreservesActivation f₁) (hc : c.boundary.isActivated = false)
    (σ : m (ULift.{w, 0} Bool)) {s₁ s₁' : p₁.Proc} (s₂ : p₂.Proc)
    {lab : Option Unit} (h : p₁.activationLTS.Step s₁ lab s₁') :
    (p₁.interleave p₂ f₁ f₂ c σ).activationLTS.Step (s₁, s₂) lab (s₁', s₂) := by
  obtain ⟨tr, hlab, hnext⟩ := h
  exact ⟨⟨⟨true⟩, tr⟩, (activationLTS_label_interleave_left p₁ p₂ f₂ hf₁ hc σ s₁ s₂ tr).trans hlab,
    Prod.ext hnext rfl⟩

/-- A step of the right component is a step of the composite. -/
theorem OpenProcess.activationLTS_step_interleave_right
    (hf₂ : OpenNodeContext.PreservesActivation f₂) (hc : c.boundary.isActivated = false)
    (σ : m (ULift.{w, 0} Bool)) (s₁ : p₁.Proc) {s₂ s₂' : p₂.Proc}
    {lab : Option Unit} (h : p₂.activationLTS.Step s₂ lab s₂') :
    (p₁.interleave p₂ f₁ f₂ c σ).activationLTS.Step (s₁, s₂) lab (s₁, s₂') := by
  obtain ⟨tr, hlab, hnext⟩ := h
  exact ⟨⟨⟨false⟩, tr⟩,
    (activationLTS_label_interleave_right p₁ p₂ f₁ hf₂ hc σ s₁ s₂ tr).trans hlab,
    Prod.ext rfl hnext⟩

/-- Silent runs of the left component lift to the composite. -/
theorem OpenProcess.activationLTS_silentSteps_interleave_left
    (hf₁ : OpenNodeContext.PreservesActivation f₁) (hc : c.boundary.isActivated = false)
    (σ : m (ULift.{w, 0} Bool)) {s₁ s₁' : p₁.Proc} (s₂ : p₂.Proc)
    (h : p₁.activationLTS.SilentSteps s₁ s₁') :
    (p₁.interleave p₂ f₁ f₂ c σ).activationLTS.SilentSteps (s₁, s₂) (s₁', s₂) :=
  Relation.ReflTransGen.lift (·, s₂)
    (fun _ _ hstep => activationLTS_step_interleave_left p₁ p₂ hf₁ hc σ s₂ hstep) _ _ h

/-- Silent runs of the right component lift to the composite. -/
theorem OpenProcess.activationLTS_silentSteps_interleave_right
    (hf₂ : OpenNodeContext.PreservesActivation f₂) (hc : c.boundary.isActivated = false)
    (σ : m (ULift.{w, 0} Bool)) (s₁ : p₁.Proc) {s₂ s₂' : p₂.Proc}
    (h : p₂.activationLTS.SilentSteps s₂ s₂') :
    (p₁.interleave p₂ f₁ f₂ c σ).activationLTS.SilentSteps (s₁, s₂) (s₁, s₂') :=
  Relation.ReflTransGen.lift (s₁, ·)
    (fun _ _ hstep => activationLTS_step_interleave_right p₁ p₂ hf₂ hc σ s₁ hstep) _ _ h

/-- Delay steps of the left component lift to the composite. -/
theorem OpenProcess.activationLTS_delayStep_interleave_left
    (hf₁ : OpenNodeContext.PreservesActivation f₁) (hc : c.boundary.isActivated = false)
    (σ : m (ULift.{w, 0} Bool)) {s₁ s₁' : p₁.Proc} (s₂ : p₂.Proc)
    {lab : Option Unit} (h : p₁.activationLTS.DelayStep s₁ lab s₁') :
    (p₁.interleave p₂ f₁ f₂ c σ).activationLTS.DelayStep (s₁, s₂) lab (s₁', s₂) := by
  cases lab with
  | none => exact activationLTS_silentSteps_interleave_left p₁ p₂ hf₁ hc σ s₂ h
  | some o =>
    obtain ⟨mid, hs, hv⟩ := h
    exact ⟨(mid, s₂), activationLTS_silentSteps_interleave_left p₁ p₂ hf₁ hc σ s₂ hs,
      activationLTS_step_interleave_left p₁ p₂ hf₁ hc σ s₂ hv⟩

/-- Delay steps of the right component lift to the composite. -/
theorem OpenProcess.activationLTS_delayStep_interleave_right
    (hf₂ : OpenNodeContext.PreservesActivation f₂) (hc : c.boundary.isActivated = false)
    (σ : m (ULift.{w, 0} Bool)) (s₁ : p₁.Proc) {s₂ s₂' : p₂.Proc}
    {lab : Option Unit} (h : p₂.activationLTS.DelayStep s₂ lab s₂') :
    (p₁.interleave p₂ f₁ f₂ c σ).activationLTS.DelayStep (s₁, s₂) lab (s₁, s₂') := by
  cases lab with
  | none => exact activationLTS_silentSteps_interleave_right p₁ p₂ hf₂ hc σ s₁ h
  | some o =>
    obtain ⟨mid, hs, hv⟩ := h
    exact ⟨(s₁, mid), activationLTS_silentSteps_interleave_right p₁ p₂ hf₂ hc σ s₁ hs,
      activationLTS_step_interleave_right p₁ p₂ hf₂ hc σ s₁ hv⟩

/-- Every composite step comes from a component step with the other state fixed. -/
theorem OpenProcess.activationLTS_step_interleave_cases
    (hf₁ : OpenNodeContext.PreservesActivation f₁)
    (hf₂ : OpenNodeContext.PreservesActivation f₂)
    (hc : c.boundary.isActivated = false) (σ : m (ULift.{w, 0} Bool)) {s₁ : p₁.Proc} {s₂ : p₂.Proc}
    {lab : Option Unit} {u : p₁.Proc × p₂.Proc}
    (h : (p₁.interleave p₂ f₁ f₂ c σ).activationLTS.Step (s₁, s₂) lab u) :
    (∃ s₁', p₁.activationLTS.Step s₁ lab s₁' ∧ u = (s₁', s₂)) ∨
      (∃ s₂', p₂.activationLTS.Step s₂ lab s₂' ∧ u = (s₁, s₂')) := by
  obtain ⟨⟨⟨b⟩, tr⟩, hlab, hnext⟩ := h
  cases b
  · right
    exact ⟨(p₂.step s₂).next tr,
      ⟨tr, (activationLTS_label_interleave_right p₁ p₂ f₁ hf₂ hc σ s₁ s₂ tr).symm.trans hlab, rfl⟩,
      hnext.symm⟩
  · left
    exact ⟨(p₁.step s₁).next tr,
      ⟨tr, (activationLTS_label_interleave_left p₁ p₂ f₂ hf₁ hc σ s₁ s₂ tr).symm.trans hlab, rfl⟩,
      hnext.symm⟩

/-! ### Interleaving is a congruence -/

/-- Activation equivalence is preserved by interleaving on the left, for any
scheduler samplers. -/
theorem OpenProcess.interleave_congr_left
    (hf₁ : OpenNodeContext.PreservesActivation f₁)
    (hf₂ : OpenNodeContext.PreservesActivation f₂)
    (hc : c.boundary.isActivated = false) (σ : m (ULift.{w, 0} Bool))
    {q₁ : OpenProcess.{u, v, w, w'} m Party Δ₁}
    (h : OpenProcessActivationEquiv p₁ q₁) (τ : m (ULift.{w, 0} Bool)) :
    OpenProcessActivationEquiv (p₁.interleave p₂ f₁ f₂ c σ) (q₁.interleave p₂ f₁ f₂ c τ) := by
  obtain ⟨rel, ⟨hfwd, hbwd⟩, htot₁, htot₂⟩ := h
  refine ⟨fun a b => rel a.1 b.1 ∧ a.2 = b.2, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨s₁, s₂⟩ ⟨t₁, _⟩ ⟨hrel, rfl⟩ lab u hstep
    rcases activationLTS_step_interleave_cases p₁ p₂ hf₁ hf₂ hc σ hstep with
      ⟨s₁', hs, rfl⟩ | ⟨s₂', hs, rfl⟩
    · obtain ⟨t₁', hd, hrel'⟩ := hfwd hrel hs
      exact ⟨(t₁', s₂), activationLTS_delayStep_interleave_left q₁ p₂ hf₁ hc τ s₂ hd, hrel', rfl⟩
    · exact ⟨(t₁, s₂'), (activationLTS_step_interleave_right q₁ p₂ hf₂ hc τ t₁ hs).delay, hrel,
        rfl⟩
  · rintro ⟨t₁, _⟩ ⟨s₁, s₂⟩ ⟨hrel, rfl⟩ lab u hstep
    rcases activationLTS_step_interleave_cases q₁ p₂ hf₁ hf₂ hc τ hstep with
      ⟨t₁', hs, rfl⟩ | ⟨t₂', hs, rfl⟩
    · obtain ⟨s₁', hd, hrel'⟩ := hbwd hrel hs
      exact ⟨(s₁', s₂), activationLTS_delayStep_interleave_left p₁ p₂ hf₁ hc σ s₂ hd, hrel', rfl⟩
    · exact ⟨(s₁, t₂'), (activationLTS_step_interleave_right p₁ p₂ hf₂ hc σ s₁ hs).delay, hrel,
        rfl⟩
  · rintro ⟨s₁, s₂⟩
    obtain ⟨t₁, ht⟩ := htot₁ s₁
    exact ⟨(t₁, s₂), ht, rfl⟩
  · rintro ⟨t₁, t₂⟩
    obtain ⟨s₁, hs⟩ := htot₂ t₁
    exact ⟨(s₁, t₂), hs, rfl⟩

/-- Activation equivalence is preserved by interleaving on the right, for any
scheduler samplers. -/
theorem OpenProcess.interleave_congr_right
    (hf₁ : OpenNodeContext.PreservesActivation f₁)
    (hf₂ : OpenNodeContext.PreservesActivation f₂)
    (hc : c.boundary.isActivated = false) (σ : m (ULift.{w, 0} Bool))
    {q₂ : OpenProcess.{u, v, w, w'} m Party Δ₂}
    (h : OpenProcessActivationEquiv p₂ q₂) (τ : m (ULift.{w, 0} Bool)) :
    OpenProcessActivationEquiv (p₁.interleave p₂ f₁ f₂ c σ) (p₁.interleave q₂ f₁ f₂ c τ) :=
  ((interleave_comm_activationEquiv p₁ p₂ σ σ hf₁ hf₂ hf₂ hf₁ hc hc).trans
    (interleave_congr_left p₂ p₁ hf₂ hf₁ hc σ h τ)).trans
    (interleave_comm_activationEquiv q₂ p₁ τ τ hf₂ hf₁ hf₁ hf₂ hc hc)

/-! ### Re-decoration is a congruence -/

/-- Re-decoration along an activation-preserving hom does not change activation labels. -/
theorem OpenProcess.activationLTS_label_mapHom {Δ' : PortBoundary}
    {h : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ)
      (OpenNodeContext.{u, w} Party Δ')}
    (hh : OpenNodeContext.PreservesActivation h) (op : OpenProcess.{u, v, w, w'} m Party Δ)
    (s : op.Proc) (tr : (op.step s).tree.Path) :
    (op.mapHom h).activationLTS.label s tr = op.activationLTS.label s tr := by
  classical exact if_congr (isSilentStep_mapHom_iff hh op s tr) rfl rfl

/-- Re-decoration along an activation-preserving hom has the same activation steps. -/
theorem OpenProcess.activationLTS_step_mapHom_iff {Δ' : PortBoundary}
    {h : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ)
      (OpenNodeContext.{u, w} Party Δ')}
    (hh : OpenNodeContext.PreservesActivation h) (op : OpenProcess.{u, v, w, w'} m Party Δ)
    {s t : op.Proc} {lab : Option Unit} :
    (op.mapHom h).activationLTS.Step s lab t ↔ op.activationLTS.Step s lab t :=
  exists_congr fun tr => and_congr_left' (by rw [activationLTS_label_mapHom hh op s tr])

/-- Re-decoration along an activation-preserving hom has the same silent runs. -/
theorem OpenProcess.activationLTS_silentSteps_mapHom_iff {Δ' : PortBoundary}
    {h : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ)
      (OpenNodeContext.{u, w} Party Δ')}
    (hh : OpenNodeContext.PreservesActivation h) (op : OpenProcess.{u, v, w, w'} m Party Δ)
    {s t : op.Proc} :
    (op.mapHom h).activationLTS.SilentSteps s t ↔ op.activationLTS.SilentSteps s t :=
  ⟨Relation.ReflTransGen.mono (fun _ _ => (activationLTS_step_mapHom_iff hh op).mp) s t,
    Relation.ReflTransGen.mono (fun _ _ => (activationLTS_step_mapHom_iff hh op).mpr) s t⟩

/-- Re-decoration along an activation-preserving hom has the same delay steps. -/
theorem OpenProcess.activationLTS_delayStep_mapHom_iff {Δ' : PortBoundary}
    {h : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ)
      (OpenNodeContext.{u, w} Party Δ')}
    (hh : OpenNodeContext.PreservesActivation h) (op : OpenProcess.{u, v, w, w'} m Party Δ)
    {s t : op.Proc} {lab : Option Unit} :
    (op.mapHom h).activationLTS.DelayStep s lab t ↔ op.activationLTS.DelayStep s lab t := by
  cases lab with
  | none => exact activationLTS_silentSteps_mapHom_iff hh op
  | some o =>
    exact exists_congr fun mid => and_congr (activationLTS_silentSteps_mapHom_iff hh op)
      (activationLTS_step_mapHom_iff hh op)

/-- Activation equivalence is preserved by re-decoration along an
activation-preserving hom. -/
theorem OpenProcess.mapHom_congr {Δ' : PortBoundary}
    {h : TypeTree.Node.ContextHom (OpenNodeContext.{u, w} Party Δ)
      (OpenNodeContext.{u, w} Party Δ')}
    (hh : OpenNodeContext.PreservesActivation h)
    {op op' : OpenProcess.{u, v, w, w'} m Party Δ} (he : OpenProcessActivationEquiv op op') :
    OpenProcessActivationEquiv (op.mapHom h) (op'.mapHom h) := by
  obtain ⟨rel, ⟨hfwd, hbwd⟩, htot₁, htot₂⟩ := he
  refine ⟨rel, ⟨?_, ?_⟩, htot₁, htot₂⟩
  · intro s t hrel lab s' hstep
    obtain ⟨t', hd, hrel'⟩ := hfwd hrel ((activationLTS_step_mapHom_iff hh op).mp hstep)
    exact ⟨t', (activationLTS_delayStep_mapHom_iff hh op').mpr hd, hrel'⟩
  · intro t s hrel lab t' hstep
    obtain ⟨s', hd, hrel'⟩ := hbwd hrel ((activationLTS_step_mapHom_iff hh op').mp hstep)
    exact ⟨s', (activationLTS_delayStep_mapHom_iff hh op).mpr hd, hrel'⟩

end Congruence

end Open
end Interaction
