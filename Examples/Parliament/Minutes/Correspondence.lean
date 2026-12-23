/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament.Minutes.Document

/-! # Reconstruction and incremental documents agree for the same accepted journal -/

public section

namespace Parliament

variable {D : MotionDomain}

/-- No choice of proof or reconstruction path changes the document for a fixed history of inputs. -/
theorem History.entries_determined {rules : Rules} {initial a b : AssemblyState D}
    (first : History rules initial a) (second : History rules initial b)
    (same : first.inputs = second.inputs) : first.entries = second.entries := by
  induction first generalizing b with
  | nil =>
    cases second with
    | nil => rfl
    | snoc past input => simp [History.inputs] at same
  | @snoc source past input ih =>
    cases second with
    | nil => simp [History.inputs] at same
    | @snoc otherSource otherPast otherInput =>
      have parts : past.inputs = otherPast.inputs ∧ input.input = otherInput.input :=
        List.append_singleton_inj.mp same
      have states : source = otherSource :=
        (replay_deterministic past.replays (by rw [parts.1]; exact otherPast.replays)).1
      subst otherSource
      have entries := ih otherPast parts.1
      rcases input with ⟨time, command, next, events, legal⟩
      rcases otherInput with ⟨otherTime, otherCommand, otherNext, otherEvents, otherLegal⟩
      obtain ⟨_, same⟩ := parts
      obtain ⟨rfl, rfl⟩ := Input.mk.inj same
      obtain ⟨rfl, rfl⟩ := legal.deterministic otherLegal
      simp only [History.entries, entries]

/-- Reconstructing a journal leaves every per-meeting draft unchanged. -/
theorem draftMinutes_reconstruction {rules : Rules} (first second : Journal D rules)
    (initial : first.initial = second.initial)
    (inputs : first.history.inputs = second.history.inputs) (meeting : Nat) :
    (draftMinutes first meeting).entries = (draftMinutes second meeting).entries := by
  rcases first with ⟨initial₁, valid₁, state₁, history₁⟩
  rcases second with ⟨initial₂, valid₂, state₂, history₂⟩
  dsimp at initial inputs ⊢
  subst initial₂
  simp only [draftMinutes, DraftMinutes.entries,
    History.entries_determined history₁ history₂ inputs]

end Parliament
