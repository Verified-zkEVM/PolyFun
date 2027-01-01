/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Path.Observation

/-!
# The sections that select a path

Closed runs of programs that repeat a request.
-/

@[expose] public section

open PFunctor FreeM Path

namespace PolyFunTest.Sections

/-- Two requests, each answered by a bit. -/
abbrev bits : PFunctor.{0, 0} := ⟨Bool, fun _ => Bool⟩

/-- Ask the request `false` twice and return the second answer. -/
def repeatRead : FreeM bits Bool := (FreeM.lift false).bind fun _ => FreeM.lift false

/-! ## Visited positions

The run asks `false` twice and never asks `true`. The first example fails if the criterion asks for
agreement at an unvisited request. The second fails if a path keeps one answer for each request in
place of one for each visit: its two answers to `false` differ, so no section selects it. -/

example (f g : Bool → Bool) :
    ofHandler g repeatRead = ofHandler f repeatRead ↔ g false = f false := by
  rw [ofHandler_eq_iff_agree_positions]
  change (∀ a ∈ [false, false], g a = f a) ↔ _
  simp

example (f : Bool → Bool) :
    ofHandler f repeatRead ≠ (⟨true, false, ⟨⟩⟩ : (_ : Bool) × (_ : Bool) × PUnit) := by
  refine fun h => absurd ((ofHandler_eq_iff f repeatRead _).mp h) fun h => ?_
  have h₁ : true = f false := h ⟨false, true⟩ (List.mem_cons_self ..)
  have h₂ : false = f false := h ⟨false, false⟩ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact Bool.noConfusion (h₁.trans h₂.symm)

/-! ## Transport along a lens

The lens sends both requests to one and negates each answer to `true`. The program asks `true` only
after the answer `true` to `false`, and stops at the first `false`. Run on the section itself, with
no pullback, it would ask three times. The example fails then, or if the lens law stops rewriting on
closed interfaces. -/

/-- One request, answered by a bit. -/
abbrev bit : PFunctor.{0, 0} := ⟨Unit, fun _ => Bool⟩

/-- Route both requests to the single one, and negate the answers to `true`. -/
def route : Lens bits bit := ⟨fun _ => (), fun a b => if a then !b else b⟩

/-- Ask `false`, then ask `true` until it answers `false`, at most twice. -/
def adaptive : FreeM bits Unit :=
  (FreeM.lift false).bind fun b => if b then
    (FreeM.lift true).bind fun b => if b then (FreeM.lift true).bind fun _ => pure () else pure ()
  else pure ()

example : positions (adaptive.mapLens route) (ofHandler (fun _ => true) _) = [(), ()] := by
  rw [positions_ofHandler_mapLens]
  rfl

end PolyFunTest.Sections
