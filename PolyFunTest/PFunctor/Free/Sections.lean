/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Path.Observation

/-!
# The sections that select a path

Runs that repeat or skip a request, and a lower bound for programs with two types of answers.
-/

@[expose] public section

open PFunctor FreeM Path

namespace PolyFunTest.Sections

/-- Two requests, each answered by a bit. -/
abbrev bits : PFunctor.{0, 0} := ⟨Bool, fun _ => Bool⟩

/-- Ask the request `false` twice and return the second answer. -/
def repeatRead : FreeM bits Bool := (FreeM.lift false).bind fun _ => FreeM.lift false

/-! ## Reading a vector

The order and multiplicity of the requests matter even if no section selects the path. -/

private def address (i : Fin 3) : Bool := decide (i.val > 0)

example {ω : Type} [AddMonoid ω] (c : Bool → ω) :
    let f := fun i => FreeM.lift (P := bits) (address i)
    ∀ p : Path (Vector.ofFnM f), charge c (Vector.ofFnM f) p = c false + (c true + c true) := by
  intro f p
  refine (charge_ofFnM f (c ∘ address) (fun _ => charge_lift _) p).trans ?_
  simp [List.ofFn_succ, Function.comp_def, address]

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

/-! ## Prices and sensitivity -/

-- The first run stops after one request. The other request exceeds its budget.
example (g : Bool → Bool) (h : g false = false) :
    ofHandler g adaptive = ofHandler (fun _ => false) adaptive := by
  refine ofHandler_eq_of_agree_of_charge_le (fun a : Bool => if a then 2 else 1)
    (fun _ => false) g adaptive (b := (1 : ℕ)) (by decide) ?_
  intro a ha
  cases a
  · exact h
  · exact absurd ha (by decide)

-- Two visits incur two charges even when a section fixes the answer.
example (f : Bool → Bool) :
    charge (fun _ => 1) repeatRead (ofHandler f repeatRead) = (2 : ℕ) := rfl

/-- The request `false` reads a flag and `true` reads a number. -/
abbrev gated : PFunctor.{0, 0} := ⟨Bool, fun a => cond a ℕ Bool⟩

/-- Fix the flag and number independently. -/
def answers (b : Bool) (n : ℕ) : (a : gated.A) → gated.B a
  | false => b
  | true => n

/-- One implementation reads the flag first. -/
def gatedRead : FreeM gated ℕ :=
  .liftBind false fun b => cond b (FreeM.lift (P := gated) true) (pure 0)

example (b : Bool) (n : ℕ) :
    output gatedRead (ofHandler (answers b n) gatedRead) = if b then n else 0 := by
  cases b <;> rfl

section

variable (p : FreeM gated ℕ)
  (correct : ∀ b n, output p (ofHandler (answers b n) p) = if b then n else 0)

include correct

-- Starting at (true, 1), changing either answer alone can make the output zero.
private theorem alternative (a : gated.A) :
    ∃ g : (i : gated.A) → gated.B i, (∀ i, i ≠ a → g i = answers true 1 i) ∧
      output p (ofHandler g p) = 0 := by
  cases a
  · refine ⟨answers false 1, ?_, by simp [correct]⟩
    intro i hi
    cases i
    · exact absurd rfl hi
    · rfl
  · refine ⟨answers true 0, ?_, by simp [correct]⟩
    intro i hi
    cases i
    · rfl
    · exact absurd rfl hi

-- Every correct implementation reads both inputs at (true, 1).
example :
    (fun _ : Bool => (1 : ℕ)) ≤ charge (fun a i => if a = i then 1 else 0) p
      (ofHandler (answers true 1) p) := by
  let c : Bool → Bool → ℕ := fun a i => if a = i then 1 else 0
  have total : ∑ a ∈ ({false, true} : Finset Bool), c a = fun _ => 1 := by
    funext i
    cases i <;> simp [c]
  rw [← total]
  refine sum_le_charge_of_sensitive c (answers true 1) p _ ?_
  intro a _
  obtain ⟨g, agree, zero⟩ := alternative p correct a
  exact ⟨g, agree, by simp [zero, correct]⟩

-- Either request could come first. There is always a zero-output run with both visits.
example : ∃ g : (i : gated.A) → gated.B i,
    output p (ofHandler g p) = 0 ∧ (2 : ℕ) ≤ charge (fun _ => 1) p (ofHandler g p) := by
  have visits : ∀ i ∈ (Set.univ : Set gated.A), i ∈ positions p (ofHandler (answers true 1) p) := by
    intro i _
    obtain ⟨g, agree, zero⟩ := alternative p correct i
    exact mem_positions_of_output_ne agree (by simp [zero, correct])
  obtain ⟨a, _, keep⟩ := exists_mem_preserving_visits _ _ ⟨false, Set.mem_univ _⟩ visits
  obtain ⟨g, agree, zero⟩ := alternative p correct a
  refine ⟨g, zero, ?_⟩
  have bound := sum_le_charge_of_subset_positions (fun _ => (1 : ℕ))
    (p := p) (r := ofHandler g p) ({false, true} : Finset Bool)
    (fun i _ => keep g agree i (Set.mem_univ i))
  simpa using bound

end

end PolyFunTest.Sections
