/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament.Routine

/-! # Taking recorded steps back

The person who keeps the journal makes slips: a word misspelled, a vote entered for the wrong
member. `Journal.retract` takes the last recorded step back. The journal returns to the state and
the certified history that it had before the step, and it keeps the input of the step in its
list of retracted steps. `Journal.undo` takes several steps back.

Taking a step back corrects the record. It is no act of the assembly. An assembly reverses what
it has done by the motions that RONR gives for that.

`Journal.Revises` relates a journal to the journals that are reached from it by recording steps
and by taking steps back. `Journal.Revises.entered` says that such a journal still holds every
input that the first one held, in its history or among its retracted steps. -/

@[expose] public section

namespace Parliament

variable {D : MotionDomain}

/-- The last recorded step: the state before it and its input. -/
def History.last? {rules : Rules} {initial state : AssemblyState D} :
    History rules initial state → Option (AssemblyState D × Input D)
  | .nil => none
  | .snoc (state := before) _ input => some (before, input.input)

/-- The history without its last step, with the state that it leads to. A history with no step
is unchanged. -/
def History.pop {rules : Rules} {initial state : AssemblyState D} :
    History rules initial state → (before : AssemblyState D) × History rules initial before
  | .nil => ⟨initial, .nil⟩
  | .snoc (state := before) past _ => ⟨before, past⟩

/-- Take the last recorded step back. The journal returns to the state and the history before
the step, and the step joins the retracted steps. `describe` puts the step in words, from the
state before it. A journal with no recorded step is unchanged. -/
def Journal.retract {rules : Rules} (journal : Journal D rules)
    (describe : AssemblyState D → Command D → String) : Journal D rules :=
  match journal.history.last? with
  | none => journal
  | some (before, input) =>
    ⟨journal.initial, journal.initialValid, journal.history.pop.1, journal.history.pop.2,
      journal.retracted ++ [⟨journal.state.revision, input, describe before input.command⟩]⟩

/-- Take the last `steps` recorded steps back, the latest first. -/
def Journal.undo {rules : Rules} (describe : AssemblyState D → Command D → String) :
    Nat → Journal D rules → Journal D rules
  | 0, journal => journal
  | steps + 1, journal => undo describe steps (journal.retract describe)

/-- Taking back a step that was just recorded restores the journal. The step is noted among
the retracted steps, with the revision that it had produced. -/
theorem Journal.retract_accept {rules : Rules} (journal : Journal D rules)
    (input : EnabledInput rules journal.state)
    (describe : AssemblyState D → Command D → String) :
    (journal.accept input).retract describe =
      { journal with
        retracted := journal.retracted ++
          [⟨input.next.revision, input.input, describe journal.state input.input.command⟩] } :=
  rfl

/-- Taking a step back removes the last input of the history, and no other. -/
theorem Journal.retract_inputs {rules : Rules} (journal : Journal D rules)
    (describe : AssemblyState D → Command D → String) :
    (journal.retract describe).history.inputs = journal.history.inputs.dropLast := by
  obtain ⟨initial, valid, state, history, retracted⟩ := journal
  cases history with
  | nil => rfl
  | snoc past input => simp [Journal.retract, History.last?, History.pop, History.inputs]

/-- Taking a step back leaves the starting state as it was. -/
theorem Journal.retract_initial {rules : Rules} (journal : Journal D rules)
    (describe : AssemblyState D → Command D → String) :
    (journal.retract describe).initial = journal.initial := by
  unfold Journal.retract
  split <;> rfl

/-! ## Every input is kept -/

/-- Every input that a journal holds: the inputs of its history, then the inputs of the steps
that were taken back. -/
def Journal.entered {rules : Rules} (journal : Journal D rules) : List (Input D) :=
  journal.history.inputs ++ journal.retracted.map (·.input)

/-- A journal that is reached from `first` by recording steps and by taking recorded steps
back. -/
inductive Journal.Revises {rules : Rules} (first : Journal D rules) : Journal D rules → Prop where
  /-- A journal revises itself. -/
  | refl : Revises first first
  /-- One more recorded step. -/
  | accept {last : Journal D rules} (past : Revises first last)
      (input : EnabledInput rules last.state) : Revises first (last.accept input)
  /-- The last recorded step is taken back. -/
  | retract {last : Journal D rules} (past : Revises first last)
      (describe : AssemblyState D → Command D → String) : Revises first (last.retract describe)

/-- A journal that extends another revises it. -/
theorem Journal.Extends.revises {rules : Rules} {first last : Journal D rules}
    (grows : first.Extends last) : first.Revises last := by
  induction grows with
  | refl => exact .refl
  | accept past input ih => exact ih.accept input

theorem Journal.Revises.trans {rules : Rules} {first middle last : Journal D rules}
    (early : first.Revises middle) (late : middle.Revises last) : first.Revises last := by
  induction late with
  | refl => exact early
  | accept past input ih => exact ih.accept input
  | retract past describe ih => exact ih.retract describe

/-- Taking steps back revises the journal. -/
theorem Journal.revises_undo {rules : Rules} (describe : AssemblyState D → Command D → String)
    (steps : Nat) (journal : Journal D rules) : journal.Revises (journal.undo describe steps) := by
  induction steps generalizing journal with
  | zero => exact .refl
  | succ steps ih => exact (Revises.refl.retract describe).trans (ih _)

/-- A revised journal starts from the same state as the first journal. -/
theorem Journal.Revises.initial {rules : Rules} {first last : Journal D rules}
    (revises : first.Revises last) : last.initial = first.initial := by
  induction revises with
  | refl => rfl
  | accept past input ih => exact ih
  | retract past describe ih => rw [Journal.retract_initial, ih]

/-- Recording a step adds its input to the inputs that the journal holds. -/
theorem Journal.entered_accept {rules : Rules} (journal : Journal D rules)
    (input : EnabledInput rules journal.state) :
    journal.entered.Sublist (journal.accept input).entered :=
  (List.sublist_append_left _ _).append (List.Sublist.refl _)

/-- Taking a step back moves its input from the history to the retracted steps. The journal
holds the same inputs as before. -/
theorem Journal.entered_retract {rules : Rules} (journal : Journal D rules)
    (describe : AssemblyState D → Command D → String) :
    (journal.retract describe).entered.Perm journal.entered := by
  obtain ⟨initial, valid, state, history, retracted⟩ := journal
  cases history with
  | nil => exact .refl _
  | snoc past input =>
    simp only [Journal.entered, Journal.retract, History.last?, History.pop, History.inputs,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm

/-- A revised journal holds every input that the first journal held, as many times. Recording
and taking back lose nothing that was entered. -/
theorem Journal.Revises.entered {rules : Rules} {first last : Journal D rules}
    (revises : first.Revises last) : first.entered.Subperm last.entered := by
  induction revises with
  | refl => exact List.Subperm.refl _
  | accept past input ih => exact ih.trans (Journal.entered_accept _ input).subperm
  | retract past describe ih => exact ih.trans (Journal.entered_retract _ describe).symm.subperm

/-- An input that the first journal held is held by every journal that revises it. -/
theorem Journal.Revises.mem_entered {rules : Rules} {first last : Journal D rules}
    (revises : first.Revises last) {input : Input D} (held : input ∈ first.entered) :
    input ∈ last.entered := revises.entered.subset held

end Parliament
