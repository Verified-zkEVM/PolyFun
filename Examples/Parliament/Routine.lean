/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament.Minutes.History

/-!
# Routine steps and lines of several commands

A secretary writes down what the assembly did. The record leaves out the steps that follow as
a matter of course. A member who makes a motion sought the floor and was recognized. A motion
that the chair declares carried was stated and put to a vote. `routine` gives the steps that a
command implies in a state.

`Journal.enter` enters the commands of one line. With `imply`, a command that is not in order
as it stands is entered after its routine steps. Each step is read by the rules of order as
any other input is, so an implied step is recorded only if it is in order. The line is entered
whole or not at all: the result is a journal that extends the first, or the step that was
refused.

With `override`, a step that breaches a rule of order is recorded with its breach. A step
that is in order is read strictly, so it is never recorded as an override.

## Main definitions

* `routine`: the steps that a command implies in a state.
* `Journal.Extends`: one journal adds recorded steps to another and changes nothing else.
* `Journal.enter`: enter the commands of a line, all or none.
-/

@[expose] public section

namespace Parliament

variable {D : MotionDomain}

/-! ## Routine steps -/

/-- The member who holds the floor yields it. -/
def yields (s : AssemblyState D) : List (Command D) :=
  s.floor.toList.map fun floor => .yieldFloor floor.member

/-- A member who has not sought the floor seeks it. -/
def seeksFloor (s : AssemblyState D) (member : MemberId) : List (Command D) :=
  if s.requests.contains member then [] else [.requestFloor member]

/-- The chair states a motion that has been made. -/
def states (s : AssemblyState D) : List (Command D) :=
  if s.proposal.isSome then [.stateQuestion s.chair] else []

/-- The steps that a command implies in a state, in order.

* A member who makes a motion or speaks holds the floor. The member who held it yielded, and
  the member sought the floor and was recognized. A motion that was made before is stated
  first, since debate and further motions follow the statement of the question. An appeal
  needs no recognition.
* The chair recognizes a member who sought the floor, after the member who held it yielded.
* The chair puts a question, or asks for unanimous consent, after stating it and after the
  speaker yielded.
* A vote, a declared result and a count follow the putting of the question.
* The chair finds that no member objected after asking for unanimous consent.

The list is computed from the state and is not checked here. `Journal.enter` reads each step
by the rules of order. -/
def routine (s : AssemblyState D) : Command D → List (Command D)
  | .propose _ (.appeal _) => []
  | .propose actor _ | .speak actor =>
    if s.floor.any (·.member == actor) then [] else
      yields s ++ states s ++ seeksFloor s actor ++ [.recognize s.chair actor]
  | .recognize _ member =>
    if s.floor.any (·.member == member) then [] else
      yields s ++ states s ++ seeksFloor s member
  | .openVote _ | .seekConsent _ => yields s ++ states s
  | .vote .. | .declare .. | .count .. =>
    if s.phase == .voting then [] else yields s ++ states s ++ [.openVote s.chair]
  | .closeConsent _ =>
    if s.phase == .consent then [] else yields s ++ states s ++ [.seekConsent s.chair]
  | _ => []

/-! ## Journals that extend a journal -/

/-- One journal extends another when it adds recorded steps to it and changes nothing else. -/
inductive Journal.Extends {rules : Rules} (first : Journal D rules) : Journal D rules → Prop where
  /-- A journal extends itself. -/
  | refl : Extends first first
  /-- An extension with one more recorded step. -/
  | accept {last : Journal D rules} (past : Extends first last)
      (input : EnabledInput rules last.state) : Extends first (last.accept input)

/-- The inputs of an extension are the inputs of the first journal, followed by those added. -/
theorem Journal.Extends.inputs {rules : Rules} {first last : Journal D rules}
    (grows : first.Extends last) :
    ∃ added, last.history.inputs = first.history.inputs ++ added := by
  induction grows with
  | refl => exact ⟨[], (List.append_nil _).symm⟩
  | accept past input ih =>
    obtain ⟨added, h⟩ := ih
    exact ⟨added ++ [input.input], by rw [Journal.accept_inputs, h, List.append_assoc]⟩

/-- An extension starts from the same state as the first journal. -/
theorem Journal.Extends.initial {rules : Rules} {first last : Journal D rules}
    (grows : first.Extends last) : last.initial = first.initial := by
  induction grows with
  | refl => rfl
  | accept past input ih => exact ih

theorem Journal.Extends.trans {rules : Rules} {first middle last : Journal D rules}
    (early : first.Extends middle) (late : middle.Extends last) : first.Extends last := by
  induction late with
  | refl => exact early
  | accept past input ih => exact ih.accept input

/-! ## Entering a line -/

/-- One step that a line has entered. -/
structure EnteredStep (D : MotionDomain) where
  /-- The state before the step. -/
  before : AssemblyState D
  /-- The command of the step. -/
  command : Command D
  /-- The revision that the step produced. -/
  revision : Nat
  /-- The rules of order that the step breaches. -/
  flags : List RuleCode
  /-- Whether the line implied the step. -/
  implied : Bool

/-- A journal that extends `journal` by the steps of a line. -/
structure Entered {rules : Rules} (journal : Journal D rules) where
  /-- The journal after the line. -/
  next : Journal D rules
  /-- The journal after the line extends the journal before it. -/
  grows : journal.Extends next
  /-- The steps that the line entered, in order. -/
  steps : List (EnteredStep D)

/-- The step at which a line was refused. None of the steps of the line is kept. -/
structure Refused (D : MotionDomain) where
  /-- The state in which the step was refused. -/
  before : AssemblyState D
  /-- The input that was refused, read strictly. -/
  input : Input D
  /-- Why it was refused. -/
  rejection : Rejection
  /-- Whether the line implied the step. -/
  implied : Bool
  /-- The number of steps of the line that were in order before this one. -/
  entered : Nat

/-- Read one command at a time. The command is read strictly. If it breaches a rule of order
and `override` is set, it is read again as an input that overrides the rules. A command that is
in order is therefore never recorded as an override. -/
def Journal.read {rules : Rules} (journal : Journal D rules) (now : Instant) (override : Bool)
    (command : Command D) : Except Rejection (EnabledInput rules journal.state) :=
  match checkInput rules journal.state ⟨now, command, false⟩ with
  | .error (.breach code) =>
    if override then checkInput rules journal.state ⟨now, command, true⟩
    else .error (.breach code)
  | result => result

/-- Add one step to the steps of a line, or refuse the line at that step. -/
def Entered.step {rules : Rules} {journal : Journal D rules} (entered : Entered journal)
    (now : Instant) (override implied : Bool) (command : Command D) :
    Except (Refused D) (Entered journal) :=
  match entered.next.read now override command with
  | .error rejection =>
    .error ⟨entered.next.state, ⟨now, command, false⟩, rejection, implied, entered.steps.length⟩
  | .ok input =>
    .ok ⟨entered.next.accept input, entered.grows.accept input,
      entered.steps ++ [⟨entered.next.state, command, input.next.revision, input.flags, implied⟩]⟩

/-- Add one command of a line. With `imply`, a command that is not in order as it stands is
entered after its routine steps. -/
def Entered.command {rules : Rules} {journal : Journal D rules} (entered : Entered journal)
    (now : Instant) (override imply : Bool) (command : Command D) :
    Except (Refused D) (Entered journal) := do
  let state := entered.next.state
  let direct := match checkInput rules state ⟨now, command, false⟩ with
    | .ok _ => true
    | .error _ => false
  let implied := if imply && !direct then routine state command else []
  let prepared ← implied.foldlM (fun entered step => entered.step now override true step) entered
  prepared.step now override false command

/-- Enter the commands of a line at one time, in order. The result is a journal that extends
this one by every step of the line, or the step at which the line was refused. -/
def Journal.enter {rules : Rules} (journal : Journal D rules) (now : Instant)
    (override imply : Bool) (commands : List (Command D)) :
    Except (Refused D) (Entered journal) :=
  commands.foldlM (fun entered command => entered.command now override imply command)
    ⟨journal, .refl, []⟩

/-- A line with no command enters nothing. -/
theorem Journal.enter_nil {rules : Rules} (journal : Journal D rules) (now : Instant)
    (override imply : Bool) : journal.enter now override imply [] = .ok ⟨journal, .refl, []⟩ :=
  rfl

/-- A command that is in order as it stands is entered alone and without an override. This
holds whether or not the line implies routine steps or may override the rules. -/
theorem Journal.enter_singleton_of_ok {rules : Rules} (journal : Journal D rules)
    (now : Instant) (override imply : Bool) (command : Command D)
    (input : EnabledInput rules journal.state)
    (h : checkInput rules journal.state ⟨now, command, false⟩ = .ok input) :
    journal.enter now override imply [command] =
      .ok ⟨journal.accept input, .accept .refl input,
        [⟨journal.state, command, input.next.revision, input.flags, false⟩]⟩ := by
  simp [Journal.enter, Entered.command, Entered.step, Journal.read, h]

/-- A command that is entered exactly, with no implied step and no override, is refused
exactly when the rules reject it as an input. -/
theorem Journal.enter_singleton_of_error {rules : Rules} (journal : Journal D rules)
    (now : Instant) (command : Command D) (rejection : Rejection)
    (h : checkInput rules journal.state ⟨now, command, false⟩ = .error rejection) :
    journal.enter now false false [command] =
      .error ⟨journal.state, ⟨now, command, false⟩, rejection, false, 0⟩ := by
  cases rejection <;> simp [Journal.enter, Entered.command, Entered.step, Journal.read, h]

end Parliament
