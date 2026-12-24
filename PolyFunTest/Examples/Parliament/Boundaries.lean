/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import Examples.Parliament

/-! # Exact arithmetic, calendar, content, and public-interface boundaries -/

open Parliament

example : !(Tally.mk 0 0).passes .majority 0 := by decide
example : !(Tally.mk 0 0).passes .twoThirds 0 := by decide
example : !(Tally.mk 8 8).passes .majority 16 := by decide
example : (Tally.mk 9 8).passes .majority 17 := by decide
example : !(Tally.mk 67 34).passes .twoThirds 101 := by decide
example : (Tally.mk 68 33).passes .twoThirds 101 := by decide
example : (Tally.mk 1 0).passes .twoThirds 1 := by decide
example : (Tally.mk 0 0).passes .sustainChair 0 := by decide
example : (Tally.mk 3 3).passes .sustainChair 6 := by decide
example : !(Tally.mk 3 4).passes .sustainChair 7 := by decide

example : (Date.mk 2026 1 1).withinQuarter ⟨2026, 4, 30⟩ := by decide
example : !(Date.mk 2026 1 31).withinQuarter ⟨2026, 5, 1⟩ := by decide
example : (Date.mk 2025 11 30).withinQuarter ⟨2026, 2, 28⟩ := by decide
example : !(Date.mk 2026 1 1).withinQuarter ⟨2025, 12, 31⟩ := by decide
example : (Date.mk 2024 2 29).Valid := by decide
example : ¬(Date.mk 2026 2 29).Valid := by decide
example : ¬(Date.mk 2026 4 31).Valid := by decide
example : ¬(Date.mk 2026 0 1).Valid := by decide

example : (Instant.mk ⟨2026, 1, 15⟩ 86399) < ⟨⟨2026, 1, 16⟩, 0⟩ := by decide
example : (Instant.mk ⟨2026, 1, 31⟩ 0) < ⟨⟨2026, 2, 1⟩, 0⟩ := by decide
example : (Instant.mk ⟨2026, 1, 15⟩ 60) ≤ ⟨⟨2026, 1, 15⟩, 60⟩ := by decide
example : ¬(Instant.mk ⟨2026, 1, 15⟩ 86400).Valid := by decide
example : ¬(Instant.mk ⟨2026, 2, 30⟩ 0).Valid := by decide

-- An input that does not override the rules has no flags, and an override leaves a step that
-- is in order unchanged.
example (rules : Rules) (s : AssemblyState wordDomain) (time : Instant)
    (command : Command wordDomain) : flags rules s { time, command } = [] :=
  flags_eq_nil_of_override_eq_false rules s rfl

example (rules : Rules) (s next : AssemblyState wordDomain) (input : Input wordDomain)
    (events : List Event) (h : RecordedStep rules s input next events)
    (regular : flags rules s input = []) :
    RecordedStep rules s { input with override := true } next events :=
  (h.strict regular).override

example (rules : Rules) (s next : AssemblyState wordDomain) (input : Input wordDomain)
    (events : List Event) (h : RecordedStep rules s input next events)
    (regular : flags rules s input = []) : Authorized s input.command :=
  h.authorized regular

example {rules : Rules} {initial state : AssemblyState wordDomain}
    (history : History rules initial state) (regular : history.flags = []) :
    replay rules initial (history.inputs.map fun input => { input with override := false }) =
      .ok (state, history.events) :=
  history.replays_strict regular

-- An assembly that lists no rule reads the premises themselves, and no step is flagged for a
-- rule that the assembly does not apply.
example (s : AssemblyState wordDomain) (input : Input wordDomain) :
    Procedure.procedure { quorum := 1 } s input = Procedure.premises { quorum := 1 } s input :=
  Procedure.procedure_of_notInForce_eq_nil rfl s input

example (rules : Rules) (s : AssemblyState wordDomain) (input : Input wordDomain)
    (h : RuleCode.secondRequired ∈ flags rules s input) :
    RuleCode.secondRequired ∉ rules.notInForce := by
  have applies := applies_of_mem_flags rules s input h
  simpa [Rules.applies, RuleCode.optional] using applies

example (rules : Rules) : rules.applies .quorum = true :=
  rules.applies_of_optional_eq_false rfl

-- Taking rules out of force is a substitution, and its reading as a proposition is a pullback.
example (applies : RuleCode → Bool) (program : RuleProgram Nat) (post : Nat → Prop) :
    (program.restrict applies).wpFold RuleProgram.inOrder post ↔
      program.wpFold (RuleProgram.inOrderUnder applies) post :=
  RuleProgram.wpFold_inOrder_restrict applies program post

-- A count that a recorded step announces fits the voting members present and prescribes the
-- announced result.
example (rules : Rules) (s next : AssemblyState wordDomain) (input : Input wordDomain)
    (events : List Event) (id : QuestionId) (tally : Tally) (adopted : Bool)
    (h : RecordedStep rules s input next events)
    (he : Event.declared id adopted (some tally) ∈ events) :
    ∃ q ∈ s.pending, q.id = id ∧ tally.cast ≤ s.presentVoters ∧
      adopted = Procedure.result rules s q tally :=
  h.reportedCount he

example : WordEdit.apply ["a", "b"] ⟨1, 1, ["c"]⟩ = some ["a", "c"] := by decide
example : WordEdit.apply ["a", "b"] ⟨2, 0, ["c"]⟩ = some ["a", "b", "c"] := by decide
example : WordEdit.apply ["a", "b"] ⟨1, 2, []⟩ = none := by decide
example : applyWordSecondary ["a", "b"] ⟨0, 2, []⟩ (.narrow 1 1) = some ⟨1, 1, []⟩ := by decide

-- The number of a question is not accepted where the number of a member is expected.
example : True := by
  fail_if_success have : QuestionId → MemberId := fun question => question
  trivial
example : (3 : MemberId) ≠ 4 := by decide
example : (3 : QuestionId).number = 3 := rfl

example : (RuleCode.all.map RuleCode.name).Nodup := by decide
example (code : RuleCode) : code ∈ RuleCode.all := by cases code <;> decide

noncomputable example := @MeetingP
noncomputable example := @JudgmentSig
noncomputable example := @Script
noncomputable example := @boundedScript
noncomputable example := @meetingSystem
noncomputable example := @RuleSig
noncomputable example := @RuleProgram.evaluate_eq_ok_iff
noncomputable example := @RuleProgram.read_strict
noncomputable example := @RuleProgram.read_eq_ok_nil_iff
noncomputable example := @RecordedStep.authorized
noncomputable example := @step_iff
noncomputable example := @replay_iff
noncomputable example := @RecordedStep.substantiveDecision_quorum
noncomputable example := @MeetingPath.replays

example (rules : Rules) (s : AssemblyState wordDomain) (input : EnabledInput rules s) :
    (meetingSystem wordDomain rules).update s input = input.next := rfl

example (rules : Rules) (s : AssemblyState wordDomain) :
    boundedScript rules 0 s = IPFunctor.IFreeM.pure () := rfl

-- The ledger of tensions and the entry of a line are part of the public API.
noncomputable example := @Tensions.passes_twoThirds_eq_literal
noncomputable example := @Tensions.no_rank_of_amendable_recess
noncomputable example := @Journal.enter_singleton_of_ok
noncomputable example := @Journal.Extends.inputs
noncomputable example := @Journal.retract_accept
noncomputable example := @Journal.retract_inputs
noncomputable example := @Journal.Revises.entered
noncomputable example := @App.machineStep_safe
noncomputable example := @App.machineStep_keeps
noncomputable example := @App.Options.enters_eq_true_iff
noncomputable example := @App.Options.exists_trial_of_mem_inOrder
noncomputable example := @App.Options.mem_inOrder_of_trial

/-- A vote of two to one reaches two thirds under both readings, and a vote of three to two
under neither. -/
example : Tensions.literalTwoThirds ⟨2, 1⟩ = true ∧ Tensions.literalTwoThirds ⟨3, 2⟩ = false := by
  decide
