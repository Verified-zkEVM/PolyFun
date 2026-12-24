/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament.Policy
public import Examples.Parliament.Procedure.Agenda

/-!
# Transactional engine and certified recorded steps

The boundary validates structural invariants and event safety as well as reading the
command's premises. A rejected transaction returns no replacement state or events.

An input is read strictly unless it overrides the rules of order. An input that overrides them
is read under `Policy.audit`: a rule that does not hold is recorded and the reading continues.
The recorded rules are the `flags` of the input. No input passes an impossibility.

## Main statements

* `step_iff`: `step` accepts an input exactly when `RecordedStep` holds.
* `flags_eq_nil_of_override_eq_false`: an input that does not override the rules has no flags.
* `RecordedStep.derives`: a step with no flags is derived by the strict reading.
* `RecordedStep.override`: overriding the rules does not change a step that is in order.
* `RecordedStep.authorized`: in a step with no flags, the actor has the role its command requires.
* `applies_of_mem_flags`: no step is flagged for a rule that the assembly does not apply.
-/

@[expose] public section

namespace Parliament

variable {D : MotionDomain}

/-- The role a command requires of its actor: the occupant of the chair, a member recorded as
present, a member entitled to vote, or a member on the roster. While the occupant of the chair
is absent, a member who is present calls the meeting to order and any member on the roster
records attendance. Every procedure checks the role first, so a step with no flags satisfies
it (`RecordedStep.authorized`). -/
def Authorized (s : AssemblyState D) : Command D → Prop
  | .advanceBusiness a | .recognize a _ | .stateQuestion a |
    .lackSecond a | .answerJudgment a .. | .continueAfterRuling a | .openVote a |
    .announce a | .declare a _ | .count a _ | .seekConsent a | .closeConsent a |
    .report a .. | .resumeDue a _ |
    .resumeRecess a | .declareAdjourned a | .approveMinutes a .. => s.presides a = true
  | .openMeeting a => (s.presides a || s.chairEmpty && s.isPresent a) = true
  | .attendance a .. => (s.presides a || s.chairEmpty && s.isMember a) = true
  | .nextMeeting a .. => s.isMember a = true
  | .requestFloor a | .speak a | .yieldFloor a | .propose a _ | .second a |
    .withdraw a | .pointOfOrder a .. | .object a | .preside a _ => s.isPresent a = true
  | .vote a _ => s.canVote a = true
  | .note _ | .unsupported _ => True

/-- Advancing the clock changes no one's role. -/
theorem Procedure.authorized_advance {rules : Rules} {s : AssemblyState D} {now : Instant}
    {command : Command D} (h : Authorized (Procedure.advance rules s now) command) :
    Authorized s command := by
  cases command <;> exact h

/-- A program that is in order has checked the role of its actor. The proof reads the first
premises of each procedure off its rule program. -/
theorem Procedure.authorized_of_derives {rules : Rules} {s : AssemblyState D}
    {command : Command D} {result : Procedure.Result D}
    (h : ((Procedure.dispatch rules s command).restrict rules.applies).Derives result) :
    Authorized s command := by
  have required {code : RuleCode} {holds : Bool} (optional : code.optional = false)
      (passes : (holds || !rules.applies code) = true) : holds = true := by
    simpa [rules.applies_of_optional_eq_false optional] using passes
  cases command <;>
    first
    | exact trivial
    | exact required rfl ((RuleProgram.derives_restrict_rule_bind _ _ _ _ _).mp h).1
    | exact ((RuleProgram.derives_restrict_ensure_bind _ _ _ _ _).mp h).1
    | exact required rfl ((RuleProgram.derives_restrict_rule_bind _ _ _ _ _).mp
        ((RuleProgram.derives_restrict_ensure_bind _ _ _ _ _).mp h).2).1

/-- The source question may be decided without quorum only for the modeled emergencies. -/
def DecisionAuthorized (rules : Rules) (s : AssemblyState D) (id : QuestionId) : Prop :=
  ∃ q ∈ s.pending, q.id = id ∧
    (Procedure.allowsNoQuorum q.motion = true ∨ s.hasQuorum rules = true)

instance (rules : Rules) (s : AssemblyState D) (id : QuestionId) :
    Decidable (DecisionAuthorized rules s id) :=
  inferInstanceAs (Decidable (∃ q ∈ s.pending, _))

/-- A counted decision agrees with its actual source poll and the prescribed threshold. -/
def CountedDecision (rules : Rules) (s : AssemblyState D) (id : QuestionId)
    (adopted : Bool) (tally : Tally) : Prop :=
  ∃ q ∈ s.pending, ∃ poll ∈ s.poll.toList,
    q.id = id ∧ poll.question = id ∧ tally = poll.tally ∧
      adopted = Procedure.outcome rules s q poll

instance (rules : Rules) (s : AssemblyState D) (id : QuestionId)
    (adopted : Bool) (tally : Tally) : Decidable (CountedDecision rules s id adopted tally) :=
  inferInstanceAs (Decidable (∃ q ∈ s.pending, ∃ poll ∈ s.poll.toList, _))

/-- A count that the chair announced has no more votes than there are voting members present,
and the announced result is the one that the count prescribes. -/
def ReportedCount (rules : Rules) (s : AssemblyState D) (id : QuestionId)
    (adopted : Bool) (tally : Tally) : Prop :=
  ∃ q ∈ s.pending, q.id = id ∧ tally.cast ≤ s.presentVoters ∧
    adopted = Procedure.result rules s q tally

instance (rules : Rules) (s : AssemblyState D) (id : QuestionId)
    (adopted : Bool) (tally : Tally) : Decidable (ReportedCount rules s id adopted tally) :=
  inferInstanceAs (Decidable (∃ q ∈ s.pending, _))

/-- Event contracts checked independently of the procedural rule program. A contract that
restates a rule of order holds unless that rule is among the `waived` ones. -/
def EventSafe (rules : Rules) (s : AssemblyState D) (waived : List RuleCode) : Event → Prop
  | .decided id adopted tally =>
    (adopted = true → DecisionAuthorized rules s id ∨ RuleCode.quorum ∈ waived) ∧
    (s.phase = .voting → CountedDecision rules s id adopted tally)
  | .declared id adopted count =>
    (adopted = true → DecisionAuthorized rules s id ∨ RuleCode.quorum ∈ waived) ∧
    ∀ tally ∈ count, ReportedCount rules s id adopted tally
  | .consentGranted id => DecisionAuthorized rules s id ∨ RuleCode.quorum ∈ waived
  | .voteCast _ member _ => s.canVote member = true ∨ RuleCode.voterEligible ∈ waived
  | .recognized member => s.isPresent member = true
  | _ => True

instance (rules : Rules) (s : AssemblyState D) (waived : List RuleCode) (event : Event) :
    Decidable (EventSafe rules s waived event) := by
  cases event <;> unfold EventSafe <;> infer_instance

/-- Every event emitted by a transaction satisfies its independent contract. -/
def EventsSafe (rules : Rules) (s : AssemblyState D) (waived : List RuleCode)
    (events : List Event) : Prop :=
  ∀ e ∈ events, EventSafe rules s waived e

instance (rules : Rules) (s : AssemblyState D) (waived : List RuleCode) (events : List Event) :
    Decidable (EventsSafe rules s waived events) :=
  inferInstanceAs (Decidable (∀ e ∈ events, _))

/-- The policy under which an input is read: strict, unless the input overrides the rules of
order. An overriding input is read with every breach recorded. -/
def Input.policy (input : Input D) : Policy := if input.override then .audit else .strict

/-- The rules of order that an input breaches when it is recorded, in the order its procedure
checks them. An input that does not override the rules has none. -/
def flags (rules : Rules) (s : AssemblyState D) (input : Input D) : List RuleCode :=
  ((Procedure.procedure rules s input).read input.policy).2

/-- Inference semantics: the reading of the rule program gives a candidate, and the contracts
of the candidate hold. -/
inductive RecordedStep (rules : Rules) (s : AssemblyState D) (input : Input D) :
    AssemblyState D → List Event → Prop where
  | record (valid : s.WellFormed) {candidate : AssemblyState D} {events : List Event}
      (reading : ((Procedure.procedure rules s input).read input.policy).1 =
        .ok (candidate, events))
      (preserves : candidate.WellFormed)
      (safe : EventsSafe rules s (flags rules s input) events) :
      RecordedStep rules s input { candidate with revision := s.revision + 1 } events

/-- Check an input atomically. An invalid input produces neither state nor events. -/
def step (rules : Rules) (s : AssemblyState D) (input : Input D) :
    Except Rejection (AssemblyState D × List Event) :=
  if !decide s.WellFormed then .error (.impossible .invalidState)
  else match ((Procedure.procedure rules s input).read input.policy).1 with
  | .error rejection => .error rejection
  | .ok (candidate, events) =>
    if decide (candidate.WellFormed ∧ EventsSafe rules s (flags rules s input) events) then
      .ok ({ candidate with revision := s.revision + 1 }, events)
    else .error (.impossible .invalidState)

/-- Every rule of order the input breaches in this state, in the order its procedure checks
them. `step` reports only the first of them. -/
def breaches (rules : Rules) (s : AssemblyState D) (input : Input D) : List RuleCode :=
  (Procedure.procedure rules s input).diagnose

/-- An input that does not override the rules of order is read strictly, so it has no flags. -/
theorem flags_eq_nil_of_override_eq_false (rules : Rules) (s : AssemblyState D)
    {input : Input D} (h : input.override = false) : flags rules s input = [] := by
  simp [flags, Input.policy, h, RuleProgram.read_strict]

/-- The flags of an overriding input are the breaches of its command. -/
theorem flags_eq_breaches_of_override (rules : Rules) (s : AssemblyState D)
    {input : Input D} (h : input.override = true) :
    flags rules s input = breaches rules s input := by
  simp [flags, breaches, RuleProgram.diagnose, Input.policy, h]

/-- No step is flagged for a rule of order that the assembly does not apply. -/
theorem applies_of_mem_flags (rules : Rules) (s : AssemblyState D) (input : Input D)
    {code : RuleCode} (h : code ∈ flags rules s input) : rules.applies code = true :=
  RuleProgram.applies_of_mem_read_restrict rules.applies input.policy _ h

theorem step_sound (rules : Rules) (s next : AssemblyState D) (input : Input D)
    (events : List Event) (h : step rules s input = .ok (next, events)) :
    RecordedStep rules s input next events := by
  unfold step at h
  split at h
  next hbad => contradiction
  next hv =>
    have valid : s.WellFormed := by simpa using hv
    split at h
    next error he => contradiction
    next candidate es he =>
      split at h
      next hc =>
        have checks : candidate.WellFormed ∧ EventsSafe rules s (flags rules s input) es := by
          simpa using hc
        cases h
        exact .record valid he checks.1 checks.2
      next hc => contradiction

theorem step_complete (rules : Rules) (s next : AssemblyState D) (input : Input D)
    (events : List Event) (h : RecordedStep rules s input next events) :
    step rules s input = .ok (next, events) := by
  cases h with
  | record valid reading preserves safe => simp [step, valid, reading, preserves, safe]

theorem step_iff (rules : Rules) (s next : AssemblyState D) (input : Input D)
    (events : List Event) :
    step rules s input = .ok (next, events) ↔ RecordedStep rules s input next events :=
  ⟨step_sound rules s next input events, step_complete rules s next input events⟩

/-- A step with no flags is derived by the strict reading of its rule program. -/
theorem RecordedStep.derives {rules : Rules} {s next : AssemblyState D}
    {input : Input D} {events : List Event}
    (h : RecordedStep rules s input next events) (regular : flags rules s input = []) :
    ∃ candidate, (Procedure.procedure rules s input).Derives (candidate, events) ∧
      next = { candidate with revision := s.revision + 1 } := by
  cases h with
  | record _ reading _ _ =>
    exact ⟨_, (RuleProgram.evaluate_eq_ok_iff _ _).mp
      (RuleProgram.evaluate_eq_ok_of_read (Prod.ext reading regular)), rfl⟩

/-- A step with no flags is also the step of the same input without the override. -/
theorem RecordedStep.strict {rules : Rules} {s next : AssemblyState D}
    {input : Input D} {events : List Event}
    (h : RecordedStep rules s input next events) (regular : flags rules s input = []) :
    RecordedStep rules s { input with override := false } next events := by
  have unflagged := flags_eq_nil_of_override_eq_false rules s
    (input := { input with override := false }) rfl
  cases h with
  | record valid reading preserves safe =>
    have strict := RuleProgram.evaluate_eq_ok_of_read (Prod.ext reading regular)
    refine .record valid ?_ preserves ?_
    · exact (congrArg Prod.fst (RuleProgram.read_strict _)).trans strict
    · rw [unflagged]
      rwa [regular] at safe

/-- Overriding the rules of order does not change a step that is in order. -/
theorem RecordedStep.override {rules : Rules} {s next : AssemblyState D}
    {input : Input D} {events : List Event}
    (h : RecordedStep rules s { input with override := false } next events) :
    RecordedStep rules s { input with override := true } next events := by
  have regular := flags_eq_nil_of_override_eq_false rules s
    (input := { input with override := false }) rfl
  cases h with
  | record valid reading preserves safe =>
    have strict := RuleProgram.evaluate_eq_ok_of_read (Prod.ext reading regular)
    have audited := RuleProgram.read_of_evaluate_eq_ok
      (Input.policy { input with override := true }) strict
    have overridden : flags rules s { input with override := true } = [] :=
      congrArg Prod.snd audited
    refine .record valid (congrArg Prod.fst audited) preserves ?_
    rw [overridden]
    rwa [regular] at safe

/-- In a step with no flags, the actor has the role that the command requires. -/
theorem RecordedStep.authorized {rules : Rules} {s next : AssemblyState D}
    {input : Input D} {events : List Event}
    (h : RecordedStep rules s input next events) (regular : flags rules s input = []) :
    Authorized s input.command := by
  obtain ⟨_, derivation, -⟩ := h.derives regular
  exact Procedure.authorized_advance (Procedure.authorized_of_derives
    ((RuleProgram.derives_restrict_ensure_bind _ _ _ _ _).mp derivation).2)

theorem RecordedStep.wellFormed {rules : Rules} {s next : AssemblyState D}
    {input : Input D} {events : List Event}
    (h : RecordedStep rules s input next events) : next.WellFormed := by
  cases h with
  | record _ _ preserves _ => exact preserves

theorem RecordedStep.eventsSafe {rules : Rules} {s next : AssemblyState D}
    {input : Input D} {events : List Event}
    (h : RecordedStep rules s input next events) :
    EventsSafe rules s (flags rules s input) events := by
  cases h with | record _ _ _ safe => exact safe

theorem RecordedStep.deterministic {rules : Rules} {s next next' : AssemblyState D}
    {input : Input D} {events events' : List Event}
    (h : RecordedStep rules s input next events) (h' : RecordedStep rules s input next' events') :
    next = next' ∧ events = events' := by
  have he := (step_complete rules s next input events h).symm.trans
    (step_complete rules s next' input events' h')
  exact Prod.mk.inj (Except.ok.inj he)

theorem RecordedStep.revision {rules : Rules} {s next : AssemblyState D}
    {input : Input D} {events : List Event}
    (h : RecordedStep rules s input next events) : next.revision = s.revision + 1 := by
  cases h
  rfl

theorem RecordedStep.substantiveDecision_quorum {rules : Rules} {s next : AssemblyState D}
    {input : Input D} {events : List Event} {id : QuestionId} {tally : Tally}
    (h : RecordedStep rules s input next events)
    (he : Event.decided id true tally ∈ events)
    (ordinary : ∀ q ∈ s.pending, q.id = id → Procedure.allowsNoQuorum q.motion = false)
    (enforced : RuleCode.quorum ∉ flags rules s input) :
    s.hasQuorum rules = true := by
  have safe := h.eventsSafe _ he
  obtain ⟨q, hq, hid, hquorum⟩ := (safe.1 rfl).resolve_right enforced
  rcases hquorum with emergency | quorum
  · simp [ordinary q hq hid] at emergency
  · exact quorum

theorem RecordedStep.countedDecision {rules : Rules} {s next : AssemblyState D}
    {input : Input D} {events : List Event} {id : QuestionId} {tally : Tally}
    {adopted : Bool} (h : RecordedStep rules s input next events)
    (voting : s.phase = .voting) (he : Event.decided id adopted tally ∈ events) :
    CountedDecision rules s id adopted tally := (h.eventsSafe _ he).2 voting

/-- A count that a recorded step announces has no more votes than there are voting members
present, and the announced result is the one that the count prescribes. -/
theorem RecordedStep.reportedCount {rules : Rules} {s next : AssemblyState D}
    {input : Input D} {events : List Event} {id : QuestionId} {tally : Tally}
    {adopted : Bool} (h : RecordedStep rules s input next events)
    (he : Event.declared id adopted (some tally) ∈ events) :
    ReportedCount rules s id adopted tally := (h.eventsSafe _ he).2 tally rfl

/-- Construct a validated empty session with its regular presiding officer in the chair.
Membership changes require a new configuration. -/
def initializeAssembly (D : MotionDomain) (rules : Rules) (members : List Member)
    (chair : MemberId) (calendar : Calendar) (now : Instant)
    (committees : List Committee := []) : Except Impossible (AssemblyState D) :=
  let s : AssemblyState D := { members, officer := chair, calendar, now, committees }
  if decide s.WellFormed && rules.quorum > 0 && rules.speechesPerQuestion > 0 &&
      rules.speechSeconds > 0 && rules.notInForce.all (·.optional) &&
      decide (committees.map (·.id)).Nodup then .ok s
  else .error .invalidConfiguration

end Parliament
