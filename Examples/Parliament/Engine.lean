/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament.Policy
public import Examples.Parliament.Procedure.Agenda

/-!
# Transactional engine and certified legal steps

The boundary validates structural invariants and event safety as well as deriving the
command's premises. A rejected transaction returns no replacement state or events.
-/

@[expose] public section

namespace Parliament

variable {D : MotionDomain}

/-- The role a command requires of its actor: the occupant of the chair, a member recorded as
present, a member entitled to vote, or a member on the roster. While the occupant of the chair
is absent, a member who is present calls the meeting to order and any member on the roster
records attendance. Every procedure checks the role first, so a legal step satisfies it
(`LegalStep.authorized`). -/
def Authorized (s : AssemblyState D) : Command D → Prop
  | .advanceBusiness a | .recognize a _ | .stateQuestion a |
    .lackSecond a | .answerJudgment a .. | .continueAfterRuling a | .openVote a |
    .announce a | .seekConsent a | .closeConsent a | .report a .. | .resumeDue a _ |
    .resumeRecess a => s.presides a = true
  | .openMeeting a => (s.presides a || s.chairEmpty && s.isPresent a) = true
  | .attendance a .. => (s.presides a || s.chairEmpty && s.isMember a) = true
  | .nextMeeting a .. => s.isMember a = true
  | .requestFloor a | .speak a | .yieldFloor a | .propose a _ | .second a |
    .withdraw a | .pointOfOrder a .. | .object a | .preside a _ => s.isPresent a = true
  | .vote a _ => s.canVote a = true
  | .unsupported _ => True

/-- Advancing the clock changes no one's role. -/
theorem Procedure.authorized_advance {rules : Rules} {s : AssemblyState D} {now : Instant}
    {command : Command D} (h : Authorized (Procedure.advance rules s now) command) :
    Authorized s command := by
  cases command <;> exact h

/-- A program that is in order has checked the role of its actor. The proof reads the first
premises of each procedure off its rule program. -/
theorem Procedure.authorized_of_derives {rules : Rules} {s : AssemblyState D}
    {command : Command D} {result : Procedure.Result D}
    (h : (Procedure.dispatch rules s command).Derives result) : Authorized s command := by
  cases command <;>
    first
    | exact trivial
    | exact ((RuleProgram.derives_rule_bind _ _ _ _).mp h).1
    | exact ((RuleProgram.derives_ensure_bind _ _ _ _).mp h).1
    | exact ((RuleProgram.derives_rule_bind _ _ _ _).mp
        ((RuleProgram.derives_ensure_bind _ _ _ _).mp h).2).1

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

/-- Event contracts checked independently of the procedural rule program. -/
def EventSafe (rules : Rules) (s : AssemblyState D) : Event → Prop
  | .decided id adopted tally =>
    (adopted = true → DecisionAuthorized rules s id) ∧
    (s.phase = .voting → CountedDecision rules s id adopted tally)
  | .consentGranted id => DecisionAuthorized rules s id
  | .voteCast _ member _ => s.canVote member = true
  | .recognized member => s.isPresent member = true
  | _ => True

instance (rules : Rules) (s : AssemblyState D) (event : Event) :
    Decidable (EventSafe rules s event) := by
  cases event <;> unfold EventSafe <;> infer_instance

/-- Every event emitted by a transaction satisfies its independent contract. -/
def EventsSafe (rules : Rules) (s : AssemblyState D) (events : List Event) : Prop :=
  ∀ e ∈ events, EventSafe rules s e

instance (rules : Rules) (s : AssemblyState D) (events : List Event) :
    Decidable (EventsSafe rules s events) := inferInstanceAs (Decidable (∀ e ∈ events, _))

/-- Inference semantics: the rule program derives a candidate and its contracts hold. -/
inductive LegalStep (rules : Rules) (s : AssemblyState D) (input : Input D) :
    AssemblyState D → List Event → Prop where
  | derive (valid : s.WellFormed) {candidate : AssemblyState D} {events : List Event}
      (derivation : (Procedure.procedure rules s input).Derives (candidate, events))
      (preserves : candidate.WellFormed) (safe : EventsSafe rules s events) :
      LegalStep rules s input { candidate with revision := s.revision + 1 } events

/-- Check an input atomically. An invalid input produces neither state nor events. -/
def step (rules : Rules) (s : AssemblyState D) (input : Input D) :
    Except Rejection (AssemblyState D × List Event) :=
  if !decide s.WellFormed then .error (.impossible .invalidState)
  else match (Procedure.procedure rules s input).evaluate with
  | .error rejection => .error rejection
  | .ok (candidate, events) =>
    if decide (candidate.WellFormed ∧ EventsSafe rules s events) then
      .ok ({ candidate with revision := s.revision + 1 }, events)
    else .error (.impossible .invalidState)

/-- Every rule of order the input breaches in this state, in the order its procedure checks
them. `step` reports only the first of them. -/
def breaches (rules : Rules) (s : AssemblyState D) (input : Input D) : List RuleCode :=
  (Procedure.procedure rules s input).diagnose

theorem step_sound (rules : Rules) (s next : AssemblyState D) (input : Input D)
    (events : List Event) (h : step rules s input = .ok (next, events)) :
    LegalStep rules s input next events := by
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
        have checks : candidate.WellFormed ∧ EventsSafe rules s es := by simpa using hc
        cases h
        exact .derive valid ((RuleProgram.evaluate_eq_ok_iff _ _).mp he) checks.1 checks.2
      next hc => contradiction

theorem step_complete (rules : Rules) (s next : AssemblyState D) (input : Input D)
    (events : List Event) (h : LegalStep rules s input next events) :
    step rules s input = .ok (next, events) := by
  cases h with
  | derive valid derivation preserves safe =>
    simp [step, valid, (RuleProgram.evaluate_eq_ok_iff _ _).mpr derivation, preserves, safe]

theorem step_iff (rules : Rules) (s next : AssemblyState D) (input : Input D)
    (events : List Event) :
    step rules s input = .ok (next, events) ↔ LegalStep rules s input next events :=
  ⟨step_sound rules s next input events, step_complete rules s next input events⟩

theorem LegalStep.authorized {rules : Rules} {s next : AssemblyState D}
    {input : Input D} {events : List Event}
    (h : LegalStep rules s input next events) : Authorized s input.command := by
  cases h with
  | derive _ derivation _ _ =>
    exact Procedure.authorized_advance (Procedure.authorized_of_derives
      ((RuleProgram.derives_ensure_bind _ _ _ _).mp derivation).2)

theorem LegalStep.wellFormed {rules : Rules} {s next : AssemblyState D}
    {input : Input D} {events : List Event}
    (h : LegalStep rules s input next events) : next.WellFormed := by
  cases h with
  | derive _ _ preserves _ => exact preserves

theorem LegalStep.eventsSafe {rules : Rules} {s next : AssemblyState D}
    {input : Input D} {events : List Event}
    (h : LegalStep rules s input next events) : EventsSafe rules s events := by
  cases h with | derive _ _ _ safe => exact safe

theorem LegalStep.deterministic {rules : Rules} {s next next' : AssemblyState D}
    {input : Input D} {events events' : List Event}
    (h : LegalStep rules s input next events) (h' : LegalStep rules s input next' events') :
    next = next' ∧ events = events' := by
  have he := (step_complete rules s next input events h).symm.trans
    (step_complete rules s next' input events' h')
  exact Prod.mk.inj (Except.ok.inj he)

theorem LegalStep.revision {rules : Rules} {s next : AssemblyState D}
    {input : Input D} {events : List Event}
    (h : LegalStep rules s input next events) : next.revision = s.revision + 1 := by
  cases h
  rfl

theorem LegalStep.substantiveDecision_quorum {rules : Rules} {s next : AssemblyState D}
    {input : Input D} {events : List Event} {id : QuestionId} {tally : Tally}
    (h : LegalStep rules s input next events)
    (he : Event.decided id true tally ∈ events)
    (ordinary : ∀ q ∈ s.pending, q.id = id → Procedure.allowsNoQuorum q.motion = false) :
    s.hasQuorum rules = true := by
  have safe := h.eventsSafe _ he
  obtain ⟨q, hq, hid, hquorum⟩ := safe.1 rfl
  rcases hquorum with emergency | quorum
  · simp [ordinary q hq hid] at emergency
  · exact quorum

theorem LegalStep.countedDecision {rules : Rules} {s next : AssemblyState D}
    {input : Input D} {events : List Event} {id : QuestionId} {tally : Tally}
    {adopted : Bool} (h : LegalStep rules s input next events)
    (voting : s.phase = .voting) (he : Event.decided id adopted tally ∈ events) :
    CountedDecision rules s id adopted tally := (h.eventsSafe _ he).2 voting

/-- Construct a validated empty session with its regular presiding officer in the chair.
Membership changes require a new configuration. -/
def initializeAssembly (D : MotionDomain) (rules : Rules) (members : List Member)
    (chair : MemberId) (calendar : Calendar) (now : Instant)
    (committees : List Committee := []) : Except Impossible (AssemblyState D) :=
  let s : AssemblyState D := { members, officer := chair, calendar, now, committees }
  if decide s.WellFormed && rules.quorum > 0 && rules.speechesPerQuestion > 0 &&
      rules.speechSeconds > 0 && decide (committees.map (·.id)).Nodup then .ok s
  else .error .invalidConfiguration

end Parliament
