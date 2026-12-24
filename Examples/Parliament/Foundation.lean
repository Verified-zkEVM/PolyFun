/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament.Codes
public import Examples.Parliament.Ids
public import Mathlib.Data.List.Basic

/-!
# Membership, calendar dates, and exact voting arithmetic

Dates and times are supplied by the environment. A quarterly interval uses calendar months,
not a fixed number of days. Abstention is represented separately from a cast vote.
-/

@[expose] public section

namespace Parliament

/-- A civil date. `Date.Valid` is checked at the input boundary. -/
structure Date where
  /-- Gregorian calendar year. -/
  year : Nat
  /-- Calendar month, from one to twelve when valid. -/
  month : Nat
  /-- Day of the month, starting at one. -/
  day : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Date

/-- The Gregorian leap-year rule, including century exceptions. -/
def leapYear (year : Nat) : Bool :=
  year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)

/-- Length of the selected Gregorian month. -/
def daysInMonth (date : Date) : Nat :=
  if date.month == 2 then if leapYear date.year then 29 else 28
  else if [4, 6, 9, 11].contains date.month then 30 else 31

/-- The month and day are within their Gregorian ranges. -/
def Valid (date : Date) : Prop :=
  1 ≤ date.month ∧ date.month ≤ 12 ∧ 1 ≤ date.day ∧ date.day ≤ date.daysInMonth

instance (date : Date) : Decidable date.Valid := inferInstanceAs (Decidable (_ ∧ _))

/-- Absolute month index used for calendar-quarter comparisons. -/
def monthIndex (date : Date) : Nat := date.year * 12 + (date.month - 1)

/-- Order-preserving date key; differences are not elapsed days. -/
def ordinal (date : Date) : Nat := date.monthIndex * 32 + date.day

/-- The later date is no later than the end of the third following month. -/
def withinQuarter (earlier later : Date) : Bool :=
  earlier.ordinal ≤ later.ordinal && later.monthIndex ≤ earlier.monthIndex + 3

theorem withinQuarter_month_bound (earlier later : Date)
    (h : withinQuarter earlier later = true) :
    later.monthIndex ≤ earlier.monthIndex + 3 := by
  have h' : earlier.ordinal ≤ later.ordinal ∧
      later.monthIndex ≤ earlier.monthIndex + 3 := by simpa [withinQuarter] using h
  exact h'.2

/-- Write a number with at least two digits. -/
def twoDigits (n : Nat) : String := if n < 10 then s!"0{n}" else toString n

/-- The date as `YYYY-MM-DD`. -/
def iso (date : Date) : String := s!"{date.year}-{twoDigits date.month}-{twoDigits date.day}"

/-- Read a date written as `YYYY-MM-DD`. The result is not checked for validity. -/
def ofIso? (text : String) : Option Date :=
  match text.splitOn "-" with
  | [year, month, day] => do pure ⟨← year.toNat?, ← month.toNat?, ← day.toNat?⟩
  | _ => none

end Date

/-- A civil date and a time of day. The environment supplies one with every input. -/
structure Instant where
  /-- The civil date. -/
  date : Date
  /-- Seconds since midnight, fewer than 86400 when valid. -/
  second : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace Instant

/-- The date is valid and the time of day lies within the day. -/
def Valid (instant : Instant) : Prop := instant.date.Valid ∧ instant.second < 86400

instance (instant : Instant) : Decidable instant.Valid := inferInstanceAs (Decidable (_ ∧ _))

/-- Order-preserving key on valid instants; differences are not elapsed seconds. -/
def ordinal (instant : Instant) : Nat := instant.date.ordinal * 86400 + instant.second

instance : LE Instant := ⟨fun a b => a.ordinal ≤ b.ordinal⟩
instance : LT Instant := ⟨fun a b => a.ordinal < b.ordinal⟩
instance (a b : Instant) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.ordinal ≤ b.ordinal))
instance (a b : Instant) : Decidable (a < b) := inferInstanceAs (Decidable (a.ordinal < b.ordinal))

/-- The time of day as `HH:MM`, or as `HH:MM:SS` when the seconds are not zero. -/
def clock (instant : Instant) : String :=
  let minutes := s!"{Date.twoDigits (instant.second / 3600)}:" ++
    Date.twoDigits (instant.second % 3600 / 60)
  if instant.second % 60 == 0 then minutes else s!"{minutes}:{Date.twoDigits (instant.second % 60)}"

/-- The instant as `YYYY-MM-DDTHH:MM:SS`. -/
def iso (instant : Instant) : String :=
  s!"{instant.date.iso}T{Date.twoDigits (instant.second / 3600)}:" ++
    s!"{Date.twoDigits (instant.second % 3600 / 60)}:{Date.twoDigits (instant.second % 60)}"

/-- Read an instant written as `YYYY-MM-DDTHH:MM` or `YYYY-MM-DDTHH:MM:SS`. The date is not
checked for validity. -/
def ofIso? (text : String) : Option Instant :=
  match text.splitOn "T" with
  | [date, time] => do
    let date ← Date.ofIso? date
    let (hour, minute, second) ← match time.splitOn ":" with
      | [hour, minute] => pure (← hour.toNat?, ← minute.toNat?, 0)
      | [hour, minute, second] => pure (← hour.toNat?, ← minute.toNat?, ← second.toNat?)
      | _ => none
    if hour < 24 && minute < 60 && second < 60 then
      pure ⟨date, hour * 3600 + minute * 60 + second⟩
    else none
  | _ => none

end Instant

/-- An individual choice; abstention contributes to neither side of a tally. -/
inductive Vote where
  | yes | no | abstain
  deriving DecidableEq, Repr, Inhabited

/-- Supported decision thresholds, including the appeal's tie-sustains rule. -/
inductive Threshold where
  | majority | twoThirds | sustainChair
  deriving DecidableEq, Repr, Inhabited

/-- The population against which a voting threshold is measured. -/
inductive Denominator where
  | cast | present | membership
  deriving DecidableEq, Repr, Inhabited

/-- A tally of valid, nonsecret votes. -/
structure Tally where
  /-- Number of affirmative votes. -/
  yes : Nat := 0
  /-- Number of negative votes. -/
  no : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace Tally

/-- Total affirmative and negative votes, excluding abstentions. -/
def cast (t : Tally) : Nat := t.yes + t.no

/-- Select cast votes, present voters, or the full voting membership. -/
def denominator (t : Tally) (basis : Denominator) (present membership : Nat) : Nat :=
  match basis with
  | .cast => t.cast
  | .present => present
  | .membership => membership

/-- A tie sustains an appealed ruling. Zero affirmative votes cannot adopt a motion. -/
def passes (t : Tally) (threshold : Threshold) (denom : Nat) : Bool :=
  match threshold with
  | .majority => 2 * t.yes > denom
  | .twoThirds => t.yes > 0 && 3 * t.yes ≥ 2 * denom
  | .sustainChair => t.yes ≥ t.no

theorem majority_iff (t : Tally) :
    t.passes .majority t.cast = true ↔ t.no < t.yes := by
  simp [passes, cast]
  omega

theorem twoThirds_iff (t : Tally) :
    t.passes .twoThirds t.cast = true ↔ 0 < t.yes ∧ 2 * t.no ≤ t.yes := by
  simp [passes, cast]
  omega

theorem abstentions_irrelevant (t : Tally) (threshold : Threshold) (p n p' n' : Nat) :
    t.passes threshold (t.denominator .cast p n) =
      t.passes threshold (t.denominator .cast p' n') := rfl

theorem tie_sustains (n : Nat) : (Tally.mk n n).passes .sustainChair (2 * n) = true := by
  simp [passes]

end Tally

/-- Overrides are explicit configuration, fixed during a session. -/
structure Rules where
  /-- Positive quorum size supplied by the governing rules. -/
  quorum : Nat
  /-- Denominator override for main motions; procedural thresholds stay fixed. -/
  ordinaryBasis : Denominator := .cast
  /-- Ordinary speech limit per person, question, and calendar day. -/
  speechesPerQuestion : Nat := 2
  /-- Maximum duration of an uninterrupted speech. -/
  speechSeconds : Nat := 600
  /-- Rules of order that this assembly does not apply. Only a rule that is
  `RuleCode.optional` can be listed. -/
  notInForce : List RuleCode := []
  /-- Human-readable source of this assembly's configured rules. -/
  provenance : String := "RONR 12th edition; quorum supplied by governing rules"
  deriving DecidableEq, Repr

/-- Whether the assembly applies a rule of order. A rule that is not optional always applies. -/
def Rules.applies (rules : Rules) (code : RuleCode) : Bool :=
  !(code.optional && rules.notInForce.contains code)

/-- A rule that is not optional applies in every assembly. -/
theorem Rules.applies_of_optional_eq_false (rules : Rules) {code : RuleCode}
    (required : code.optional = false) : rules.applies code = true := by
  simp [Rules.applies, required]

/-- An assembly that lists no rule applies every rule. -/
theorem Rules.applies_of_notInForce_eq_nil {rules : Rules} (none : rules.notInForce = [])
    (code : RuleCode) : rules.applies code = true := by
  simp [Rules.applies, none]

/-- Roster entries distinguish the right to vote from counting toward a quorum. -/
structure Member where
  /-- Stable roster identity. -/
  id : MemberId
  /-- The member's name as the minutes print it. No rule reads it. -/
  name : String
  /-- Whether this member has the right to vote. -/
  votes : Bool := true
  /-- Whether this member's presence contributes to quorum. -/
  countsForQuorum : Bool := true
  deriving DecidableEq, Repr

/-- A committee to which business can be referred. -/
structure Committee where
  /-- Stable identity of the committee. -/
  id : CommitteeId
  /-- The committee's name as the minutes print it. No rule reads it. -/
  name : String
  deriving DecidableEq, Repr

/-- The names that a document prints for the members and committees of an assembly. -/
structure Directory where
  /-- The roster, which names each member. -/
  members : List Member := []
  /-- The registered committees, which name themselves. -/
  committees : List Committee := []
  deriving DecidableEq, Repr

namespace Directory

/-- The name of a member. A number with no roster entry is printed as a number. -/
def memberName (directory : Directory) (id : MemberId) : String :=
  match directory.members.find? (fun m => m.id == id) with
  | some m => m.name
  | none => s!"member {id}"

/-- The name of a committee. A number with no registered committee is printed as a number. -/
def committeeName (directory : Directory) (id : CommitteeId) : String :=
  match directory.committees.find? (fun c => c.id == id) with
  | some c => c.name
  | none => s!"committee {id}"

end Directory

/-- The numbering and schedule of sessions. The clock supplies the date. -/
structure Calendar where
  /-- Monotone identifier of the current parliamentary session. -/
  session : Nat := 0
  /-- Monotone identifier of the current meeting. -/
  meeting : Nat := 0
  /-- Scheduled date of the next regular session. -/
  nextRegular : Date
  /-- Whether continuing membership permits ordinary carryover. -/
  termsContinue : Bool := true
  deriving DecidableEq, Repr

/-- The date of the next regular session is a valid date. -/
def Calendar.Valid (c : Calendar) : Prop := c.nextRegular.Valid

instance (c : Calendar) : Decidable c.Valid := inferInstanceAs (Decidable c.nextRegular.Valid)

end Parliament
