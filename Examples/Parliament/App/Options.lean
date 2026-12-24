/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament.App.Shorthand
public import Examples.Parliament.Routine

/-! # The lines that are in order now

The table of verbs says what each line of the shorthand takes. `Options.trials` reads the same
table a second way: it fills the parameters of a verb with words from the state, such as each
member and each question that is waiting. `Options.inOrder` keeps the verbs for which some such
line would be entered now, with the routine steps that it implies.

The answer is computed by entering each line in the journal and discarding the result. It
therefore agrees with what the terminal does with the line. The trials are a finite sample: a
verb that is not listed can still be in order with other parameters, such as another date. -/

@[expose] public section

namespace Parliament.App.Options

open Shorthand

/-- Words to try for one parameter of a verb. Each alternative is a list of words, and an
optional parameter has the empty list among its alternatives. -/
def samples (s : AssemblyState wordDomain) (now : Instant) (parameter : String) :
    List (List String) :=
  let members := s.members.map fun entry => [memberWord s.directory entry.id]
  let date := [s.calendar.nextRegular.iso]
  match parameter with
  | "MEMBER" | "MEMBER..." => members
  | "[MEMBER]" => [] :: members
  | "COMMITTEE" => s.committees.map fun entry => [committeeWord s.directory entry.id]
  | "QUESTION" =>
    ((s.pending ++ s.proposal.toList).map (·.id) ++ s.suspended.map (·.id)).map
      fun id => [toString id]
  | "PHRASE" =>
    -- A word of the main motion that occurs once names a place in it.
    match amendable s with
    | .ok (_, text) => ((text.filter fun word => text.count word == 1).take 1).map ([·])
    | .error _ => []
  | "after|before" => [["after"], ["before"]]
  | "[insert" | "WORDS]" => [[]]
  | "DATE" => [date]
  | "[DATE]" => [[], date]
  | "TIME" =>
    let later := now.second + 600
    [[({ now with second := if later < 86400 then later else now.second } : Instant).iso]]
  | "MEETING" =>
    ((List.range s.calendar.meeting).filter (!s.approvedMinutes.contains ·)).map
      fun meeting => [toString meeting]
  | "START" | "NO" => [["0"]]
  | "COUNT" | "YES" => [["1"]]
  | "REMEDY" => remedies.map fun entry => [entry.1]
  | "yes|no" => [["yes"], ["no"]]
  | _ => [["words"]]

/-- The lists of parameters to try for a verb: one choice of words for each parameter. -/
def trials (s : AssemblyState wordDomain) (now : Instant) (verb : Verb) : List (List String) :=
  (words verb.parameters).foldr
    (fun parameter rest => (samples s now parameter).flatMap fun choice =>
      rest.map (choice ++ ·))
    [[]]

/-- Whether a line of the verb with these parameters would be entered now. The line implies
its routine steps, as a line of the shorthand does. -/
def enters {rules : Rules} (journal : Journal wordDomain rules) (now : Instant) (verb : Verb)
    (parameters : List String) : Bool :=
  match verb.reading journal.state parameters with
  | .error _ => false
  | .ok command =>
    match journal.enter now false true [command] with
    | .ok _ => true
    | .error _ => false

/-- Whether the first parameter of a verb is the member who acts. -/
def actorFirst (verb : Verb) : Bool :=
  (words verb.parameters).head? == some "MEMBER" || verb.each

/-- A verb that is in order now. -/
structure Open where
  /-- The verb. -/
  verb : Verb
  /-- The members for whom a line of the verb would be entered, when its first parameter is
  the member who acts. -/
  members : List String

/-- The verbs for which some line of the trials would be entered now, in the order of the
table. -/
def inOrder {rules : Rules} (journal : Journal wordDomain rules) (now : Instant) : List Open :=
  verbs.filterMap fun verb =>
    match (trials journal.state now verb).filter (enters journal now verb) with
    | [] => none
    | accepted =>
      some ⟨verb, if actorFirst verb then (accepted.filterMap (·.head?)).eraseDups else []⟩

/-- A line of a verb would be entered exactly when its parameters read as a command and the
journal enters that command, with the routine steps that it implies. -/
theorem enters_eq_true_iff {rules : Rules} (journal : Journal wordDomain rules) (now : Instant)
    (verb : Verb) (parameters : List String) :
    enters journal now verb parameters = true ↔
      ∃ command entered, verb.reading journal.state parameters = .ok command ∧
        journal.enter now false true [command] = .ok entered := by
  unfold enters
  split
  · simp_all
  · split <;> simp_all

/-- A verb is listed only when some line of its trials would be entered now. -/
theorem exists_trial_of_mem_inOrder {rules : Rules} (journal : Journal wordDomain rules)
    (now : Instant) {entry : Open} (listed : entry ∈ inOrder journal now) :
    ∃ parameters ∈ trials journal.state now entry.verb,
      enters journal now entry.verb parameters = true := by
  obtain ⟨verb, -, made⟩ := List.mem_filterMap.mp listed
  split at made
  · cases made
  · next accepted nonempty =>
    cases made
    obtain ⟨parameters, found⟩ := List.exists_mem_of_ne_nil _
      (show (trials journal.state now verb).filter (enters journal now verb) ≠ [] from
        fun empty => nonempty (by rw [empty]))
    exact ⟨parameters, (List.mem_filter.mp found).1, (List.mem_filter.mp found).2⟩

/-- A verb of the table is listed when some line of its trials would be entered now. -/
theorem mem_inOrder_of_trial {rules : Rules} (journal : Journal wordDomain rules)
    (now : Instant) {verb : Verb} (known : verb ∈ verbs) {parameters : List String}
    (tried : parameters ∈ trials journal.state now verb)
    (entered : enters journal now verb parameters = true) :
    ∃ entry ∈ inOrder journal now, entry.verb = verb := by
  have found : parameters ∈ (trials journal.state now verb).filter (enters journal now verb) :=
    List.mem_filter.mpr ⟨tried, entered⟩
  generalize accepts : (trials journal.state now verb).filter (enters journal now verb) =
    accepted at found
  cases accepted with
  | nil => cases found
  | cons first rest =>
    exact ⟨⟨verb, _⟩, List.mem_filterMap.mpr ⟨verb, known, by rw [accepts]⟩, rfl⟩

/-- The usage of a verb: its name and its parameters. -/
def usage (verb : Verb) : String :=
  " ".intercalate ([verb.name, verb.parameters].filter (· != ""))

/-- The lines that are in order now, one verb to a line. A verb that a member enters names the
members for whom it is in order, or says that it is in order for every member. -/
def text {rules : Rules} (journal : Journal wordDomain rules) (now : Instant) : String :=
  let everyone := journal.state.members.length
  let row (entry : Open) : String :=
    let who := if entry.members.isEmpty then ""
      else if entry.members.length == everyone then ": every member"
      else ": " ++ ", ".intercalate entry.members
    s!"\n  {usage entry.verb}{who}"
  match inOrder journal now with
  | [] => "No line of the shorthand is in order now."
  | entries => "In order now:" ++ String.join (entries.map row) ++
      "\n`? LINE` says what a line would enter, or why it would be rejected."

end Parliament.App.Options
