# Coverage and boundaries

This is an executable RONR-inspired subset for an ordinary formal assembly. Section
references below locate the research basis in RONR, 12th edition; they are not claims
that every exception in a section is implemented. Governing rules take precedence
through explicit configuration or a future extension, not through an invisible oracle.
Where the text admits two readings, the [ledger of tensions](tensions.md) gives both and
says which one the model takes.

| Area | Implemented behavior | Boundary / source sections |
| --- | --- | --- |
| Membership | Fixed roster of named members; separate voting and quorum rights; presence updates; chair authorization | Host authenticates identities and supplies quorum; §§3, 40, 44 |
| The chair | A regular presiding officer; the occupant hands the chair over or the officer resumes it; a member opens the meeting and the assembly fills the chair while the occupant is absent; the minutes name who opened the meeting and who took the chair | No vice-presidents and no order among substitutes; the election of a chairman pro tem is recorded as its result, without a vote; §§43, 47 |
| Main motion | Recognition, proposal, distinct second, chair statement, decision. The chair admits a motion by stating it, or rules on it | Semantic admissibility and renewal supplied by handler; §4 |
| Amendments | Word insertion/deletion/replacement; primary and secondary targets; checked edits; versioned parent updates | No third degree; no procedural-parameter amendments, filling blanks, or separate substitute/perfection workflow; §12 |
| Debate | Explicit floor requests and recognition; daily per-question speech count; timed speeches; saved interrupted floor | Default two speeches and 600 seconds; chair speaks only on an appeal; preference among competing recognition claims remains with the host; §§42–43 |
| Previous Question | Two-thirds threshold; specified contiguous scope; closes debate and prevents word amendment in scope | No separate limit/extend-debate motion; §16 |
| Recorded voting | Latest choice per member; changes before announcement; explicit abstention; exact majority/two-thirds arithmetic | Nonsecret binary votes only; no elections or ballot secrecy; the minutes give the numbers and not the names; §§4, 44–45 |
| Announced voting | The chair declares the result of a vote that was not counted, or announces a count by the number on each side; the count prescribes the result and fits the voting members present | The record holds the final announcement. A demand for a division is not an input: the secretary enters the result of the retaken vote. A count does not show how the chair voted, so `chair-vote` is not checked against it; §§4, 44–45 |
| Chair voting | Nonabstaining vote accepted at announcement only when it changes the result | Ordinary formal-assembly profile; no small-board profile; §44 |
| Unanimous consent | Chair opens an objection window; any present member can object; unopposed close adopts | Host supplies a real opportunity to object; already-stated modeled questions only; §4 |
| Quorum | Checked at proposal, statement, opening and closing decisions; recess/adjourn exceptions | No retrospective invalidation of completed business; §40 |
| Withdrawal | Maker withdraws before statement; afterward an unseconded request requires assembly approval | Main motions and word amendments; §33 |
| Points of order | Save interrupted proposal/floor/poll; external ruling; prospective remedies | One outstanding review; no nested points during appeal, retroactive correction, or disciplinary system; §23 |
| Appeals | Explicit appeal window, second, special speech count, vote on sustaining ruling, tie sustains | Context supplies debate flag; detailed unappealability/timing exceptions are not fully enumerated; §24 |
| Referral/report | Registered, named committee; whole pending series retained; report restores attachments | Chair records delivery; no internal committee protocol, new report text, or committee instructions; §13 |
| Postpone definitely | Future valid civil date within the modeled next-session/quarter limits; due-item restoration | Date granularity only; no same-day timed postponement, special orders, or parameter amendment; §14 |
| Lay on table | Urgency ruling, ranked adoption, whole-series suspension, expiry | No use as an unchecked debate-closing shortcut; §17 |
| Take from table | Majority vote, idle business, available bundle, restoration of adhering motions | No nested suspension of an active appeal; §34 |
| Business order | Reports, unfinished business, new business; due general orders block fresh main motions | Opening formalities, officer reports, special orders, and customized agendas deferred; §41 |
| Sessions | Recess to a stated time and resumption; adjournment by motion or by the chair's declaration; meeting/session identifiers; unfinished and suspended carryover, with the quarterly interval measured from the date of adjournment | Explicit regular-session calendar and continuing-membership flag; a new session opens only on its scheduled date; §§8–9, 20–21 |
| Records | Certified command history, contextual draft entries, exact wording versions, notes that the secretary enters, canonical JSON/Markdown, replay verification; the chair's declaration that the minutes of an earlier meeting are approved, as read or with a correction given in words (41:9–12) | The text of a correction is recorded and is not applied to the minutes; a change to approved minutes (48:15), approval by a committee, and full editorial RONR compliance remain outside the model; §48 |

An act that breaches a rule of order can be recorded with an override. Every rule code
in the table below can be overridden, and the audit lists each recorded breach. An
override does not record an act that the model cannot describe. An `Impossible` reason
always rejects, and so does a result that would break a structural contract of the
state. The audit names the rule and its citation, and says what can still be done about
the breach ([runtime](runtime.md#terminal-and-wire-input)).

Unsupported interactions return a specific rejection or `Impossible.unsupported`.
`Command.unsupported name` lets a host represent an unimplemented operation without
silently accepting it. Reconsideration, rescission, postpone indefinitely, suspension
of rules, elections, disciplinary proceedings, and committee/small-board procedure
are outside this release.

Interpretive replies may be wrong, biased, or inconsistent. The safety theorems
still concern procedural handling of those replies; no semantic-correctness theorem
is asserted. The host also supplies fair recognition, genuine response windows,
authentication, an accurate clock, and the validity of organizational rule overrides.

## Rules of order and citations

A procedure checks a rule of order with `RuleProgram.rule` and a `RuleCode`. The table
gives each code's name, the rule as this model states it, and the paragraphs of RONR
(12th ed.) on which it rests. The last column says where the modeled rule is wider or
narrower than the cited text.

| Code | Rule as modeled | RONR | Where the model differs |
| --- | --- | --- | --- |
| `presiding-officer` | Only the presiding officer does this | 47:7 | The occupant of the chair must be recorded as present. While the occupant is absent, a member who is present opens the meeting and any member on the roster records attendance |
| `chair-succession` | The chair passes from its occupant, to the regular presiding officer, or by the assembly when its occupant is absent | 47:11 | Vice-presidents are not modeled, so the order in which substitutes are entitled to the chair is not checked. The chair returns to the regular presiding officer at each new meeting, also where an elected chairman pro tem would serve through the session. The entrance of the regular presiding officer does not move the chair by itself |
| `chair-debated` | A member who has spoken on a pending question does not take the chair until it is disposed of | 43:29 | Applied to every change of the chair. A question that is laid on the table or postponed counts as disposed of until it is taken up again |
| `member-present` | Only a member recorded as present takes part | 1:4 | Presence is the recorded attendance |
| `quorum` | Business needs a quorum | 40:6 | Recess and adjourn are the only modeled exceptions. 40:7 allows more |
| `floor-required` | A member needs the floor to speak or to make a motion | 42:2 | |
| `floor-occupied` | A member who has the floor is not interrupted | 42:18 | Of the interruptions that 42:18 allows, only a point of order is modeled |
| `chair-impartial` | The presiding officer does not debate or make motions while presiding | 43:29 | 43:29 is about debate. The official FAQ 1 applies the same impartiality to making motions, and the model also applies it to seconding. The chair speaks on an appeal. The small-board rules of 49:21 are not modeled |
| `second-required` | A motion needs a second before the chair states it | 4:9-14 | Checked when the chair states the question. 4:13, which makes a missing second immaterial once debate has begun, has no modeled case |
| `order-of-business` | Business comes up in its class, and business that is due comes first | 41:5 | Three classes: reports, unfinished business, new business |
| `precedence` | A motion must outrank the immediately pending question | 5:8-13 | One rank per motion kind. 6:6(3) states the rule for subsidiary motions |
| `undebatable` | The immediately pending question is not debatable | 43:35-40 | |
| `debate-closed` | The previous question, once ordered, stops debate, amendment and lower-ranking motions | 16:2 | The lower-ranking motions modeled are refer and postpone |
| `speech-limit` | A member has a limited number of speeches on a question each day | 43:12 | `Rules.speechesPerQuestion` sets the number. The default is two |
| `right-to-debate` | The question is not put while a member entitled to debate seeks the floor | 4:32 | |
| `chair-vote` | The presiding officer votes only when the vote changes the result | 44:12 | No ballot votes |
| `voter-eligible` | Only voting members who are present vote | 45:56 | |
| `postpone-limit` | A question is postponed no later than the next regular session | 14:6 | The model also requires the date to fall within a quarterly interval and the membership to continue |
| `postponed-not-due` | A postponed question is not taken up before its time | 14:13 | The two-thirds vote that 14:13 allows is not modeled |
| `further-business` | The chair declares the meeting adjourned without a motion only when no business is pending and no member seeks the floor | 21:15 | The chair's question whether there is further business is not a separate step. A pending question, a motion that awaits its statement, an open question of order, and a member who holds or seeks the floor each count as further business. The declaration needs no quorum |

The paragraph numbers follow the 12th edition. This repository holds no text of RONR.

An assembly can take seven of these rules out of force by listing them in
`Rules.notInForce`. RONR 49:21 relaxes four of them for a small board: `second-required`,
`speech-limit`, `chair-impartial` and `chair-vote`. The other three, `floor-required`,
`floor-occupied` and `right-to-debate`, are about recognition. RONR does not dispense with
recognition, but a record that does not track who has the floor cannot check them. The
remaining rules are always in force, and a configuration that lists one of them is
refused. The other provisions of 49:21, informal discussion with no motion pending and a
vote with no motion, are not modeled.

## Regression map

`ParliamentTest.Boundaries` checks threshold edges, zero-vote outcomes, quarter/month
boundaries, leap years, valid edits, and the exposed public API. `Readings` runs one rule
program under the strict reading, under two policies, and with a rule out of force, and
proves a property of a procedure from its propositional reading. `Relaxed` adds three
journals of assemblies that do not apply every rule, and `Voting` four journals of votes
that the chair announces. `Scenarios` covers
18 complete meeting journals. `Irregular` adds five journals of meetings that breach a rule.
`Edges` adds fourteen meeting journals plus PolyFun-fold,
external-handler, replay-error, and invalid-configuration checks. Every successful
scenario replays its accepted command journal and compares the entire final state
and ordered event log.

The separate `test/ParliamentConsumer` Lake package imports the public
`Examples.Parliament` umbrella from this PolyFun checkout. Sharing downloaded
dependencies is a test optimization; the package still checks ordinary imports
across a Lake package boundary.

## Executable IO and draft minutes

The terminal application covers the same word-domain procedure commands as the library.
It uses a reusable PolyFun `DynComputation` driver with Lean IO handlers, plus the same
machine under an in-memory backend. See [runtime guarantees](runtime.md).

Draft records distinguish counted decisions, unanimous consent, lack of a second,
post-statement withdrawals, rulings/appeals, dispositions, restoration/expiry, and
meeting boundaries. Proposed wording and a rejected command are not themselves
completed actions. A pre-statement withdrawal is omitted. Subsidiary decisions and
their resulting business effects may both appear; they are distinct sourced facts,
not two votes on the main motion. Unresolved wording is displayed separately.

The ordered recordability relation formalizes this explicit editorial policy. It
is not a new proof that every exception in RONR §48 has been implemented. The
bare-event `minutes` filter serves a separate event-summary API; certified drafts
use the contextual policy.

`ParliamentTest.Application` writes and reads back the shorthand for every input of the
44 meeting scenarios. It enters lines with implied steps, and checks that a refused line
enters nothing and that an override is stored only on the step that breaches a rule. It
takes steps back, and checks that the journal returns to what it was, keeps the steps,
and sets aside a draft of a revision that was taken back. In every scenario it reads
and enters a line for each verb that `?` lists. It runs all of the scenarios
through the actual persistence/publication machine and compares complete states, events,
reconstructed entries, and output payloads. It also tests rejected inputs, ambiguous write failures, publication/readback
failures, chunk resumption, exact amended wording, and tampering.
`PolyFunTest/Examples/Parliament/RandomWalk.lean` walks the rules at random from fixed
seeds. At each step it enters one of the lines that are in order. It checks four things: no
breach is recorded, the inputs replay to the same state, every recorded command has a line
of the shorthand that reads back, and the minutes render. Twelve walks
enter 1800 lines and 45 of the 48 verbs.
`scripts/test-parliament-cli.py` runs the two transcripts of the garden club and compares
the journal, both minutes files and the audit with the fixture, byte for byte. It also
exercises the compiled executable against real
temporary files, including guided commands, live judgments, EOF, recovery, immutable
exports, and locks.
