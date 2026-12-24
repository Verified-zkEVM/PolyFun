# Architecture and implementation plan

The implementation follows five layers: executable content operations, parliamentary
state, procedural premises, certified transaction boundaries, and PolyFun interaction.
The first release is implemented; the coverage ledger identifies deliberate limits.

## Data and identity

`Foundation` separates membership rights, presence, quorum, exact integer vote
thresholds, and civil dates. Quorum is supplied by the organization's governing
rules. The chair is an externally authenticated role; the model permits a presiding
officer outside the voting membership. Present members may have distinct voting and
quorum rights. Membership itself is fixed during a configured run.

A journal writes members, questions, committees and requests for a ruling as numbers.
`Ids` gives each number the kind of thing it names. `Id kind` is a different type for each
kind, so a procedure cannot take the number of a question for the number of a member. A
numeral takes the kind that its position expects.

A roster entry and a committee each carry the name that documents print. No rule reads a
name. `Directory` looks names up, and it prints a number that has no entry as a number.

The state keeps the regular presiding officer and the member who occupies the chair. They
are the same member until a `preside` command moves the chair. The occupant hands the chair
to a member who is present. The regular presiding officer resumes the chair. While the
occupant is absent, a member who is present calls the meeting to order, and any member on
the roster records attendance. The assembly then puts a member in the chair. A member who has
spoken on a pending question, or while a main question that is still pending was before the
assembly, does not take the chair. A command of the chair needs its occupant to be present.
At each new meeting the chair returns to the regular presiding officer.

`Content` supplies a `MotionDomain` adapter with partial primary and secondary edit
operations. `wordDomain` implements bounded insertion, deletion, and replacement of
word ranges. Secondary changes edit replacement wording or narrow a deletion.
Structural validity does not establish germaneness or acceptability of the resulting
meaning; those are interpretive inputs.

Questions have identities independent of their wording and an incrementing wording
version. Pending questions are innermost first. An amendment points to its parent by
identity. `ValidTargets` checks matching parent kinds and requires a main motion to
be the root of its series. Suspended bundles retain the entire series, origin
session/date, business class, and expiry information. Resolved question versions are
kept separately in the decision history.

Dates use Gregorian month lengths. The ordering key is not an elapsed-day count.
The quarter predicate compares absolute calendar months and permits the remainder
of the third following month.

An `Input` is a command together with an `Instant`, the date and time of day at which
the command is given. The environment supplies the time, and no command sets it. The
rule program of an input first requires a valid time that is no earlier than the last
recorded one. It then reads the command in the state that `Procedure.advance` gives.
Advancing the clock releases the floor of a speech whose time has run out. An
interruption pauses the saved speaker's clock, and a date change releases that saved
floor. A journal whose times run backwards does not replay.

## Specification and execution

A rule program is a free program over the interface `RuleSig`, of type
`PFunctor.FreeM RuleSig`. The interface has two kinds of position:

- `RuleOp.require code holds` checks a rule of order. It has one direction, so the
  program continues in the same way whether or not the rule holds.
- `RuleOp.reject reason` has no direction. The program stops there.

Procedure modules write the premises of each command with four instructions. `rule`
checks a `RuleCode`, which names a rule of order and cites RONR. `ensure` and `need`
stop with an `Impossible` reason when the command describes no act in the current
state, for example an amendment to a question that is not pending. `reject` stops
unconditionally. The [coverage ledger](coverage.md#rules-of-order-and-citations) lists
every rule code.

A reading of a rule program is a handler for `RuleSig`, or a fold over the program.
The program is the same under each one:

| Reading | Definition | At a rule that does not hold |
| --- | --- | --- |
| Strict | `RuleProgram.strict`, run by `evaluate` | Stops with `Rejection.breach` |
| Lenient | `RuleProgram.lenient policy`, run by `read` | Stops, or records the breach and continues, as the `Policy` says |
| Diagnosis | `RuleProgram.diagnose` | Records it. The result lists every breach before the program ends |
| Proposition | `FreeM.wpFold RuleProgram.inOrder` | Is false |

Every reading stops at an `Impossible` reason, because the program has no continuation
there. `RuleProgram.Derives` is the propositional reading at the postcondition "the
result is `a`". Three theorems relate the readings:

- `RuleProgram.evaluate_eq_ok_iff`: the strict reading returns `a` exactly when the
  program derives `a`.
- `RuleProgram.read_strict`: under the policy that enforces every rule, the lenient
  reading is the strict one and records nothing.
- `RuleProgram.read_eq_ok_nil_iff`: the lenient reading returns `a` with no recorded
  breach exactly when the strict reading returns `a`.

An assembly need not apply every rule of order. A small board dispenses with seconds, and
its chair moves, debates and votes (RONR 49:21). `Rules.notInForce` lists the rules that
an assembly does not apply, and `RuleCode.optional` says which rules can be listed. The
choice is not a fifth reading. It is a handler from rule programs to rule programs.
`RuleProgram.inForce applies` rewrites a check of a rule that is not in force into a
check of a rule that holds. `RuleProgram.restrict` substitutes it through the program
with `FreeM.liftM`. The result is a rule program, so each reading in the table applies to
it unchanged.

`Procedure.premises` is the program of an input under every rule, and
`Procedure.procedure` is its restriction to the rules that the assembly applies. Four
theorems describe the restriction:

- `RuleProgram.wpFold_inOrder_restrict`: the restricted program is in order exactly when
  the program is in order under `inOrderUnder applies`, which lets a rule fail when it is
  not in force. It is the library's `FreeM.wpFold_liftM`, and `inOrderUnder applies` is
  the pullback of `inOrder` along the handler.
- `RuleProgram.Derives.restrict_mono`: an assembly that applies fewer rules accepts every
  program that a stricter one accepts.
- `Procedure.procedure_of_notInForce_eq_nil`: an assembly that lists no rule reads the
  premises themselves.
- `applies_of_mem_flags`: no step is flagged for a rule that the assembly does not apply.

`restrict_mono` is about one program. A procedure can also read the rules in force when
it computes a premise, and then the steps of two assemblies are not ordered. The right to
debate is the example. A member who has used the allowed speeches is no longer entitled
to debate, so the chair may put the question while that member seeks the floor. Without
a limit on speeches the member is still entitled, and the question is not put. The
scenario `Relaxed.unlimitedDebate` has a state in which the assembly with the limit opens
the vote and the assembly without it rejects the same command.

An input chooses its reading. `step` reads an input strictly unless the input sets
`override`. It reads an overriding input under `Policy.audit`, so a rule of order that
does not hold is recorded and the reading continues. The recorded rules are the `flags`
of the input. A meeting does not always keep its rules, and the secretary records what
happened. A motion may be stated without a second, or a vote taken without a quorum. No
reading passes an `Impossible` reason, so an override never records an act
that the model cannot describe.

`RecordedStep` additionally requires source integrity, candidate integrity, and independent
event contracts. `step` checks those requirements and increments the revision on
success. It exposes no intermediate replacement state or partial events on failure.
Its correspondence theorem is:

```lean
step rules s input = .ok (next, events) ↔ RecordedStep rules s input next events
```

Four theorems say what an override changes:

- `flags_eq_nil_of_override_eq_false`: an input that does not override the rules has no
  flags.
- `RecordedStep.strict`: a step with no flags is also the step of the same input without
  the override.
- `RecordedStep.override`: overriding the rules does not change a step that is in order.
- `History.replays_strict`: a history with no flags replays under the strict reading of
  every input.

The independent contracts include unique live question identities, valid amendment
parents, unique voters, presence of recognized members, quorum authorization for
substantive adopted decisions, and exact agreement of a counted decision with its
source poll and prescribed outcome. A count that the chair announces has no more votes
than there are voting members present, and it prescribes the announced result
(`RecordedStep.reportedCount`). A result that the chair declares with no count is the
chair's judgment, and the model takes it as an input. Two contracts restate a rule of order: an adopted
decision needs a quorum, and a voter is eligible. Each holds unless its rule is among
the flags of the step. The structural contracts always hold. An override that would
break one is rejected with `invalidState`, for example a place in the queue for the
floor for a member who is not present.

Each procedure first checks the role of its actor: the occupant of the chair, a member
recorded as present, a member entitled to vote, or a member on the roster. `step` has no
separate authorization check. `RecordedStep.authorized` proves that every recorded step
with no flags satisfies `Authorized`, by reading the first premises of each procedure off
its rule program.

`History.flags` lists every breach that a journal records, with the revision and the time
of its step. The flags are not events, and the minutes do not contain them. The terminal
application runs `diagnose` on a rejected command, so its notice names every rule the
command breaches.

The preservation theorems establish that *accepted* transitions preserve these
contracts. The checker explicitly validates the postcondition; this release does not
prove that every raw procedural candidate automatically satisfies it. A procedure
bug may consequently reject a command with `invalidState` without compromising the
accepted-transition theorem. Scenario coverage exercises intended successful cases.

## Interpretive interaction

An outstanding `JudgmentRequest` captures proposed wording, current question
versions, suspended questions, and prior decisions. The handler returns a `Ruling`
with an answer and explanation. `answerInput` invokes that handler and feeds its
request-indexed reply through `checkInput`. Both approving and rejecting handlers
are valid; no theorem asserts the semantic truth of either answer.

A motion that needs interpretation opens a request when it is made. The chair answers it
in one of two ways. Stating the question admits the motion: `stateQuestion` closes the
request, and the record has no ruling. `answerJudgment` records a ruling, with its reason
and its appeal. The chair rules when the motion is out of order, and may rule that a
motion is in order. A point of order always ends in a ruling.

Request identity and issuance revision are echoed by the reply. Live question
identities and versions must still match. Attendance updates and seconding do not
invalidate the request merely by advancing the overall transaction revision.

A ruling remains pending until `continueAfterRuling`, or an appeal is proposed,
seconded, stated, and resolved. On appeal, affirmative votes sustain the chair;
a tie sustains. Original proposals and interrupted floor/poll state are restored
when the interpretive interruption finishes. Remedies change future execution;
past decisions are not silently rewritten. Unsupported nested review and suspension
of an active appeal are rejected explicitly.

The host controls the real-world opportunity to respond before issuing
`continueAfterRuling`, `announce`, or `closeConsent`. The engine neither schedules
people nor assumes that elapsed wall-clock time constitutes consent.

## PolyFun and replay

`JudgmentSig` exposes requests and request-indexed replies as a `PFunctor`.
`MeetingP` is an `IPFunctor.Endo` over assembly states. It has one await-input shape
at each state; a direction is an `EnabledInput`, carrying a time, a raw command, result,
events, and `RecordedStep` certificate. `checkInput` constructs this certificate from
successful runtime validation.

`Script` is `IPFunctor.IFreeM (MeetingP D rules) X s`, with a result family that may
depend on the final state. `Script.interpret` uses PolyFun's actual `mapM` fold into
an arbitrary monad. `meetingSystem` uses the sigma polynomial of the same interface
as a `PFunctor.DynSystem`. Its update is definitionally the polynomial source map.
The system is ongoing; no free-monad termination proof is used to assert meeting
termination or fairness.

`MeetingPath` records finite selected directions. Both directions of its
correspondence with `RecordedTrace` are proved. `ScriptRun` records a finite execution
of an indexed script and proves that it replays. Arbitrary certified handlers
preserve step safety but need not make progress or eventually adjourn.

`replay` processes raw inputs in order. Its failure value contains the failing
index and input, rejection reason, previous state, accepted prefix, and that
prefix's events. `replay_error_prefix` proves that the retained prefix itself
replays successfully and that the reported input fails at the retained state.
It also proves agreement of the index with the accepted prefix length.

## Validation and extension

The test suite combines kernel-checked concrete arithmetic/calendar/edit facts,
replay-checked meeting scenarios, error-boundary tests, external judgment handlers,
an actual PolyFun interpreter, and a separate consumer package using ordinary public
imports. `./scripts/validate.sh --axioms` also runs PolyFun's kernel-level axiom sweep
over all `Parliament` modules, and the umbrella coverage check prevents unaudited
production files from being omitted. CI invokes the same wrapper.

To extend the model:

1. Add explicit parameters, rule codes and `Impossible` reasons. Extend the coverage ledger
   with the source section and the citation of each new rule code.
2. Write procedural premises and effects, retaining contextual judgments as inputs. Use
   `rule` only where the rest of the program still makes sense when the rule does not hold.
3. Extend independent contracts when the new operation introduces a new invariant.
4. Add successful and rejecting interaction scenarios, including replay and interruptions.
5. Export the module, document its API, and run the complete validation wrapper.

Natural follow-up increments are procedural-parameter amendments, same-day timed
orders, nested and undebatable appeal refinements, richer recognition preferences,
special orders, and reconsideration. They require new specification work and should
not be treated as aliases for existing commands.

## Implemented IO application layer

The [runtime and minutes specification](runtime.md) describes the new execution layer.
It adds a certified `History`/`Journal`, contextual `MinuteEntry` values, ordered
`Records`/`RecordsHistory` judgments, typed draft and payload certificates, a resumable
PolyFun driver, explicit application phases, and real/in-memory effect handlers.

This layer preserves the underlying parliamentary rules. It reconstructs all derived
state from the stored configuration and inputs, checks publication bytes by readback,
and keeps filesystem success separate from the pure proof that the requested payload
is the canonical rendering of a certified history.
