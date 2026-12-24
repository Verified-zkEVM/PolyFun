# IO runtime and verified draft minutes

The executable uses the same PolyFun application machine in production and tests.
A real handler performs terminal and filesystem operations in Lean `IO`; a
`StateM Memory` handler supplies scripted answers and models storage failures.

The machine asks through `Effects config`, the sum of three interfaces
([Effects](../App/Effects.lean)):

| Interface | Requests | Handler in `IO` | Handler in `StateM Memory` |
|---|---|---|---|
| `ConsoleSig` | `read`, `judge`, `tell` | `consoleIO` | `consoleMemory` |
| `ClockSig` | the time | `clockIO` | `clockMemory` |
| `StoreSig config` | `persist`, `publish` | `storeIO` | `storeMemory` |

Each backend is the sum of its three handlers (`ioHandler`, `memoryHandler`). Every
answer is an `Except String`, so a backend reports a failure as an answer.

## The reusable driver

`PFunctor.DynSystem.DynComputation.unrollChunk` builds a finite `FreeM` interaction program from
any compatible `DynComputation`. `Chunk.done` carries a returned result;
`Chunk.paused` carries the exact residual state. `runChunk` interprets this program
through `PFunctor.Handler m p`. `runIO` repeatedly runs 128-interaction chunks.
It does not restart the machine at a chunk boundary or require a proof that the
meeting eventually terminates.

`unrollChunk_result` and `runChunk_result` show agreement with PolyFun's existing
bounded-run observation after forgetting the residual state. `unrollChunk_add`
and `runChunk_add` prove that resuming successive chunks agrees with the combined
budget. These equations apply to arbitrary compatible interfaces and lawful monads,
not just Parliament. They concern query sequencing; the backend remains responsible
for implementing the effect it was asked to perform.

## Certified history and document policy

`History rules initial final` contains accepted `EnabledInput` values. `Journal`
also retains a proof that initialization is structurally valid. Its accepted update
uses `meetingSystem.update`, and its history projects to `RecordedTrace` and to an
exactly replayable command/event sequence. Certificates are erased from wire data.

The contextual `recordAction` policy uses each accepted command and its source
state. Thus a `lackSecond` command produces a `notSeconded` entry rather than a
fictional zero-to-zero vote. Consent has its own `DecisionMethod`, without a tally.
An adopted amendment updates the main wording before the main decision is recorded.
The Markdown minutes word an amendment by the motion that it amends:

```markdown
At 19:20: Dev Anand moved to amend question 0 by striking out “library” and inserting “museum” (question 2). The motion was adopted by voice vote.
```

An insertion is placed by the word before it, and words at the end are added. The entry
of an amendment keeps the wording that it amended in `amends`, and the JSON minutes
print the field for such an entry.
A table/referral/postponement records a procedural decision and the resulting
suspension, without declaring the main motion adopted.

`Records` is an ordered inference relation: omit precisely an event with no
recordable contextual action, or retain its corresponding typed entry, then continue.
`RecordsHistory` composes those receipt-level derivations. The proofs establish
that all and only the actions selected by the explicit policy appear in order.
This is the authored editorial specification, not an independent formalization of
all RONR minutes rules.

`DraftMinutes journal meeting` contains exactly the entries for that meeting.
The executable's export contains the chronological entries for the complete journal.
This retains earlier meetings when the assembly continues. Current unresolved
questions are listed separately; the display does not invent their eventual outcome.
Metadata is explicitly supplied and has no claim of independent authenticity.

The two payloads serve different readers. The JSON minutes label each entry with its
meeting, session, date, time of day, revision, and event index. A program can trace an
entry to the input that produced it. The Markdown minutes are prose for people:

```markdown
## Meeting 0, 2026-01-15

The meeting was called to order at 19:00, Ada Lindqvist presiding.

At 19:12: Ben Okoro moved “fund the library” (question 0). The motion was adopted by
counted vote (2 yes, 0 no).

The meeting had not adjourned when this draft was made.

## Unresolved business

None.
```

`renderMeeting` writes a heading for each meeting and a paragraph for each entry, on one
line. A paragraph names the mover, quotes a main motion in the wording that was voted on,
and says how the vote was taken. An entry on a later date than the first of its meeting
prints the date with the time. The result of an appeal is stated in the paragraph for the
vote on it, and has no paragraph of its own. A meeting with no adjournment among its
entries ends with a line that says so.

`lower` preserves typed actions in presentation blocks. `Artifacts metadata journal`
carries JSON and Markdown strings plus equalities to their canonical renderings.
`History.entries_determined`, `draftMinutes_reconstruction`, and
`App.artifacts_reconstruction` establish that independently reconstructing the same
initial state and command history gives the same entries and requested payloads.
`verifyArtifacts` can certify observed strings after exact comparison. The CLI
performs the corresponding checks on raw UTF-8 bytes, avoiding newline normalization.

The Markdown renderer escapes syntax and control characters in the text that the
assembly supplied: names, wordings and reasons. It does not escape the text that it
writes itself. JSON retains the modeled word arrays exactly; readable wording joins
those words with spaces. The theorem concerns the specified renderer, not an external
Markdown viewer or a formally verified JSON-parser implementation. Codec round trips and
escaping are covered by execution tests.

## Application protocol and storage

The machine explicitly represents ready, reading the clock, judging, awaiting
persistence, publishing, notification, and final-return phases. Every line, and
every reply to a judgment request, becomes inputs only after the clock effect gives
their time. A clock that fails stops the application, and the line is not recorded.

An operator action gives the commands of one line. `Journal.enter` reads them in order at
that one time. It returns `Entered journal`, a journal with a proof that it extends the
committed one by recorded steps, or `Refused`, the step at which the line was refused.
A line is therefore entered whole or not at all, and it is persisted with one write. The
committed journal stays unchanged until the persistence response succeeds.
`prepare_preserves_committed`, `failed_persistence_preserves`,
`successful_persistence_installs` and `successful_persistence_extends` expose this
contract. `Journal.Extends.inputs` says that an extension keeps the earlier inputs and adds
inputs after them.

The action `undo` takes recorded steps back. `Journal.retract` returns the journal to the
state and the certified history before its last step, and adds the input of the step to
`Journal.retracted`. `Journal.retract_accept` says that taking back a step that was just
recorded restores the journal, apart from that note. The journal without the steps is
persisted with one write, and it is installed only when the write succeeds
(`successful_retraction_installs`, `failed_retraction_preserves`).

`machineStep_safe` covers every response at every application phase. The acknowledged
journal after the response is the one before it, or adds recorded steps to it, or has
recorded steps taken back, in the sense of `Journal.Revises`. `machineStep_keeps` follows
from `Journal.Revises.entered`: the journal after the response holds every input that it
held before, in its history or among the retracted steps. The application loses no input
that it has acknowledged.
A publication effect must carry an `Artifacts` certificate for its journal.

The directory contains:

- `journal.json`: format/semantics version 2, initial configuration, and accepted inputs.
  Each input is a time and a command. When steps were taken back, `retracted` lists them:
  the revision that each had, its input, and the step in words. Replay reads only `inputs`.
- `meeting.lock`: the separate inode locked for the entire single-writer session.
- `journal.json.pending`: staged journal replacement, ignored during recovery.
- `exports/rev-N/minutes.json` and `minutes.md`: an immutable pair for revision N.
- `exports/taken-back-rev-N/`: a pair that was published for revision N before that
  revision was taken back.
- `exports/.pending-N/`: staging files that may remain after interrupted publication.

A journal replacement is written and flushed to staging, checked by byte readback,
then renamed. A failure stops further acceptance and reports a nonzero exit. The
program does not assume the old filesystem contents survived an ambiguous failure:
`resume` replays the journal actually present. Temporary journal data is never treated
as an accepted source. Initialization writes revision zero before reading commands.

Export writes and checks both files in a staging directory before renaming that
directory. Existing revisions are verified, not overwritten. Partial staging files
can be rewritten by a retry; an invalid existing final export produces an error.
Export failure preserves committed meeting history. A failed explicit export returns
to the menu; a failed exit export produces a nonzero process status.

When `undo` takes back a revision that has a published pair, the pair no longer matches
the journal. Storing the shorter journal renames the directory of the pair to
`taken-back-rev-N`, with a number after it if that name is taken. The pair is not deleted
or changed. A later pair for revision N is then published under `rev-N`.

File write/read/rename/lock operations are opaque Lean runtime primitives. The kernel
proof establishes which certified payload the machine requests, not physical disk
persistence, power-loss durability, filesystem honesty, or an arbitrary handler's
truthfulness. The real handler reports success only after its required operations
and readback checks complete. The simulated backend tests errors both before and
after a journal may have been stored, and tests mismatched publication readback.

## Terminal and wire input

Run `lake exe polyfun-parliament --help` for workflows, or `example-config` for a complete
JSON configuration template. `new` refuses an existing meeting directory. `resume`
validates and replays the journal before presenting input. `replay` writes exports
without opening a live meeting; `verify` checks both files without changing them.
`audit` lists the breaches of the rules of order that a journal records, and the recorded
steps that were taken back.
`minutes` prints the draft minutes of a journal, and `minutes JOURNAL --meeting NUMBER`
prints the head of the draft and one meeting (`renderMeetingMarkdown`). By
`renderMeetingMarkdown_eq_some`, that meeting is one of those that the whole draft prints.
All loaders reject unknown journal versions and report the zero-based index of the
first input that is rejected. They rebuild states and certificates instead of loading
purported proofs, event histories, or saved states.

A command that breaches a rule of order is rejected, and the notice names each rule that
it breaches. When the act happened all the same, the line `!` enters the last command
again with an override, and `!` before a command does the same for that command. The
step is then recorded, and the notice names the rules that it breaches:

```
Rejected: out of order: a motion needs a second before the chair states it [second-required, RONR 4:9-14]. Enter `!` to record it as it happened
Recorded revision 12 out of order: second-required [RONR 4:9-14].
```

The journal stores the override with the input, as `"override": true`. It does not store
the flags. Replay finds them again, and a journal that drops an override does not replay.
The `audit` action and the `audit` subcommand list every recorded breach with its
revision, its time, the rule and the citation. The minutes do not contain them.

Under each breach the audit says what can still be done about it (`RuleCode.standing`):

| Class | Meaning | Rules |
|---|---|---|
| `cured` | The breach stopped mattering when the business went on (RONR 4:13) | `second-required` |
| `continuing` | A point of order can still be raised. Business without a quorum is void unless it is ratified (40:6, 40:12). A vote by a person who may not vote breaches a fundamental principle (45:56, 23:6) | `quorum`, `voter-eligible` |
| `waived` | A point of order had to be raised at the time (23:5) | every other rule |

The classes are this model's reading of RONR 23:5–6. The audit does not look for a point
of order in the journal, and it does not check that the cure took place.

`?` lists the lines that are in order now, one verb to a line. A verb that a member enters
names the members for whom it is in order:

```
In order now:
  here MEMBER...: every member
  floor MEMBER: every member
  second MEMBER: cleo, dev
  unseconded
  withdraw MEMBER: ben
  note WORDS
```

`?` before a line says what the line would enter, or why it would be rejected, and records
nothing:

```
? yes cleo dev
In order. Nothing was recorded. The line would enter:
  state (implied)
  put (implied)
  yes cleo
  yes dev
```

The list is computed. `Options.trials` fills the parameters of each verb with words from
the state: each member, each committee, each question that is waiting. `Options.inOrder`
keeps a verb when the journal would enter one of these lines, with the steps that the
line implies. `exists_trial_of_mem_inOrder` and `mem_inOrder_of_trial` say that a verb is
listed exactly when one of its trials would be entered. The trials are a finite sample,
so a verb that is not listed can still be in order with other parameters, such as
another date.

The person who keeps the journal makes slips: a word misspelled, a vote entered for the
wrong member. `undo` takes back the last line that was entered in the session, with the
steps that it implied. The corrected line then takes the same revisions:

```
Accepted revisions 8 to 10:
  floor ben (implied)
  recognize ben (implied)
  move ben fund the libary
Took back revisions 8 to 10:
  floor ben
  recognize ben
  move ben fund the libary
```

`undo N` takes back the last N recorded steps, whichever session entered them. The journal
keeps what was taken back, and `audit` lists it after the breaches. Nothing is derived
from these steps: the state, the minutes and the audit of breaches come from the inputs
that remain.

`undo` corrects the record. It is not a way to reverse what the assembly did. When the
assembly changes its mind, the record shows the motion by which it did so.

The configuration gives `epoch`, the time at which the record begins. No input is
earlier. Dates are written `YYYY-MM-DD` and times `YYYY-MM-DDTHH:MM:SS`.

`rules.notInForce` lists the rules of order that the assembly does not apply, by name:

```json
"notInForce": ["second-required", "chair-impartial", "chair-vote", "speech-limit"]
```

A command that breaches only such rules is accepted with no override and no flag. The
`status` action names the rules that are not in force. `new` refuses a name that is not a
rule, and a rule that is always in force. The
[coverage ledger](coverage.md#rules-of-order-and-citations) says which rules are optional.
The journal stores the configuration, so replay reads each input under the same rules.

Each input takes the local time of the machine's clock. The line `time
2026-01-15T19:00` sets the time by hand, for entering a meeting from notes or for a
reproducible script. Every later input in that run takes the set time, until another
`time` line changes it or `time now` returns to the machine's clock. A set time that is
earlier than the last recorded time draws a warning, and the next command is rejected.

The configuration gives each member a number, a name and two rights, and gives each
committee a number and a name:

```json
{"id":1,"name":"Ben Okoro","votes":true,"countsForQuorum":true}
{"id":7,"name":"Finance Committee"}
```

The journal refers to members and committees by number. The minutes print the names, and
the JSON minutes include both lists.

A line of the terminal is read in one of three ways. The first is the shorthand, which
`Shorthand.verbs` defines:

```
here ada
move ben fund the library
second cleo
state
put
count 7 2
```

A line is a verb and its parameters. A word names a member
when it is a word of exactly one member's name, or begins one, in any case. A number
names the member with that number. The chair is the actor of each line that names no
actor. A line that begins with `as MEMBER` has that member act in the chair's place, for
example `as ben here cleo` while the chair is absent. `help` prints one line for each
verb. The help text and the reader are computed from the same table, so they cannot
differ.

A line enters one command, with two exceptions. The first is a verb that the help shows
with `MEMBER...`: `here`, `gone`, `yes`, `no` and `abstain`. Such a line may name several
members, and it enters one command for each: `here ada ben cleo`.

The second is that a line of the shorthand implies the routine steps that put it in
order. `routine` computes them from the state:

| The line | implies, where the state needs it |
|---|---|
| a motion, or a speech in debate | the earlier motion is stated, the speaker yields, the member seeks the floor and is recognized |
| `recognize` | the earlier motion is stated, the speaker yields, the member seeks the floor |
| `put`, `consent` | the speaker yields, the motion is stated |
| a vote, `carried`, `lost`, `count` | the speaker yields, the motion is stated, the question is put |
| `agreed` | the speaker yields, the motion is stated, the chair asks for unanimous consent |

So a seconded motion is adopted by voice vote with three lines:

```
move ben fund the library
second cleo
carried
```

The terminal lists what it entered:

```
Accepted revisions 12 to 14:
  state (implied)
  put (implied)
  carried
```

A command that is in order as it stands is entered alone
(`Journal.enter_singleton_of_ok`). Otherwise the implied steps are entered before it. Each
implied step is read by the rules of order as any other input is. If one is out of
order, the terminal names it, and nothing from the line is entered:

```
Rejected at `state`, a step that the line implies: out of order: a motion needs a second
before the chair states it [second-required, RONR 4:9-14]. Enter `!` to record it as it
happened
```

`!` then enters the whole line again and records the step with its breach. Only a step
that breaches a rule is stored as an override. A step that is in order is read strictly
even on a line that begins with `!`.

A JSON command and a guided command are entered exactly, with no implied step. That is
the way to record that a member made a motion without being recognized.

After adjournment, `convene 2026-03-15` records that the assembly convenes its next
regular meeting, and gives the date of the regular meeting after that one. The clock must
read the date on which the new meeting was scheduled. `convene` with no date records an
adjourned meeting, which continues the same session. The next lines are then `here ...`
and `open`, as for the first meeting.

`note WORDS` enters a note for the minutes: the fact that a report was given, an
announcement, the name of a guest. A note is no act of the assembly. It changes nothing in
the meeting, and the minutes print it as a paragraph in its place:

```
note The treasurer reported a balance of $1,204.17.
```

A note is entered between the call to order and adjournment.

`approve MEETING [WORDS]` records the chair's declaration that the minutes of an earlier
meeting are approved (RONR 41:9–12). Without words they are approved as read. With words
they are approved as corrected, and the words give the correction:

```
approve 0
approve 0 the treasurer reported a balance of $1,240.17
```

The declaration needs the chair, a quorum, and no pending question. The minutes of a
meeting are approved once, at a later meeting (`Procedure.approveMinutes`). After it, the
head of the document names the meetings whose minutes are approved, and the section of
the approved meeting says so with the date. `minutes.json` lists the meetings under
`approvedMinutes`. The program records a correction and does not apply it: the minutes of
the meeting still print what the journal records. A change to minutes that are approved
(48:15) is not modeled.

A meeting ends with `adjourn MEMBER`, a motion that is seconded and voted on, or with
`adjourned`, the chair's declaration that there is no further business. The declaration
needs no quorum, so a meeting that has lost its quorum can still be closed. It is out of
order while a question is pending or a member seeks the floor, and `!` records it then
with the breach of `further-business`.

An amendment names its place by words of the main motion:

```
strike dev library insert museum
insert cleo new after fund the
add dev by May
```

`strike MEMBER PHRASE` strikes out the phrase, and `insert WORDS` after it puts the words
in its place. `insert MEMBER WORDS after PHRASE`, or `before PHRASE`, inserts words.
`add MEMBER WORDS` puts them at the end. These are the forms of amendment in RONR §12.
The phrase must occur exactly once in the motion, so that it names one place. When it
occurs more than once, the terminal says so. `amend MEMBER QUESTION START COUNT [WORDS]`
then gives the place by the numbers of the words. The journal stores the numbers in
either case.

`Shorthand.write` gives a line for a command. A test checks that each such line is read
back as the same command, over every input of every regression journal. An amendment is
written by phrase when some phrase names its place, with the fewest words that do. A
secondary amendment has no line, and neither has the start of a meeting whose calendar
`convene` does not compute. They are entered as JSON.

The journal stores the command and not the line. A journal therefore does not depend on
the shorthand, and it replays when a name or a verb changes.

The second way is the name of a command alone, which prompts for each typed parameter.
The third is a complete JSON command on one line. The encoding uses named
constructor arguments, for example:

```json
{"attendance":{"actor":0,"member":1,"present":true}}
{"propose":{"actor":1,"motion":{"main":{"text":["fund","the","library"]}}}}
{"vote":{"actor":1,"choice":"yes"}}
```

A vote ends in one of three ways after `openVote`. `vote` records the vote of each
member and `announce` counts them. `count` announces a counted vote by its numbers, and
`declare` announces the result of a vote that was not counted:

```json
{"count":{"actor":0,"tally":{"yes":7,"no":2}}}
{"declare":{"actor":0,"adopted":true}}
```

The minutes say "by counted vote (7 yes, 2 no)" for the first two ways and "by voice
vote" for the third.

Nested amendments use the same named-argument encoding:

```json
{"propose":{"actor":1,"motion":{"primary":{"target":0,"edit":{"start":2,"count":1,"words":["museum"]}}}}}
{"propose":{"actor":1,"motion":{"secondary":{"target":2,"edit":{"wording":{"edit":{"start":0,"count":1,"words":["school"]}}}}}}}
```

A motion that the chair states needs no ruling, and `judge` is not used for it. `judge`
records a ruling on a motion or on a point of order. It
displays the exact request, proposed and pending wording, suspended business,
and prior decisions. The operator chooses allow/deny and supplies an explanation.
Cancel or EOF produces no judgment command. The response becomes an ordinary
version-checked command, and the separate appeal opportunity remains open until
explicitly resolved. Replies and the configured identities are attributed inputs,
not authenticated facts.

`export` and `quit` are application actions, never parliamentary motions. EOF behaves
as `quit` and produces an unfinished draft unless adjournment was actually recorded.
No signature and no network multi-user service is modeled. A correction of the minutes is
recorded as words and is not applied to them.
