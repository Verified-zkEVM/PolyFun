# Parliament: an executable PolyFun case study

This example runs a bounded model of Robert's Rules of Order Newly Revised
(12th edition), records human judgments, and produces typed draft minutes that a
later meeting can approve. It demonstrates how certified transitions become an executable application
through polynomial interfaces and interchangeable handlers.

To keep the minutes of a meeting with it, read the [manual](Docs/manual.md). It follows a
[club of six](Fixtures/garden-club) through two meetings.

## Run the example

From the PolyFun repository root:

```sh
lake build PolyFunExamples polyfun-parliament
lake exe polyfun-parliament new --config Examples/Parliament/Fixtures/assembly.json --dir demo-meeting < Examples/Parliament/Fixtures/meeting.input
lake exe polyfun-parliament verify demo-meeting/journal.json demo-meeting/exports/rev-16
```

The supplied input is written in the shorthand of the terminal, one line for each thing
that happens:

```
here ada ben cleo dev
open
move ben fund the library
second cleo
state
yes ben cleo
result
```

A line implies the routine steps that put it in order. `move ben ...` also records that
Ben sought the floor and was recognized, and `yes ben cleo` records that the chair put the
question. Each line is entered whole or not at all.

It records attendance, has the chair state a motion, and adopts “fund the library.” The
[sample Markdown minutes](Fixtures/draft/minutes.md) read as minutes:

```markdown
The meeting was called to order at 19:00, Ada Lindqvist presiding.

At 19:12: Ben Okoro moved “fund the library” (question 0). The motion was adopted by counted vote (2 yes, 0 no).
```

The meeting remains unfinished because quitting the application is not adjournment. The
line `adjourned` records that the chair declared the meeting adjourned, and
`note The treasurer reported ...` puts a paragraph of the secretary's own into the minutes.
`strike dev library insert museum` amends the motion by its own words.
`undo` takes back the last line when it was a slip, and the journal keeps what was taken
back. `?` lists the lines that are in order now, and `?` before a line says what it would
enter or why it would be rejected.
The [sample JSON](Fixtures/draft/minutes.json) and [journal](Fixtures/draft/journal.json)
can also be verified directly:

```sh
lake exe polyfun-parliament verify Examples/Parliament/Fixtures/draft/journal.json Examples/Parliament/Fixtures/draft
```

For an interactive meeting, print a configuration template, edit the organization, the
names in the roster, the quorum, and the dates, then start a fresh directory:

```sh
lake exe polyfun-parliament example-config > assembly.json
lake exe polyfun-parliament new --config assembly.json --dir meeting-data
lake exe polyfun-parliament resume meeting-data
lake exe polyfun-parliament replay meeting-data/journal.json --out reconstructed
lake exe polyfun-parliament minutes meeting-data/journal.json --meeting 0
```

Enter `help` for the verbs of the shorthand, `judge` to answer an outstanding request,
`export` to publish a draft, or `quit` to export and exit. A line names a member by a word
of the member's name, so `second cleo` records a second by Cleo Marsh. A voice vote is
`put` and then `carried` or `lost`, and a counted vote ends with `count 7 2`. EOF also exports without implying
adjournment. `new` never resets an existing directory. Accepted commands are saved
before acknowledgment; export revisions are immutable JSON/Markdown pairs.

An assembly lists the rules of order that it does not apply under `rules.notInForce` in
its configuration. A small board, for example, lists `second-required`.

A command that breaches a rule of order is rejected with the rule and its citation. Enter
`!` to record it as it happened. `audit` then lists each recorded breach, and
`lake exe polyfun-parliament audit demo-meeting/journal.json` does the same for a saved
journal.

Each command is recorded with the time of the machine's clock. To enter a meeting from
notes, set the time by hand with a line such as `time 2026-01-15T19:00`. The sample
input does so, which makes its minutes reproducible.

## Read the implementation

Use `import Examples.Parliament`. The declarations retain the `Parliament` namespace.
The Lake target is named `PolyFunExamples` so that it can coexist with VCVio's
`Examples` target; no generic `Examples` umbrella is introduced.

| Start here | What it demonstrates |
| --- | --- |
| [Rulebook](Rulebook.lean) and [Policy](Policy.lean) | Rule programs as `PFunctor.FreeM` over a two-position interface, read by a strict handler, a lenient handler, and `FreeM.wpFold`. A handler back into rule programs takes a rule out of force. |
| [Shorthand](App/Shorthand.lean) | One table of verbs that drives the line reader, the help text and the line writer. |
| [Tensions](Tensions.lean) | Places where the rule text admits two readings, each with a theorem that the readings differ. |
| [Options](App/Options.lean) | `?`: the verbs for which some line would be entered now, computed from the table of verbs. |
| [Retraction](Retraction.lean) | `undo`: recorded steps are taken back and kept. A journal that is revised loses no input. |
| [Routine steps](Routine.lean) | The steps that a command implies, journals that extend a journal, and the entry of a line as a whole. |
| [Interaction](Interaction.lean) | `PFunctor` judgment signatures, request-indexed replies, `IPFunctor.Endo`, `IFreeM.mapM`, and an ongoing `DynSystem`. |
| [History](Minutes/History.lean) | A certified execution history whose timed commands reconstruct the same state and events. |
| [Effects](App/Effects.lean) | The application's effects as a sum of three interfaces: console, clock and storage. |
| [Application machine](App/Machine.lean) | `DynComputation.ofStep`, explicit effects, and history extension only after successful persistence. |
| [Memory handler](App/Memory.lean) and [IO handler](App/Storage.lean) | The same machine interpreted through `StateM` and real Lean `IO`. Each backend is a `Handler.sum` of one handler for each interface. |
| [Typed documents](Minutes/Document.lean) and [rendering](Minutes/Render.lean) | Contextual action records, exact wording versions, and canonical JSON/Markdown certificates. |

The reusable `PFunctor.DynSystem.DynComputation` driver lives in core. `runChunk`
returns either a value or the exact residual state, and `runIO` resumes chunks of
128 queries. Machine state describes control flow and committed history; handler
state describes external interaction or a test backend. These are distinct layers.

## Proved walkthroughs

[PolyFun for functional programmers](../../docs/guides/functional-programming.md) maps
effect signatures, interpreters and sums of effects to the definitions that this example
uses.

Follow [From recorded inputs to executable effects](Docs/walkthrough.md) for four focused
bridges: execution prefixes and labels, safety specifications, resumptions and tau-free
interaction trees, and a change of handler. The last replaces the handler of one
interface and instruments the backend through a writer. Each section names the
actual definitions, gives its proof boundary, and is exercised by regression tests.

## Guarantees and boundaries

Read the [manual](Docs/manual.md), the [coverage ledger](Docs/coverage.md), the
[ledger of tensions in the rule text](Docs/tensions.md), [research sources](Docs/research.md),
[architecture](Docs/architecture.md), and [IO/minutes contract](Docs/runtime.md).
Proofs establish behavior of the authored specification, recorded history and replay,
and exact requested draft payloads. They do not establish that all RONR rules are
modeled, that a human ruling is substantively correct, or that physical storage is
durable. A correction of the minutes is recorded and is not applied to them, and a change
to approved minutes is outside this model.

Forty-three meeting scenarios also run through the application machine. Regression
tests include failure before and after a write, stale judgments, tampered exports,
chunk resumption, EOF, multi-meeting history, and real filesystem recovery.

```sh
./scripts/validate.sh --lint --test --axioms
```

The default `lake build` and `import PolyFun` remain independent of this case study.
Validation explicitly builds and audits the example. CLI tests use temporary directories.
