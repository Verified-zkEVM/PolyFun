# Keeping minutes with `polyfun-parliament`

This page is for the person who keeps the record of a meeting that follows Robert's Rules
of Order. You type one line for each thing that happens. The program checks the line
against the rules, keeps a journal, and writes draft minutes from it.

The examples come from the [garden club fixture](../Fixtures/garden-club), a club of six
that holds two meetings. The regression tests run its two transcripts and compare the
journal, the minutes and the audit with the files in that directory.

The program covers a subset of RONR. The [coverage ledger](coverage.md) lists what it
models, and the [ledger of tensions](tensions.md) lists the places where it had to choose
a reading. It does not replace a parliamentarian, and its minutes are drafts until the
assembly approves them at a later meeting.

## Set up

Build the program once, from the root of the PolyFun repository:

```sh
lake build polyfun-parliament
```

The examples below write `parliament` for `lake exe polyfun-parliament`.

Describe the assembly in a JSON file. `parliament example-config` prints a complete one to
start from. The [club's file](../Fixtures/garden-club/assembly.json) has these parts:

| Field | Meaning |
|---|---|
| `members` | Each member's number, name, and whether the member votes and counts for the quorum |
| `chair` | The number of the presiding officer |
| `committees` | The committees that a question can be referred to |
| `rules.quorum` | The quorum that the bylaws set |
| `rules.speechesPerQuestion`, `rules.speechSeconds` | The limits of debate |
| `rules.notInForce` | Rules of order that the assembly does not apply, by name |
| `calendar.nextRegular` | The date of the next regular meeting |
| `epoch` | The time at which the record begins. No line is earlier |
| `metadata` | The name of the organization, the kind of meeting, the place and the clerk |

Then start the record in a new directory:

```sh
parliament new --config assembly.json --dir club
```

The program asks for a line, enters it, and asks again. `quit` ends the session and writes
draft minutes. `parliament resume club` opens the record again, at a later hour or at the
next meeting.

## The lines of a meeting

A member is named by a word of the member's name, or by number. `help` lists every verb.
Here is the start of the club's January meeting:

```
here ana bo chen dee eli fay
open
note The minutes of the December meeting were approved as read.
next
note The treasurer reported a balance of $1,204.17.
next
move bo buy a wheelbarrow for at most $120
second chen
speak bo
strike dee $120 insert $150
second eli
carried
count 4 1
```

| When this happens | Enter |
|---|---|
| Members arrive or leave | `here ana bo`, `gone eli` |
| The chair calls the meeting to order | `open` |
| The chair passes to the next class of business | `next` |
| A report is given, an announcement is made | `note WORDS` |
| The chair declares the minutes of an earlier meeting approved | `approve 0`, `approve 0 CORRECTION` |
| A member makes a main motion | `move bo buy a wheelbarrow` |
| A member seconds it | `second chen` |
| A member speaks in debate | `speak bo` |
| A member moves to amend | `strike dee $120 insert $150`, `insert dee WORDS after PHRASE`, `add dee WORDS` |
| The chair declares a voice vote | `carried`, `lost` |
| The chair announces a counted vote | `count 4 1` |
| Votes are recorded by name | `yes bo chen`, `no dee`, `abstain eli`, then `result` |
| No member objects to unanimous consent | `agreed` |
| A member moves to refer, postpone or lay on the table | `refer chen grounds`, `postpone fay 2026-03-12`, `table dee` |
| A committee reports a question back | `report grounds 4` |
| The chair takes up a postponed question that is due | `resume 15` |
| A member moves to take a question from the table | `take dee 4` |
| A member raises a point of order, and the chair rules | `point dee none REASON`, `rule no REASON`, `proceed` |
| A member moves to recess or to adjourn | `recess bo 2026-01-08T20:00`, `adjourn fay` |
| The chair declares the meeting adjourned | `adjourned` |

A line implies the routine steps that put it in order. `move bo ...` also records that Bo
sought the floor and was recognized. `carried` also records that the chair stated the
motion and put the question. The program lists what it entered:

```
Accepted revisions 8 to 10:
  floor bo (implied)
  recognize bo (implied)
  move bo buy a wheelbarrow for at most $120
```

A question is known by its number. The program prints the pending questions with their
numbers before each prompt.

## The time of each line

Each line takes the time of the computer's clock. To enter a meeting from notes, set the
time by hand. It holds until the next `time` line:

```
time 2026-01-08T19:10
```

`time now` returns to the clock.

## Asking what is in order

`?` lists the lines that are in order now. After the club lost its quorum, it showed that
the meeting could recess or adjourn and could do no other business:

```
In order now:
  here MEMBER...: every member
  gone MEMBER...: every member
  chair MEMBER: bo, fay
  floor MEMBER: ana, bo, fay
  recognize MEMBER: ana, bo, fay
  recess MEMBER TIME: bo, fay
  adjourn MEMBER: bo, fay
  point MEMBER REMEDY REASON: ana, bo, fay
  adjourned
  note WORDS
```

`?` before a line says what the line would enter, or why it would be rejected, and
records nothing.

## When the meeting departs from the rules

A line that breaches a rule of order is rejected, with the rule and its place in RONR:

```
Rejected at `state`, a step that the line implies: out of order: a motion needs a second before the chair states it [second-required, RONR 4:9-14]. Enter `!` to record it as it happened
```

Minutes record what was done. If the chair did put the motion without a second, enter
`!`. The program records the step with its breach:

```
Accepted revisions 49 to 51:
  state (implied; out of order: second-required [RONR 4:9-14])
  put (implied)
  carried
```

The minutes show the motion and its result. They do not show the breach. `audit` lists
every breach and says what can still be done about it:

```
revision 49, 2026-01-08 19:31: second-required: a motion needs a second before the chair states it [RONR 4:9-14]
  cured: the lack of a second stops mattering once debate begins or a vote is taken [RONR 4:13]
```

A breach is `cured`, `waived` unless a point of order was raised at the time, or
`continuing`. Business without a quorum continues: it is void unless the assembly
ratifies it.

A line that describes something impossible is rejected whatever you do. An example is a
second when no motion has been made. `!` does not record it.

## Correcting a slip

`undo` takes back the last line of the session, with the steps that it implied. Enter the
line again, corrected:

```
move eli thank the libary for the room
undo
move eli thank the library for the room
```

`undo N` takes back the last N recorded steps. The journal keeps what was taken back, and
`audit` lists it. `undo` is for slips in the record. When the assembly reverses something
that it did, enter the motion by which it did so.

## After the meeting

`quit` writes the draft minutes to `club/exports/rev-N`, where N is the last revision of
the journal. There are two files. `minutes.md` is for people:

```markdown
At 19:14: Dee Abara moved to amend question 0 by striking out “\$120” and inserting “\$150” (question 2). The motion was adopted by voice vote.

At 19:21: Bo Lindgren moved “buy a wheelbarrow for at most \$150” (question 0, as amended). The motion was adopted by counted vote (4 yes, 1 no).
```

`minutes.json` has the same entries as data, each with the revision of the journal that it
comes from. The club's [minutes](../Fixtures/garden-club/minutes.md) cover both meetings.

Four commands read a record without changing it:

```sh
parliament minutes club/journal.json                      # print the draft minutes
parliament minutes club/journal.json --meeting 1          # print the minutes of one meeting
parliament verify club/journal.json club/exports/rev-61   # the minutes are what the journal gives
parliament audit club/journal.json                        # breaches, and steps that were taken back
parliament replay club/journal.json --out copy            # write the minutes again from the journal
```

`minutes --meeting` prints the head of the draft and that meeting. It leaves out the list
of unresolved business, which belongs to the whole record.

`verify` replays the journal under the rules and compares both files byte for byte. A
journal or minutes that someone edited by hand does not pass.

The club's [audit](../Fixtures/garden-club/audit.txt) lists the motion that was put
without a second and the line that was taken back.

## The next meeting

Open the record again, and say that the assembly convenes. The date is the regular
meeting after this one:

```
time 2026-02-12T19:00
convene 2026-03-12
here ana bo chen dee fay
open
```

The clock must read the date for which the meeting was scheduled.

The first business is usually the minutes of the last meeting. `approve 0` records that
the chair declared the minutes of meeting 0 approved as read. With words after the
number, they are approved as corrected, and the words say what was corrected:

```
approve 0 the treasurer reported a balance of $1,240.17
```

From then on the minutes of meeting 0 say that they are approved, and
`parliament minutes club/journal.json --meeting 0` prints them under the head "Minutes of
meeting 0, approved on 2026-02-12." The program records the correction. It does not
change what the minutes of meeting 0 print. The approval of a meeting that is not in the
record, such as the club's December meeting, is entered as a note.

Business that was
referred, postponed or laid on the table at an earlier meeting is still in the record. In
February the club took up the motion that it had referred:

```
report grounds 4
add chen at the library
second dee
agreed
```

A question that was postponed to this meeting comes before new business. The program
rejects a new main motion until the chair takes the question up with `resume`, and `?`
lists that line.

## When the membership changes

The roster is part of the record. `journal.json` has it under `config.members`. To admit a
member between meetings, add the member there with a number that is not in use, and open
the record again:

```json
{"id": 6, "name": "Gus Hale", "votes": true, "countsForQuorum": true}
```

`resume` replays the whole record under the new roster before it asks for a line, and it
refuses a record that does not replay. So a member who has acted cannot be removed and
cannot lose the vote. Keep a copy of the file before you edit it. When the membership
changes in one of those ways, start a new record.

## What the program does not model

Record it with a note, in the words that the minutes should carry:

```
note Dee Abara was elected treasurer by ballot, 4 votes to 1.
```

The program does not check a note, and a note has no effect on later lines. A motion that
a note records as rescinded is still adopted as far as the program knows.

## Limits

- The program models main motions, amendments of a main motion, referral, postponement
  to a date, the previous question, laying on the table, recess, adjournment, withdrawal,
  points of order and appeals. The [coverage ledger](coverage.md) has the full list. It
  has no elections, no reconsideration and no rescission.
- The minutes give each amendment its own paragraph. RONR 48:4 asks for less.
- A note is free text. The program does not check it.
- A correction of the minutes is recorded in words and is not applied. Minutes that are
  approved cannot be changed later.
- The journal is a file. The program detects an edit that breaks the rules or that
  disagrees with published minutes. It does not prove who wrote the file.
