# Tensions in the rule text

A formal model reads every rule one way. RONR is written for people, and in some places
its text admits two readings, or two of its rules pull against each other. This ledger
lists the places that the model has met. Each entry gives the paragraphs of RONR (12th
edition), two readings, a witness that the readings differ, and the reading that the
model takes.

A witness is checked by Lean. It is one of two things:

- a theorem in [`Tensions.lean`](../Tensions.lean), where the readings are functions of a
  tally or of a kind of motion;
- a recorded meeting in the regression tests, where the readings concern a whole journal.
  The test replays the journal and checks the facts that the entry names.

The ledger is not a list of defects in RONR. Most entries are places where RONR leaves a
matter to the judgment of the chair or to the assembly's own rules, and a program must
choose. An assembly that wants the other reading can see here what it would change.

## 1. A two-thirds vote in which no vote is cast

**The text.** A majority vote is more than half of the votes cast (44:1). A two-thirds
vote is at least two thirds of the votes cast (44:3).

**Two readings.** Read literally, "at least two thirds" of no votes is no votes, so a
motion that needs two thirds is adopted when nobody votes. "More than half" of no votes
is not reached, so a motion that needs only a majority is lost in the same case. The
stricter requirement is then the easier one to meet. The other reading asks for at least
one affirmative vote.

**Witness.** `literalTwoThirds_empty` gives the case. `passes_twoThirds_eq_literal` says
that the readings agree as soon as one vote is cast. `majority_of_twoThirds` says that
under the model's reading a vote that reaches two thirds also reaches a majority, and
`literalTwoThirds_not_majority` says that under the literal reading it need not.

**The model.** `Tally.passes` asks for an affirmative vote. The journal
`Edges.emptyPoll` records a poll in which no vote is cast, and the motion is lost.

## 2. The chair's vote is judged at the announcement

**The text.** Outside a small board, a presiding officer who is a member votes when the
vote is by ballot, and otherwise only when the vote would change the result (44:12–13).

**Two readings.** One reading judges the chair's vote when it is cast. The other judges
it when the result is announced. They differ because members may vote, or change their
votes, until the announcement.

**Witness.** `chairVote_depends_on_later_votes`: on a tie of two to two the chair's
affirmative vote decides the question. One more negative vote makes the same vote change
nothing. The journal `Scenarios.chairVote` records both cases. The chair's vote that
breaks a tie is accepted. The chair's vote on a question that two members already carry
is refused at the announcement, until the chair changes it to an abstention.

**The model.** The rule `chair-vote` is checked when the chair announces the result, on
the final tally. An assembly lists it under `notInForce` when its chair votes as any
member does, as in a small board.

## 3. The chair sustains its own ruling

**The text.** On an appeal, a tie sustains the decision of the chair (§24). The chair may
vote to make a tie (44:12–13).

**Two readings.** There is one reading, and it is a consequence that surprises people:
the presiding officer whose ruling is appealed can cast the vote that sustains it.

**Witness.** `chair_sustains_own_ruling`: two votes to sustain and three to reverse
reverses the ruling, and the chair's vote to sustain makes a tie that sustains it.
`chair_defeats_by_tie` is the same effect on an ordinary motion. The journal
`Scenarios.appealTie` records an appeal that ends in a tie.

**The model.** `Threshold.sustainChair` adopts the question "shall the decision of the
chair be sustained" on a tie. The minutes say that the decision was sustained and give
the count.

## 4. A majority lays on the table what it could not stop debating

**The text.** The previous question closes debate and needs two thirds (§16). To lay a
question on the table needs a majority and is not debatable. RONR says that the motion
is for setting a question aside when something urgent has come up. Using it to defeat a
question, or to end debate on it, is out of order (17:13–16).

**Two readings.** By its form, the motion is in order whenever a question is pending and
a majority adopts it. By its purpose, it is in order only when something urgent has
arisen. The purpose is not a fact that a record contains.

**Witness.** `table_by_majority_that_cannot_close_debate`: a vote of three to two lays
the question on the table and does not order the previous question.

**The model.** A motion to lay on the table opens a request for a ruling on urgency
before the chair states it. The chair admits the motion by stating it, or rules it out of
order, and the ruling can be appealed. A question that lies on the table expires with
the session, or with the next session when that falls within a quarterly interval. The
model cannot check the urgency itself.

## 5. The order of precedence is not a rank

**The text.** RONR gives the motions an order of precedence. A motion is in order when it
ranks above the immediately pending question (5:8–13). A motion to recess can be amended
(§20).

**Two readings.** One reading gives every kind of motion a rank, and compares ranks. The
other decides whether a motion is in order from what it is applied to.

**Witness.** `no_rank_of_amendable_recess`: a recess is in order while an amendment is
pending, and an amendment of a pending motion to recess is in order. No rank of the kinds
of motion satisfies both.

**The model.** `MotionKind.rank` is one number for each kind, and it ranks a recess above
an amendment (`rank_primary_lt_recess`). An amendment applies only to a main motion or to
an amendment of one. The model therefore refuses an amendment of a motion to recess,
which RONR allows. Lifting this limit needs precedence as a relation between a motion
and the question it is applied to.

## 6. Unlimited speeches and the right to debate

**The text.** A member speaks twice on a question each day (43:12). The chair does not
put a question while a member who is entitled to debate seeks the floor (4:32). A small
board has no limit on speeches (49:21).

**Two readings.** One would expect an assembly that applies fewer rules to accept every
step that a stricter assembly accepts. That holds for a fixed list of checks:
`Derives.restrict_mono` proves it for a rule program. It fails for the assembly as a
whole, because the right to debate depends on the limit on speeches.

**Witness.** The journal `Relaxed.unlimitedDebate`. A member has spoken twice and seeks
the floor again. An assembly that applies the limit puts the question, since the member
may not speak again. An assembly without the limit refuses to put it, since the member
may.

**The model.** `canDebate` reads the rules in force. An assembly without a limit on
speeches closes debate by the previous question, or lists `right-to-debate` under
`notInForce` as well.

## 7. Business without a quorum

**The text.** Business that is transacted without a quorum is null and void (40:6). A
point of order about the absence of a quorum does not ordinarily affect earlier action.
It is given effect for the past only on clear and convincing proof that no quorum was
present (40:12).

**Two readings.** By one reading, a decision that was taken without a quorum was never
taken. By the other, it stands on the record until a point of order with that proof is
sustained.

**Witness.** The journal `Irregular.withoutQuorum`. The assembly loses its quorum, and
the chair puts the question and announces the result all the same. The journal records
the decision as adopted, and it records two breaches of `quorum`.

**The model.** The record keeps both facts. The decision takes effect in the state, the
minutes print it, and `audit` lists the breaches with their revisions. The audit classes
each as `continuing`: the action is void unless the assembly ratifies it, and a point of
order can still be raised. Nothing in the model voids the decision. Whoever reads the
audit decides whether to raise the point of order or to ratify the action.

## 8. A motion without a second, after debate

**The text.** A motion needs a second before the chair states it. Once debate has begun
or a vote has been taken, the lack of a second no longer matters (4:9–14).

**Two readings.** The breach happened, and it has been cured. An audit that lists it and
an audit that omits it are both faithful to the text.

**Witness.** The journal `Irregular.withoutSecond`. The chair states a motion that has no
second, the assembly adopts it, and the journal records one breach of `second-required`.

**The model.** The breach stays in the audit, which classes it as `cured` by 4:13. The
model does not check that debate began or that a vote was taken after the breach. An
assembly that does not require seconds lists `second-required` under `notInForce`.
