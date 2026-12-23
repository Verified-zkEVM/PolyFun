/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Parliament.Model

/-!
# Tensions in the rule text

A formal model chooses one reading where the text of RONR admits two, and where two of its
rules pull against each other. This file states such choices as theorems. Each gives two
readings and a case in which they differ, or a fact that no reading of a given form can
satisfy.

`Docs/tensions.md` is the ledger. It gives the paragraphs of RONR behind each entry, the reading
that the model takes, and the entries whose witness is a recorded meeting in the tests.

## Main results

* `literalTwoThirds_empty`, `passes_twoThirds_eq_literal`, `majority_of_twoThirds`,
  `literalTwoThirds_not_majority`: a two-thirds vote in which no vote is cast.
* `chairVote_depends_on_later_votes`, `chair_defeats_by_tie`, `chair_sustains_own_ruling`:
  the vote of the presiding officer.
* `table_by_majority_that_cannot_close_debate`: laying a question on the table.
* `no_rank_of_amendable_recess`, `rank_primary_lt_recess`: the order of precedence is not a
  rank of the kinds of motion.
-/

@[expose] public section

namespace Parliament.Tensions

/-! ## A two-thirds vote in which no vote is cast -/

/-- The literal reading of a two-thirds vote: the affirmative votes are at least two thirds of
the votes cast. -/
def literalTwoThirds (t : Tally) : Bool := decide (2 * t.cast ≤ 3 * t.yes)

/-- With no vote cast, the literal reading adopts the motion and the model's reading does
not. -/
theorem literalTwoThirds_empty :
    literalTwoThirds {} = true ∧ ({} : Tally).passes .twoThirds ({} : Tally).cast = false := by
  decide

/-- The two readings agree as soon as one vote is cast. -/
theorem passes_twoThirds_eq_literal (t : Tally) (h : 0 < t.cast) :
    t.passes .twoThirds t.cast = literalTwoThirds t := by
  have cast : 0 < t.yes + t.no := h
  rw [Bool.eq_iff_iff, Tally.twoThirds_iff]
  constructor
  · intro reached
    exact decide_eq_true (show 2 * (t.yes + t.no) ≤ 3 * t.yes by omega)
  · intro literal
    have share : 2 * (t.yes + t.no) ≤ 3 * t.yes := of_decide_eq_true literal
    omega

/-- Under the model's reading, a vote that reaches two thirds also reaches a majority. -/
theorem majority_of_twoThirds (t : Tally) (h : t.passes .twoThirds t.cast = true) :
    t.passes .majority t.cast = true := by
  rw [Tally.twoThirds_iff] at h
  rw [Tally.majority_iff]
  omega

/-- Under the literal reading it need not. With no vote cast, a motion that needs two thirds is
adopted and a motion that needs a majority is lost. -/
theorem literalTwoThirds_not_majority :
    ∃ t : Tally, literalTwoThirds t = true ∧ t.passes .majority t.cast = false :=
  ⟨{}, by decide⟩

/-! ## The vote of the presiding officer -/

/-- Whether one more affirmative vote changes the result of a vote. -/
def affirmativeDecides (threshold : Threshold) (others : Tally) : Bool :=
  let voted : Tally := { others with yes := others.yes + 1 }
  voted.passes threshold voted.cast != others.passes threshold others.cast

/-- The chair votes in the affirmative on a tie of two to two, and the vote decides the
question. One more negative vote from a member, cast before the result is announced, leaves
the chair's vote with no effect on the result. Whether the chair's vote changed the result is
therefore known only at the announcement. -/
theorem chairVote_depends_on_later_votes :
    affirmativeDecides .majority ⟨2, 2⟩ = true ∧ affirmativeDecides .majority ⟨2, 3⟩ = false := by
  decide

/-- The chair's negative vote makes a tie, and the motion that had a majority is lost. -/
theorem chair_defeats_by_tie :
    (⟨3, 2⟩ : Tally).passes .majority 5 = true ∧ (⟨3, 3⟩ : Tally).passes .majority 6 = false := by
  decide

/-- On an appeal a tie sustains the decision of the chair. The chair's own vote makes the tie,
and the ruling that the other members would reverse is sustained. -/
theorem chair_sustains_own_ruling :
    (⟨2, 3⟩ : Tally).passes .sustainChair 5 = false ∧
      (⟨3, 3⟩ : Tally).passes .sustainChair 6 = true := by
  decide

/-! ## Laying a question on the table -/

/-- A vote of three to two lays the pending question on the table, and does not order the
previous question. Both end debate on the question for the time being. A majority that could
not close debate can therefore remove the question from debate. -/
theorem table_by_majority_that_cannot_close_debate :
    (⟨3, 2⟩ : Tally).passes (MotionKind.threshold .table) 5 = true ∧
      (⟨3, 2⟩ : Tally).passes (MotionKind.threshold .previousQuestion) 5 = false := by
  decide

/-! ## The order of precedence is not a rank -/

/-- No rank of the kinds of motion agrees with both facts. A motion to recess is in order while
an amendment is pending, so a recess would rank above an amendment. An amendment of a pending
motion to recess is in order, so an amendment would rank above a recess. Whether a motion is in
order depends on what it is applied to, and not only on its kind. -/
theorem no_rank_of_amendable_recess (rank : MotionKind → Nat)
    (recessOverAmendment : rank .primary < rank .recess)
    (amendmentOfRecess : rank .recess < rank .primary) : False :=
  Nat.lt_asymm recessOverAmendment amendmentOfRecess

/-- The model ranks a recess above an amendment. It has no amendment of a motion to recess. -/
theorem rank_primary_lt_recess : MotionKind.rank .primary < MotionKind.rank .recess := by
  decide

end Parliament.Tensions
