/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Examples.Tutorials.SequentialGames
meta import Examples.Tutorials.SequentialGames

/-! # Regressions for sequential games on interaction trees -/

open Interaction PolyFunExamples.SequentialGames
open Multiparty.Broadcast (PartyDecoration)

namespace PolyFunTest.SequentialGames

open FourCoins

/-! ## The four-coin game -/

/-- info: (PolyFunExamples.SequentialGames.FourCoins.Offer.one, true, true) -/
#guard_msgs in
#eval
  let p := profileEquiv _ _ (backward game (twoStageOwners Offer fun _ => Bool) pay selection)
  (p.1, p.2 .one, p.2 .two)

/-- Rejecting one coin is a non-credible threat. It sustains a Nash equilibrium, but not a
subgame-perfect one: the mate would accept one coin if it were offered. -/
example :
    Nash (twoStageOwners Offer fun _ => Bool) pay (ofPair .two (Policy.reply ⟨false, true⟩)) ∧
    ¬ SubgamePerfect (twoStageOwners Offer fun _ => Bool) pay
      (ofPair .two (Policy.reply ⟨false, true⟩)) :=
  ⟨(nash_iff _ _).2 (by simp), fun h => absurd ((subgamePerfect_iff _ _).1 h) (by simp)⟩

/-- Kuhn's hypotheses hold for the four-coin game, so it has a subgame-perfect profile. -/
example : ∃ σ, SubgamePerfect (twoStageOwners Offer fun _ => Bool) pay σ :=
  exists_subgamePerfect game _ _

/-- The maximizing hypothesis is needed: selections that always offer two coins and always
accept produce a profile that is not subgame perfect. -/
example : ¬ SubgamePerfect (twoStageOwners Offer fun _ => Bool) pay
    (backward game (twoStageOwners Offer fun _ => Bool) pay
      ⟨fun _ => .two, fun _ => ⟨fun _ => true, fun _ => ⟨⟩⟩⟩) := by
  rw [backward_twoStage, show (fun _ : Offer => true) = Policy.reply ⟨true, true⟩ from
    funext fun o => by cases o <;> rfl]
  exact fun h => absurd ((subgamePerfect_iff .two ⟨true, true⟩).1 h) (by simp)

-- The captain and the mate each follow their share of the backward-induction profile;
-- together they play an offer of one coin, accepted.
/-- info: (PolyFunExamples.SequentialGames.FourCoins.Offer.one, true) -/
#guard_msgs in
#eval
  let path := (Id.run (InteractionOver.run (twoStageOwners Offer fun _ => Bool)
    (fun p => Multiparty.Broadcast.project p game (twoStageOwners Offer fun _ => Bool)
      (backward game (twoStageOwners Offer fun _ => Bool) pay selection))
    (fun _ _ => PUnit.unit) Multiparty.Broadcast.deterministic)).1
  (path.1, path.2.1)

/-! ## Edge cases -/

/-- With no moves, every profile is subgame perfect. -/
example (pay : TypeTree.Path TypeTree.done → Unit → Int) :
    SubgamePerfect (spec := TypeTree.done) ⟨⟩ pay ⟨⟩ :=
  subgamePerfect_done _ _ _

/-- A node with no moves has no profile, so Kuhn's theorem needs nonempty move types. -/
example : IsEmpty (Profile (.node PEmpty fun _ => .done)) :=
  ⟨fun σ => σ.1.elim⟩

/-- An unbounded choice has no Nash equilibrium, so Kuhn's theorem needs finite move types:
the chooser can always take one more. -/
example (n : ℕ) (σs : ∀ _ : ℕ, Profile TypeTree.done) :
    ¬ Nash (spec := .node ℕ fun _ => .done) ⟨(), fun _ => ⟨⟩⟩ (fun p _ => (p.1 : Int))
      ⟨n, σs⟩ := by
  rw [nash_single_iff]
  intro h
  have h' : ((n + 1 : ℕ) : Int) ≤ (n : Int) := h (n + 1)
  omega

/-- Owners may live in a smaller universe than the moves. -/
example : PartyDecoration Bargainer (twoStage (ULift.{1} Bool) fun _ => ULift.{1} Bool) :=
  twoStageOwners _ _

end PolyFunTest.SequentialGames
