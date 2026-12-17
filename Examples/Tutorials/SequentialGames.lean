/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import Mathlib.Data.List.MinMax
public import PolyFun.Interaction.Basic.Sampler
public import PolyFun.Interaction.Basic.TypeTreeFintype
public import PolyFun.Interaction.Multiparty.BroadcastExecution
public import PolyFun.PFunctor.Free.Displayed.Cursor
import Mathlib.Data.Fintype.Lattice

/-!
# Sequential games on interaction trees

A `TypeTree` lists the moves of a sequential game in which every play is finite, and later
move types may depend on earlier moves. A `Multiparty.Broadcast.PartyDecoration` names the
player who moves at each node; every player sees every move. A strategy profile chooses a
move at every node, including nodes that the play never reaches, so it is a deterministic
`TypeTree.Sampler`, and `TypeTree.samplePath` plays it.

A profile is a Nash equilibrium when no player gains by changing moves at the nodes that
player owns. It is subgame perfect when its restriction to every subtree, selected by a
`PFunctor.FreeM.Cursor`, is a Nash equilibrium of that subtree. Backward induction applies
a selection function at each node to the owner's payoff, given the moves already chosen
below. `subgamePerfect_backward` shows that maximizing selections give a subgame-perfect
profile, and `exists_subgamePerfect` is Kuhn's existence theorem for finite nonempty move
types. Profiles and selection functions on type trees are those of Escardó and Oliva;
here equilibrium is stated by unilateral deviations.

`Multiparty.Broadcast.run_project` connects profiles to the broadcast model. Each player's
share of a profile is a `Multiparty.Broadcast.Strategy` endpoint, and running every player's
share reproduces the play.

## References

* Escardó–Oliva (2023, TCS 974), higher-order games with dependent types
-/

public section

universe u v w

namespace PolyFunExamples.SequentialGames

open Interaction PFunctor
open Multiparty.Broadcast (PartyDecoration)

variable {Party : Type v} {α : Type w}

/-! ## Profiles and plays -/

/-- A strategy profile chooses a move at every node, including nodes off the play. It is a
deterministic sampler. -/
abbrev Profile (spec : TypeTree.{u}) : Type u :=
  TypeTree.Sampler Id spec

/-- The play of a profile follows the chosen move at each node from the root to a leaf. -/
def play (spec : TypeTree.{u}) (σ : Profile spec) : TypeTree.Path spec :=
  Id.run (TypeTree.samplePath spec σ)

theorem play_done (σ : Profile TypeTree.done.{u}) : play .done σ = ⟨⟩ :=
  rfl

/-- At a node, the play follows the profile's move there and continues below it. The profile
is a variable so that `simp only [play_node]` also rewrites plays of explicit pairs. -/
theorem play_node {X : Type u} (rest : X → TypeTree.{u}) (σ : Profile (.node X rest)) :
    play (.node X rest) σ = ⟨σ.1, play (rest σ.1) (σ.2 σ.1)⟩ :=
  TypeTree.samplePath_id_node rest σ.1 σ.2

/-- `AgreesOff i spec owners σ τ` holds when `τ` differs from `σ` only at nodes that
`owners` assigns to `i`. -/
def AgreesOff (i : Party) : (spec : TypeTree.{u}) → PartyDecoration Party spec →
    Profile spec → Profile spec → Prop
  | .done, _, _, _ => True
  | .node _ rest, ⟨j, owners⟩, ⟨x, σs⟩, ⟨y, τs⟩ =>
      (j ≠ i → x = y) ∧ ∀ z, AgreesOff i (rest z) (owners z) (σs z) (τs z)

/-! ## Equilibria -/

/-- No player gains by changing moves at the nodes that player owns. -/
def Nash [LE α] {spec : TypeTree.{u}} (owners : PartyDecoration Party spec)
    (pay : TypeTree.Path spec → Party → α) (σ : Profile spec) : Prop :=
  ∀ i τ, AgreesOff i spec owners σ τ → pay (play spec τ) i ≤ pay (play spec σ) i

/-- The restriction of the profile to every subtree is a Nash equilibrium of that subtree,
with payoffs read through `PFunctor.FreeM.Cursor.plug`. -/
def SubgamePerfect [LE α] {spec : TypeTree.{u}} (owners : PartyDecoration Party spec)
    (pay : TypeTree.Path spec → Party → α) (σ : Profile spec) : Prop :=
  ∀ cursor : FreeM.Cursor spec,
    Nash (FreeM.Displayed.Decoration.restrict cursor owners) (fun p => pay (cursor.plug p))
      (FreeM.Displayed.Decoration.restrict cursor σ)

theorem SubgamePerfect.nash [LE α] {spec : TypeTree.{u}} {owners : PartyDecoration Party spec}
    {pay : TypeTree.Path spec → Party → α} {σ : Profile spec}
    (h : SubgamePerfect owners pay σ) : Nash owners pay σ :=
  h (FreeM.Cursor.root spec)

/-- Every profile agrees with itself off every player's nodes. -/
theorem agreesOff_refl (i : Party) : (spec : TypeTree.{u}) → (owners : PartyDecoration Party spec) →
    (σ : Profile spec) → AgreesOff i spec owners σ σ
  | .done, _, _ => trivial
  | .node _ rest, ⟨_, owners⟩, ⟨_, σs⟩ =>
      ⟨fun _ => rfl, fun z => agreesOff_refl i (rest z) (owners z) (σs z)⟩

/-- In a game with no moves, any two profiles agree off every player's nodes. -/
@[simp]
theorem agreesOff_done (i : Party) (owners : PartyDecoration Party TypeTree.done.{u})
    (σ τ : Profile TypeTree.done.{u}) : AgreesOff i .done owners σ τ :=
  trivial

/-- At a node, a profile is a Nash equilibrium exactly when two conditions hold. No first
move, with any deviation of the owner below it, is better for the owner, and the profile
below the chosen move is a Nash equilibrium of that subtree. -/
theorem nash_node_iff [LE α] {X : Type u} {rest : X → TypeTree.{u}}
    {owners : PartyDecoration Party (.node X rest)}
    {pay : TypeTree.Path (.node X rest) → Party → α} {σ : Profile (.node X rest)} :
    Nash owners pay σ ↔
      (∀ y τ, AgreesOff owners.1 (rest y) (owners.2 y) (σ.2 y) τ →
        pay ⟨y, play (rest y) τ⟩ owners.1 ≤ pay ⟨σ.1, play (rest σ.1) (σ.2 σ.1)⟩ owners.1) ∧
      Nash (owners.2 σ.1) (fun p => pay ⟨σ.1, p⟩) (σ.2 σ.1) := by
  obtain ⟨j, owners⟩ := owners
  obtain ⟨x, σs⟩ := σ
  classical
  have deviate (i : Party) (y : X) (τ : Profile (rest y))
      (hτ : AgreesOff i (rest y) (owners y) (σs y) τ) (z : X) :
      AgreesOff i (rest z) (owners z) (σs z) (Function.update σs y τ z) := by
    by_cases hz : z = y
    · subst hz
      rwa [Function.update_self]
    · rw [Function.update_of_ne hz]
      exact agreesOff_refl i (rest z) (owners z) (σs z)
  refine ⟨fun h => ⟨fun y τ hτ => ?_, fun i τ hτ => ?_⟩, ?_⟩
  · have := h j ⟨y, Function.update σs y τ⟩ ⟨fun hj => absurd rfl hj, deviate j y τ hτ⟩
    simpa only [play_node, Function.update_self] using this
  · have := h i ⟨x, Function.update σs x τ⟩ ⟨fun _ => rfl, deviate i x τ hτ⟩
    simpa only [play_node, Function.update_self] using this
  · rintro ⟨hj, hx⟩ i ⟨y, τs⟩ ⟨hroot, hrest⟩
    simp only [play_node]
    by_cases hij : j = i
    · subst hij
      exact hj y (τs y) (hrest y)
    · obtain rfl := hroot hij
      exact hx i (τs x) (hrest x)

/-- In a game with no moves every profile is a Nash equilibrium. -/
@[simp]
theorem nash_done [Preorder α] (owners : PartyDecoration Party TypeTree.done.{u})
    (pay : TypeTree.Path TypeTree.done.{u} → Party → α) (σ : Profile TypeTree.done.{u}) :
    Nash owners pay σ :=
  fun _ _ _ => le_rfl

/-- In a game with no moves every profile is subgame perfect. -/
theorem subgamePerfect_done [Preorder α] (owners : PartyDecoration Party TypeTree.done.{u})
    (pay : TypeTree.Path TypeTree.done.{u} → Party → α) (σ : Profile TypeTree.done.{u}) :
    SubgamePerfect owners pay σ :=
  FreeM.Cursor.forall_pure_iff.2 fun _ _ _ => le_rfl

/-- A profile is subgame perfect exactly when it is a Nash equilibrium and its restriction
below every first move is subgame perfect. -/
theorem subgamePerfect_node_iff [LE α] {X : Type u} {rest : X → TypeTree.{u}}
    {owners : PartyDecoration Party (.node X rest)}
    {pay : TypeTree.Path (.node X rest) → Party → α} {σ : Profile (.node X rest)} :
    SubgamePerfect owners pay σ ↔
      Nash owners pay σ ∧ ∀ x, SubgamePerfect (owners.2 x) (fun p => pay ⟨x, p⟩) (σ.2 x) :=
  FreeM.Cursor.forall_liftBind_iff

/-! ## Backward induction -/

/-- A selection function at every node chooses a move from the value of each move. -/
abbrev Selection (α : Type w) (spec : TypeTree.{u}) : Type (max u w) :=
  TypeTree.Decoration (fun X => (X → α) → X) spec

/-- Every selection function chooses a move of maximal value. -/
def IsArgmax [LE α] : (spec : TypeTree.{u}) → Selection α spec → Prop
  | .done, _ => True
  | .node X rest, ⟨s, ss⟩ => (∀ (p : X → α) x, p x ≤ p (s p)) ∧ ∀ x, IsArgmax (rest x) (ss x)

/-- Choose a move of maximal value among the listed moves, or `x₀` when the list is
empty. -/
def argmaxOn [Preorder α] [DecidableLT α] {X : Type u} (xs : List X) (x₀ : X) (p : X → α) :
    X :=
  (xs.argmax p).getD x₀

theorem le_argmaxOn [LinearOrder α] {X : Type u} {xs : List X} {x : X} (x₀ : X) (p : X → α)
    (hx : x ∈ xs) : p x ≤ p (argmaxOn xs x₀ p) := by
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1
    (mt List.argmax_eq_none.1 (List.ne_nil_of_mem hx) : xs.argmax p ≠ none)
  rw [argmaxOn, hm]
  exact List.le_of_mem_argmax hx hm

/-- Backward induction solves every subtree below a node first. The node's owner then
chooses, by the node's selection function, a move valued by the owner's payoff from the
play below it. -/
def backward : (spec : TypeTree.{u}) → PartyDecoration Party spec →
    (TypeTree.Path spec → Party → α) → Selection α spec → Profile spec
  | .done, _, _, _ => ⟨⟩
  | .node _ rest, ⟨j, owners⟩, pay, ⟨s, ss⟩ =>
      let sub := fun x => backward (rest x) (owners x) (fun p => pay ⟨x, p⟩) (ss x)
      ⟨s (fun x => pay ⟨x, play (rest x) (sub x)⟩ j), sub⟩

/-- At a node, backward induction solves the subtrees and applies the node's selection
function to the owner's payoffs. -/
theorem backward_node {X : Type u} (rest : X → TypeTree.{u})
    (owners : PartyDecoration Party (.node X rest)) (pay : TypeTree.Path (.node X rest) → Party → α)
    (sel : Selection α (.node X rest)) :
    backward (.node X rest) owners pay sel =
      ⟨sel.1 (fun x => pay ⟨x, play (rest x)
          (backward (rest x) (owners.2 x) (fun p => pay ⟨x, p⟩) (sel.2 x))⟩ owners.1),
        fun x => backward (rest x) (owners.2 x) (fun p => pay ⟨x, p⟩) (sel.2 x)⟩ := by
  obtain ⟨_, _⟩ := owners
  obtain ⟨_, _⟩ := sel
  rw [backward]

/-- Maximizing selection functions make backward induction subgame perfect. -/
theorem subgamePerfect_backward [Preorder α] (spec : TypeTree.{u})
    (owners : PartyDecoration Party spec) (pay : TypeTree.Path spec → Party → α)
    (sel : Selection α spec) (hsel : IsArgmax spec sel) :
    SubgamePerfect owners pay (backward spec owners pay sel) := by
  induction spec with
  | done => exact subgamePerfect_done _ _ _
  | node X rest ih =>
    obtain ⟨j, owners⟩ := owners
    obtain ⟨s, ss⟩ := sel
    obtain ⟨hs, hss⟩ := hsel
    have hsub x := ih x (owners x) (fun p => pay ⟨x, p⟩) (ss x) (hss x)
    rw [backward_node, subgamePerfect_node_iff, nash_node_iff]
    refine ⟨⟨fun y τ hτ => ((hsub y).nash j τ hτ).trans ?_, (hsub _).nash⟩, hsub⟩
    exact hs (fun x =>
      pay ⟨x, play (rest x) (backward (rest x) (owners x) (fun p => pay ⟨x, p⟩) (ss x))⟩ j) y

/-- Finite nonempty move types admit a maximizing selection function at every node. The
proof uses that each move type is finite and nonempty, not its `Fintype` enumeration. -/
theorem exists_isArgmax [LinearOrder α] (spec : TypeTree.{u}) [hF : TypeTree.Fintype spec]
    [hN : TypeTree.Nonempty spec] : ∃ sel : Selection α spec, IsArgmax spec sel := by
  revert hF hN
  induction spec with
  | done => intro _ _; exact ⟨⟨⟩, trivial⟩
  | node X rest ih =>
    intro hF hN
    have := hF.rootFintype
    have := hN.rootNonempty
    choose s hs using fun p : X → α => Finite.exists_max p
    choose ss hss using fun x => @ih x (hF.rest x) (hN.rest x)
    exact ⟨⟨s, ss⟩, hs, hss⟩

/-- Kuhn's theorem: a finite game with nonempty move types has a subgame-perfect profile. -/
theorem exists_subgamePerfect [LinearOrder α] (spec : TypeTree.{u}) [TypeTree.Fintype spec]
    [TypeTree.Nonempty spec] (owners : PartyDecoration Party spec)
    (pay : TypeTree.Path spec → Party → α) : ∃ σ : Profile spec, SubgamePerfect owners pay σ :=
  let ⟨sel, hsel⟩ := exists_isArgmax (α := α) spec
  ⟨backward spec owners pay sel, subgamePerfect_backward spec owners pay sel hsel⟩

/-! ## Playing a profile through its players -/

/-- Each player follows its share of the profile, and together they play the profile's
play. -/
example [DecidableEq Party] (spec : TypeTree.{u})
    (owners : PartyDecoration Party spec) (σ : Profile spec) :
    play spec σ =
      (Id.run (InteractionOver.run owners
        (fun p => Multiparty.Broadcast.project p spec owners σ) (fun _ _ => PUnit.unit)
        Multiparty.Broadcast.deterministic)).1 :=
  (Multiparty.Broadcast.run_project spec owners σ).symm

/-! ## A single decision -/

/-- In a game with one move, a profile is a Nash equilibrium exactly when its move is optimal
for the move's owner. -/
theorem nash_single_iff [Preorder α] {X : Type u} (j : Party)
    (owners : ∀ _ : X, PartyDecoration Party TypeTree.done)
    (pay : TypeTree.Path (.node X fun _ => .done) → Party → α) (x : X)
    (σs : ∀ _ : X, Profile TypeTree.done) :
    Nash (spec := .node X fun _ => .done) ⟨j, owners⟩ pay ⟨x, σs⟩ ↔
      ∀ y, pay ⟨y, ⟨⟩⟩ j ≤ pay ⟨x, ⟨⟩⟩ j := by
  rw [nash_node_iff]
  exact ⟨fun h y => h.1 y ⟨⟩ trivial, fun h => ⟨fun y _ _ => h y, fun _ _ _ => le_rfl⟩⟩

/-! ## Two-stage games -/

/-- The two players of a two-stage game. -/
inductive Bargainer
  | proposer
  | responder
  deriving DecidableEq

/-- A proposer chooses an offer, then a responder chooses a reply whose type depends on the
offer. -/
abbrev twoStage (A : Type u) (B : A → Type u) : TypeTree.{u} :=
  .node A fun a => .node (B a) fun _ => .done

/-- The proposer owns the first node and the responder owns every second node. -/
def twoStageOwners (A : Type u) (B : A → Type u) : PartyDecoration Bargainer (twoStage A B) :=
  ⟨.proposer, fun _ => ⟨.responder, fun _ => ⟨⟩⟩⟩

/-- The profile of an offer and a complete reply policy, which also replies to offers that
are not made. -/
def ofPair {A : Type u} {B : A → Type u} (a : A) (r : (a : A) → B a) : Profile (twoStage A B) :=
  ⟨a, fun a' => ⟨r a', fun _ => ⟨⟩⟩⟩

/-- Every profile of a two-stage game is an offer with a complete reply policy. -/
def profileEquiv (A : Type u) (B : A → Type u) :
    Profile (twoStage A B) ≃ A × ((a : A) → B a) where
  toFun σ := (σ.1, fun a => (σ.2 a).1)
  invFun p := ofPair p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem play_ofPair {A : Type u} {B : A → Type u} (a : A) (r : (a : A) → B a) :
    play (twoStage A B) (ofPair a r) = ⟨a, r a, ⟨⟩⟩ := by
  simp only [ofPair, play_node, play_done]

/-- A two-stage profile is a Nash equilibrium exactly when no other offer is better for the
proposer against the reply policy, and no other reply to the offer made is better for the
responder. -/
theorem nash_twoStage_iff [LE α] {A : Type u} {B : A → Type u}
    (pay : TypeTree.Path (twoStage A B) → Bargainer → α) (a : A) (r : (a : A) → B a) :
    Nash (twoStageOwners A B) pay (ofPair a r) ↔
      (∀ a', pay ⟨a', r a', ⟨⟩⟩ .proposer ≤ pay ⟨a, r a, ⟨⟩⟩ .proposer) ∧
        ∀ b, pay ⟨a, b, ⟨⟩⟩ .responder ≤ pay ⟨a, r a, ⟨⟩⟩ .responder := by
  simp only [ofPair, twoStageOwners, nash_node_iff, play_node, play_done]
  refine ⟨fun ⟨hp, hr, _⟩ => ⟨fun a' => ?_, fun b => hr b ⟨⟩ trivial⟩,
    fun ⟨hp, hr⟩ => ⟨fun a' ⟨b, _⟩ ⟨hb, _⟩ => ?_, fun b _ _ => hr b, fun i _ _ => ?_⟩⟩
  · exact hp a' ⟨r a', fun _ => ⟨⟩⟩ ⟨fun _ => rfl, fun _ => trivial⟩
  · obtain rfl := hb nofun
    exact hp a'
  · cases i
    exacts [hp a, hr (r a)]

/-- A two-stage profile is subgame perfect exactly when two conditions hold. The offer is
optimal for the proposer against the reply policy, and the policy gives a best reply to every
offer, made or not. -/
theorem subgamePerfect_twoStage_iff [Preorder α] {A : Type u} {B : A → Type u}
    (pay : TypeTree.Path (twoStage A B) → Bargainer → α) (a : A) (r : (a : A) → B a) :
    SubgamePerfect (twoStageOwners A B) pay (ofPair a r) ↔
      (∀ a', pay ⟨a', r a', ⟨⟩⟩ .proposer ≤ pay ⟨a, r a, ⟨⟩⟩ .proposer) ∧
        ∀ a' b, pay ⟨a', b, ⟨⟩⟩ .responder ≤ pay ⟨a', r a', ⟨⟩⟩ .responder := by
  rw [subgamePerfect_node_iff, nash_twoStage_iff]
  simp only [ofPair, twoStageOwners, subgamePerfect_node_iff, nash_node_iff, play_done,
    agreesOff_done, nash_done, subgamePerfect_done, true_implies, implies_true, and_true]
  exact ⟨fun ⟨⟨hp, _⟩, hr⟩ => ⟨hp, fun a' b => hr a' b ⟨⟩⟩,
    fun ⟨hp, hr⟩ => ⟨⟨hp, hr a⟩, fun a' b _ => hr a' b⟩⟩

/-- In a game with one move, backward induction applies the selection function to the
owner's payoff. -/
theorem backward_single {X : Type u} (j : Party)
    (pay : TypeTree.Path (.node X fun _ => .done) → Party → α) (s : (X → α) → X) :
    backward (.node X fun _ => .done) ⟨j, fun _ => ⟨⟩⟩ pay ⟨s, fun _ => ⟨⟩⟩ =
      ⟨s fun x => pay ⟨x, ⟨⟩⟩ j, fun _ => ⟨⟩⟩ := by
  rw [backward_node]
  rfl

/-- On a two-stage game, backward induction chooses a best reply to every offer, then the
offer that is best for the proposer against those replies. -/
theorem backward_twoStage {A : Type u} {B : A → Type u}
    (pay : TypeTree.Path (twoStage A B) → Bargainer → α) (s : (A → α) → A)
    (ss : ∀ a, (B a → α) → B a) :
    backward (twoStage A B) (twoStageOwners A B) pay ⟨s, fun a => ⟨ss a, fun _ => ⟨⟩⟩⟩ =
      ofPair (s fun a => pay ⟨a, ss a (fun b => pay ⟨a, b, ⟨⟩⟩ .responder), ⟨⟩⟩ .proposer)
        (fun a => ss a fun b => pay ⟨a, b, ⟨⟩⟩ .responder) := by
  simp only [twoStageOwners, backward_node, play_node, ofPair]
  rfl

/-! ## Splitting four coins

A captain offers a mate one or two of four coins. If the mate accepts, the coins are split as
offered; if the mate rejects, both get nothing. -/

namespace FourCoins

/-- The captain's offer to the mate. -/
inductive Offer
  | one
  | two
  deriving DecidableEq, Inhabited, Repr

instance instFintypeOffer : Fintype Offer where
  elems := {.one, .two}
  complete x := by cases x <;> decide

/-- What the mate would do after each offer, whether or not the offer is made. -/
structure Policy where
  /-- Whether the mate accepts one coin. -/
  acceptOne : Bool
  /-- Whether the mate accepts two coins. -/
  acceptTwo : Bool
  deriving DecidableEq

/-- The mate's reply to an offer. -/
@[expose] def Policy.reply (r : Policy) : Offer → Bool
  | .one => r.acceptOne
  | .two => r.acceptTwo

/-- The game: the captain offers, then the mate accepts or rejects. -/
abbrev game : TypeTree := twoStage Offer fun _ => Bool

/-- Acceptance pays the proposed split; rejection pays nothing. -/
def pay (p : TypeTree.Path game) : Bargainer → Int
  | .proposer => if p.2.1 then (match p.1 with | .one => 3 | .two => 2) else 0
  | .responder => if p.2.1 then (match p.1 with | .one => 1 | .two => 2) else 0

/-- Three of the eight profiles are Nash equilibria. -/
theorem nash_iff (a : Offer) (r : Policy) :
    Nash (twoStageOwners Offer fun _ => Bool) pay (ofPair a r.reply) ↔
      (a, r) ∈ [(.one, ⟨true, false⟩), (.one, ⟨true, true⟩), (.two, ⟨false, true⟩)] := by
  rw [nash_twoStage_iff]
  obtain ⟨one, two⟩ := r
  cases a <;> cases one <;> cases two <;> decide

/-- Only one profile is subgame perfect: offer one coin, and accept every offer. -/
theorem subgamePerfect_iff (a : Offer) (r : Policy) :
    SubgamePerfect (twoStageOwners Offer fun _ => Bool) pay (ofPair a r.reply) ↔
      (a, r) = (.one, ⟨true, true⟩) := by
  rw [subgamePerfect_twoStage_iff]
  obtain ⟨one, two⟩ := r
  cases a <;> cases one <;> cases two <;> decide

/-- Maximizing selections over the listed moves of each node. -/
def selection : Selection Int game :=
  ⟨argmaxOn [.one, .two] .one, fun _ => ⟨argmaxOn [false, true] false, fun _ => ⟨⟩⟩⟩

theorem isArgmax_selection : IsArgmax game selection :=
  ⟨fun p x => le_argmaxOn _ p (by cases x <;> simp),
    fun _ => ⟨fun p x => le_argmaxOn _ p (by cases x <;> simp), fun _ => trivial⟩⟩

/-- Backward induction offers one coin and accepts every offer. -/
theorem backward_eq :
    profileEquiv _ _ (backward game (twoStageOwners Offer fun _ => Bool) pay selection) =
      (.one, fun _ => true) := by
  rw [selection, backward_twoStage]
  refine Prod.ext (by decide) (funext fun o => ?_)
  cases o <;> decide

end FourCoins

end PolyFunExamples.SequentialGames
