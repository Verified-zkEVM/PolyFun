/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.TwoParty.Lens.Signature
public import PolyFun.PFunctor.Free.WP.Selected

/-!
# A tree of transcripts over a protocol with roles: regression tests

A protocol is a program over an interface `P` with a lens into
`Interaction.TwoParty.Lens.rolePoly`, which gives each request an owner. `transcriptDisplay l k`
marks one move at a request of the sender and `k a` moves at a request `a` of the receiver. Its
selected trees are the trees of transcripts of the protocol, and the leaves of a tree are its
transcripts.

* The game reading at one request is an existential at the sender and a set of `k a` moves at
  the receiver, for every lens.
* A protocol with a commitment, a challenge and a response. A tree with two challenges is one
  commitment, two challenges and a response to each. Its leaves are two transcripts with the
  same commitment. A tree of accepting transcripts exists exactly when some commitment has
  accepting responses to two different challenges.
* Two rounds in sequence. A tree of the composite is a tree of the first round whose leaves hold
  trees of the second (`PFunctor.Display.Selected.appendEquiv`).
-/

@[expose] public section

namespace PolyFunTest.TranscriptTree

open PFunctor PFunctor.Display PFunctor.FreeM Interaction.TwoParty Interaction.TwoParty.Lens

universe uA uB

/-! ## The display of a tree of transcripts -/

section Display

variable {P : PFunctor.{uA, uB}}

/-- One move for the sender, and `k a` moves at `a` for the receiver. -/
def roleDisplay (k : P.A → ℕ) : Role → Display.{uA, uB, uB, 0} P
  | .sender => single P
  | .receiver => subsetsOfCard k

/-- The display of a tree of transcripts: one move at a request of the sender, and `k a` moves
at a request `a` of the receiver. -/
def transcriptDisplay (l : PFunctor.Lens P rolePoly.{uB}) (k : P.A → ℕ) :
    Display.{uA, uB, uB, 0} P where
  position a := (roleDisplay k (owner l a)).position a
  direction a := (roleDisplay k (owner l a)).direction a

theorem containsMarked_transcriptDisplay (l : PFunctor.Lens P rolePoly.{uB}) (k : P.A → ℕ)
    (a : P.A) (G : Set (P.B a)) :
    (transcriptDisplay l k).ContainsMarked a G ↔
      (roleDisplay k (owner l a)).ContainsMarked a G :=
  Iff.rfl

/-- At a request of the sender, some move continues. -/
theorem toOpSpec_transcriptDisplay_sender (l : PFunctor.Lens P rolePoly.{uB}) (k : P.A → ℕ)
    (a : P.A) (h : owner l a = .sender) (post : P.B a → Prop) :
    (transcriptDisplay l k).toOpSpec a post ↔ ∃ b, post b := by
  rw [toOpSpec_apply_iff, containsMarked_transcriptDisplay, h]
  exact containsMarked_single_iff a _

/-- At a request `a` of the receiver, a set of `k a` moves continues. -/
theorem toOpSpec_transcriptDisplay_receiver (l : PFunctor.Lens P rolePoly.{uB}) (k : P.A → ℕ)
    (a : P.A) (h : owner l a = .receiver) (post : P.B a → Prop) :
    (transcriptDisplay l k).toOpSpec a post ↔
      ∃ s : Finset (P.B a), s.card = k a ∧ ∀ b ∈ s, post b := by
  rw [toOpSpec_apply_iff, containsMarked_transcriptDisplay, h]
  exact containsMarked_subsetsOfCard_iff k a _

end Display

/-! ## A commitment, a challenge and a response -/

/-- The three requests of the protocol. -/
inductive Step where
  | commit
  | challenge
  | respond

/-- Two commitments, three challenges and two responses. -/
abbrev Sigma : PFunctor.{0, 0} :=
  ⟨Step, fun
    | .commit => Fin 2
    | .challenge => Fin 3
    | .respond => Fin 2⟩

/-- The sender commits and responds, and the receiver challenges. -/
def roles : Step → Role
  | .commit => .sender
  | .challenge => .receiver
  | .respond => .sender

/-- A commitment, a challenge and a response. -/
abbrev Transcript : Type :=
  Fin 2 × Fin 3 × Fin 2

/-- One round, which returns its transcript. -/
def sigma : FreeM Sigma Transcript :=
  FreeM.liftBind Step.commit fun a => FreeM.liftBind Step.challenge fun e =>
    FreeM.liftBind Step.respond fun z => pure (a, e, z)

/-- Trees of transcripts with two challenges. -/
abbrev D : Display.{0, 0, 0, 0} Sigma :=
  transcriptDisplay (ofRoles roles) fun _ => 2

/-- The commitment `1`, the challenges `0` and `2`, and the responses `0` to the challenge `0`
and `1` to the challenge `2`. -/
def pair : Selected D (fun _ => PUnit.{1}) sigma :=
  ⟨(1 : Fin 2), fun _ _ => ⟨⟨{0, 2}, by decide⟩, fun e _ =>
    ⟨(if e = 0 then 0 else 1 : Fin 2), fun _ _ => ⟨⟨⟩⟩⟩⟩⟩

-- Every transcript of the tree has the commitment `1`.
example (l : Selected.Leaf _ _ sigma pair) :
    (output sigma (Selected.Leaf.path _ _ sigma pair l)).1 = 1 := by
  obtain ⟨a, ⟨ha⟩, _⟩ := l
  exact ha

-- Its two transcripts.
example :
    output sigma (Selected.Leaf.path _ _ sigma pair
      ⟨(1 : Fin 2), ⟨rfl⟩, (0 : Fin 3), ⟨by decide⟩, (0 : Fin 2), ⟨rfl⟩, ⟨⟩⟩) = (1, 0, 0) :=
  rfl

example :
    output sigma (Selected.Leaf.path _ _ sigma pair
      ⟨(1 : Fin 2), ⟨rfl⟩, (2 : Fin 3), ⟨by decide⟩, (1 : Fin 2), ⟨rfl⟩, ⟨⟩⟩) = (1, 2, 1) :=
  rfl

/-- A tree of accepting transcripts with two challenges exists exactly when some commitment has
accepting responses to two different challenges. -/
example (accept : Transcript → Prop) :
    Nonempty (Selected D (fun tr => PLift (accept tr)) sigma) ↔
      ∃ a e e', e ≠ e' ∧ (∃ z, accept (a, e, z)) ∧ ∃ z', accept (a, e', z') := by
  rw [← wpFold_toOpSpec_iff]
  change (D.toOpSpec Step.commit fun a => D.toOpSpec Step.challenge fun e =>
    D.toOpSpec Step.respond fun z => accept (a, e, z)) ↔ _
  simp only [toOpSpec_transcriptDisplay_sender (ofRoles (P := Sigma) roles) _ Step.commit rfl,
    toOpSpec_transcriptDisplay_sender (ofRoles (P := Sigma) roles) _ Step.respond rfl,
    toOpSpec_transcriptDisplay_receiver (ofRoles (P := Sigma) roles) _ Step.challenge rfl]
  constructor
  · rintro ⟨a, s, hs, h⟩
    obtain ⟨e, e', hne, rfl⟩ := Finset.card_eq_two.1 hs
    exact ⟨a, e, e', hne, h e (by simp), h e' (by simp)⟩
  · rintro ⟨a, e, e', hne, h, h'⟩
    refine ⟨a, {e, e'}, Finset.card_pair hne, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact h
    · rw [Finset.mem_singleton.1 hx]
      exact h'

/-! ## Two rounds in sequence -/

/-- The second round after a path of the first: it returns both transcripts. -/
def second (p : Path sigma) : FreeM Sigma (Transcript × Transcript) :=
  (fun tr => (output sigma p, tr)) <$> sigma

/-- A tree of accepting transcripts of two rounds exists exactly when the first round has a
tree each of whose leaves holds a tree of accepting transcripts of the second round. -/
example (accept : Transcript × Transcript → Prop) :
    Nonempty (Selected D (fun x => PLift (accept x)) (FreeM.append sigma second)) ↔
      Nonempty (Selected D
        (fun p : Path sigma => Selected D (fun x => PLift (accept x)) (second p))
        (withPath sigma)) :=
  (Selected.appendEquiv D _ sigma second).nonempty_congr

end PolyFunTest.TranscriptTree
