/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

/-!
# Sender and receiver roles

This file defines the role type of two-party protocols. A role marks which side acts at a node:
the sender chooses the move and the receiver observes it. Each role determines two node shapes,
one for the focal party and one for its environment, and one round of interaction pairs them.

## Main definitions

* `Interaction.TwoParty.Role`: the two roles, `sender` and `receiver`.
* `Interaction.TwoParty.Role.swap`: exchange sender and receiver.
* `Interaction.TwoParty.Role.Action`: the node shape of the focal party for a given role.
* `Interaction.TwoParty.Role.Dual`: the node shape of the environment for a given role.
* `Interaction.TwoParty.Role.interact`: run one round by pairing an `Action` with the matching
  `Dual`.
-/

public section

universe u

namespace Interaction
namespace TwoParty

/-- Which side speaks at a protocol node: sender (proposes a move) or receiver (observes). -/
inductive Role where
  | sender
  | receiver

namespace Role

/-- Exchange sender and receiver (duality on the role type). -/
@[expose]
def swap : Role → Role
  | .sender => .receiver
  | .receiver => .sender

@[simp] theorem swap_sender : swap .sender = .receiver := rfl

@[simp] theorem swap_receiver : swap .receiver = .sender := rfl

/-- Exchanging sender and receiver twice is the identity. -/
@[simp, grind =]
theorem swap_swap (r : Role) : r.swap.swap = r := by cases r <;> rfl

/-- Focal party's action type: when acting, the focal party may use effects to
choose the next move itself; when observing, it responds to any received move. -/
@[expose]
def Action (role : Role) (m : Type u → Type u) (X : Type u) (Cont : X → Type u) : Type u :=
  match role with
  | .sender => m ((x : X) × Cont x)
  | .receiver => (x : X) → m (Cont x)

/-- Environment / dual view: sender branch observes the chosen move and may
continue effectfully; receiver branch samples the move and continuation. -/
@[expose]
def Dual (role : Role) (m : Type u → Type u) (X : Type u) (Cont : X → Type u) : Type u :=
  match role with
  | .sender => (x : X) → m (Cont x)
  | .receiver => m ((x : X) × Cont x)

/-- Run one round: pair an `Action` with the matching `Dual` and continue in `k`. -/
def interact {m : Type u → Type u} [Monad m] {X : Type u}
    {ACont DCont : X → Type u} {Result : Type u} :
    (role : Role) → role.Action m X ACont → role.Dual m X DCont →
    ((x : X) → ACont x → DCont x → m Result) → m Result
  | .sender, mAction, dualFn, k => do
      let ⟨x, cont⟩ ← mAction
      let dualCont ← dualFn x
      k x cont dualCont
  | .receiver, recvFn, mDual, k => do
      let ⟨x, dualCont⟩ ← mDual
      let cont ← recvFn x
      k x cont dualCont

end Role
end TwoParty
end Interaction
