/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Dynamical.Responder
public import PolyFun.PFunctor.Dynamical.DynComputation.Bounded
public import PolyFun.PFunctor.Dynamical.Combinators
public import PolyFun.PFunctor.Lens.Duoidal
public import ToCslib.Control.Monad.Iterate

/-!
# Games: challengers wired against adversaries along evaluation

A **game** pairs a challenger over the internal hom `q ⊸ r` with an adversary playing `q`.
Wiring them along the evaluation lens `Lens.eval : (q ⊸ r) ⊗ q ⟹ r` gives a single system
over `r` (Niu and Spivak [NS24], equation (4.88)). When the challenger is a `Responder`
(`r = y`), the game runs autonomously. The adversary queries and the responder answers
deterministically. The game bundles the dynamics. To score a closed run, read its state.
To expose a Boolean score at each step as a Moore output, take `r := Bool y^ PUnit`.

The monadic runners drive a system with either a stateless handler in `m` or a stateful
handler in `StateT σ m`. The stateful runner pairs the handler state with the machine state,
with the handler state first. In a lawful monad, lifting along `StateT.lift` recovers the
stateless run and leaves the handler state unchanged. At `m := Id`, running against a
responder's stateful handler recovers the closed game's state iterates. For a
`DynComputation` that exposes a query with positive fuel, `DynComputation.runWith_query_succ_stateT`
handles that query. It passes the answer, updated handler state, and remaining fuel to the
residual computation. The query hypothesis excludes returned states, which have no query
transition. See `PolyFun/PFunctor/Dynamical/DynComputation/Bounded.lean`.

Two-phase (commit-then-guess) games are built by substitution. `Lens.eval₂` runs two
evaluations in sequence after reshuffling along the duoidal interchange `Lens.duoidalLens`
(Niu and Spivak, Eq 6.86). `DynSystem.orderPair` orders two single-phase adversaries into a
`q₁ ◃ q₂` player along `Lens.orderingLens` (Ex 6.85), and `DynSystem.game₂` wires a two-phase
challenger against a two-phase adversary. `Lens.compOuter`, `Lens.compInner`, and
`Lens.compPullback` (Ex 6.40) read off the parts of a lens into the two-phase challenger
interface.

## Main definitions

* `PFunctor.DynSystem.game`: a challenger over `q ⊸ r` wired against an adversary over `q`.
* `PFunctor.DynSystem.closedGame`: a responder wired against an adversary, a closed system.
* `PFunctor.DynSystem.kleisliStep`, `PFunctor.DynSystem.kleisliIterate`: steps of a system
  against a stateless handler `Handler m q`.
* `PFunctor.DynSystem.stepWith`, `PFunctor.DynSystem.iterateWith`: steps of a system against a
  stateful handler, which threads its own state `σ`.
* `PFunctor.Lens.eval₂`: the two-phase evaluation lens.
* `PFunctor.DynSystem.orderPair`: two single-phase systems ordered into a two-phase system.
* `PFunctor.DynSystem.game₂`: a two-phase challenger wired against a two-phase adversary.

## Main statements

* `PFunctor.DynSystem.game_eq_uncurry`: if the challenger state, interface positions, and
  directions share a universe, the game is definitionally the uncurried challenger applied to
  the adversary. This is the tensor–hom adjunction applied to systems.
* `PFunctor.DynSystem.stepWith_lift`: in a lawful monad, a stateless handler lifted to `StateT`
  steps as `kleisliStep` does and leaves the handler state unchanged.
* `PFunctor.DynSystem.stepWith_toStateful`: at `m := Id`, a responder's stateful handler steps
  the closed game.
* `PFunctor.DynSystem.kleisliIterate_eq_iterateM`, `PFunctor.DynSystem.iterateWith_eq_iterateM`:
  in a lawful monad, the two runs are `Nat.iterateM` of their steps. They unfold at the first
  step, and `Nat.iterateM` at the last.

## References

Niu and Spivak [NS24]; see `REFERENCES.md`.
-/

@[expose] public section

universe u v uA uB uA₁ uB₁ uA₂ uB₂

namespace PFunctor

namespace DynSystem

/-! ## The game former -/

section Game

variable {S : Type u} {T : Type v} {q r : PFunctor.{uA, uB}}

/-- Wire a challenger over the internal hom `q ⊸ r` against an adversary playing
`q`, along the evaluation lens (Niu–Spivak (4.88), Ex 4.89): at each step the challenger
commits to a lens `q ⟹ r`, the adversary picks a `q`-position, and the composite
exposes the resulting `r`-position; the incoming `r`-direction is answered back
through the committed lens. The Kleisli runs below drive a system against a
monadic handler instead of a second system. -/
def game (chal : DynSystem S (q ⊸ r)) (adv : DynSystem T q) : DynSystem (S × T) r :=
  wire₂ (Lens.eval q r) chal adv

@[simp] theorem game_expose (chal : DynSystem S (q ⊸ r)) (adv : DynSystem T q)
    (s : S) (t : T) :
    (game chal adv).expose (s, t) = (chal.expose s).toFunA (adv.expose t) := rfl

@[simp] theorem game_update (chal : DynSystem S (q ⊸ r)) (adv : DynSystem T q)
    (s : S) (t : T) (d : r.B ((game chal adv).expose (s, t))) :
    (game chal adv).update (s, t) d
      = (chal.update s ⟨adv.expose t, d⟩,
          adv.update t ((chal.expose s).toFunB (adv.expose t) d)) := rfl

theorem game_eq_wire₂ (chal : DynSystem S (q ⊸ r)) (adv : DynSystem T q) :
    game chal adv = wire₂ (Lens.eval q r) chal adv := rfl

end Game

/-- The game former is evaluation of the uncurried challenger: wiring along
`Lens.eval` is the tensor–hom adjunction in dynamical clothing. Stated with the
challenger's state universe identified with the interface universes, as
`Lens.uncurry` requires. -/
theorem game_eq_uncurry {S : Type u} {T : Type v} {q r : PFunctor.{u, u}}
    (chal : DynSystem S (q ⊸ r)) (adv : DynSystem T q) :
    game chal adv = (Lens.uncurry chal ∘ₗ (Lens.id (selfMonomial S) ⊗ₗ adv) :
      Lens (selfMonomial S ⊗ selfMonomial T) r) := rfl

/-! ## Closed games -/

section Game

variable {S : Type u} {T : Type v} {q : PFunctor.{uA, uB}}

/-- Close a responder against an adversary: the `r = y` instance of `game` runs
autonomously, so the pair steps by "adversary queries, responder answers". Its step
is `stepWith` at `m := Id` against the responder's stateful handler
(`stepWith_toStateful`). A win condition is a state readout on the closed
run; for a Moore win bit, instantiate `game` at `r := Bool y^ PUnit` instead. -/
def closedGame (R : Responder S q) (adv : DynSystem T q) : Closed (S × T) :=
  game R adv

@[simp] theorem closedGame_step (R : Responder S q) (adv : DynSystem T q) (s : S) (t : T) :
    (closedGame R adv).step (s, t)
      = (R.next s (adv.expose t), adv.update t (R.answer s (adv.expose t))) := rfl

end Game

/-! ## Kleisli runs against monadic handlers -/

section Kleisli

variable {q : PFunctor.{uA, u}} {S σ : Type u} {m : Type u → Type v} [Monad m]

/-- One step of a system driven by a stateless monadic handler: the handler answers
the exposed position in `m`, and the system updates with the answer. -/
def kleisliStep (h : Handler m q) (A : DynSystem S q) (s : S) : m S :=
  (fun d => A.update s d) <$> h (A.expose s)

/-- `n` monadic steps of a system against a stateless handler, each one a
`kleisliStep`. -/
def kleisliIterate (h : Handler m q) (A : DynSystem S q) : ℕ → S → m S
  | 0, s => pure s
  | n + 1, s => kleisliStep h A s >>= kleisliIterate h A n

@[simp] theorem kleisliIterate_zero (h : Handler m q) (A : DynSystem S q) (s : S) :
    kleisliIterate h A 0 s = pure s := rfl

theorem kleisliIterate_succ (h : Handler m q) (A : DynSystem S q) (n : ℕ) (s : S) :
    kleisliIterate h A (n + 1) s = kleisliStep h A s >>= kleisliIterate h A n := rfl

/-- In a lawful monad, `kleisliIterate` is `Nat.iterateM` of `kleisliStep`. -/
theorem kleisliIterate_eq_iterateM [LawfulMonad m] (h : Handler m q) (A : DynSystem S q)
    (n : ℕ) (s : S) : kleisliIterate h A n s = Nat.iterateM n (kleisliStep h A) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      rw [kleisliIterate_succ, Nat.iterateM_succ_bind]
      exact bind_congr ih

/-- One step of a system driven by a *stateful* handler: the handler threads its
own state `σ` alongside the system's, handler state first in the pair. -/
def stepWith (h : Handler.Stateful m σ q) (A : DynSystem S q)
    (p : σ × S) : m (σ × S) :=
  (fun dt => (dt.2, A.update p.2 dt.1)) <$> h (A.expose p.2) p.1

/-- `n` steps of a system against a stateful handler, threading the handler
state. -/
def iterateWith (h : Handler.Stateful m σ q) (A : DynSystem S q) :
    ℕ → σ × S → m (σ × S)
  | 0, p => pure p
  | n + 1, p => stepWith h A p >>= iterateWith h A n

@[simp] theorem iterateWith_zero (h : Handler (StateT σ m) q) (A : DynSystem S q) (p : σ × S) :
    iterateWith h A 0 p = pure p := rfl

theorem iterateWith_succ (h : Handler (StateT σ m) q) (A : DynSystem S q) (n : ℕ) (p : σ × S) :
    iterateWith h A (n + 1) p = stepWith h A p >>= iterateWith h A n := rfl

/-- In a lawful monad, `iterateWith` is `Nat.iterateM` of `stepWith`. -/
theorem iterateWith_eq_iterateM [LawfulMonad m] (h : Handler.Stateful m σ q) (A : DynSystem S q)
    (n : ℕ) (p : σ × S) : iterateWith h A n p = Nat.iterateM n (stepWith h A) p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
      rw [iterateWith_succ, Nat.iterateM_succ_bind]
      exact bind_congr ih

/-- A stateless handler lifted into the state monad steps the system as
`kleisliStep` does and carries the handler state unchanged. -/
theorem stepWith_lift [LawfulMonad m] (h₀ : Handler m q) (A : DynSystem S q) (p : σ × S) :
    stepWith ⟨fun a => StateT.lift (h₀ a)⟩ A p
      = (fun s' => (p.1, s')) <$> kleisliStep h₀ A p.2 := by
  simp [stepWith, kleisliStep, StateT.lift]

/-- A lifted stateless handler runs as `kleisliIterate` does, carrying the
handler state unchanged. -/
theorem iterateWith_lift [LawfulMonad m] (h₀ : Handler m q) (A : DynSystem S q) (n : ℕ)
    (p : σ × S) :
    iterateWith ⟨fun a => StateT.lift (h₀ a)⟩ A n p
      = (fun s' => (p.1, s')) <$> kleisliIterate h₀ A n p.2 := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [iterateWith_succ, kleisliIterate_succ, stepWith_lift]
    simp only [bind_map_left, map_bind]
    exact bind_congr fun s' => ih (p.1, s')

/-- Running a system against a responder's stateful handler is stepping the
closed game: `stepWith` at `m := Id` is `closedGame`'s step. -/
theorem stepWith_toStateful (R : Responder σ q) (A : DynSystem S q) (p : σ × S) :
    stepWith (m := Id) R.toStateful A p = (closedGame R A).step p := rfl

/-- After `n` steps in `Id`, running against a responder's stateful handler gives
the closed game's `n`-th state iterate. -/
theorem iterateWith_toStateful (R : Responder σ q) (A : DynSystem S q) (n : ℕ) (p : σ × S) :
    iterateWith (m := Id) R.toStateful A n p = pure ((closedGame R A).iterate p n) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    change iterateWith (m := Id) R.toStateful A n (stepWith (m := Id) R.toStateful A p) = _
    rw [stepWith_toStateful, ih]
    rfl

end Kleisli

end DynSystem

/-! ## Two-phase games

Commit-then-guess games by substitution: the challenger plays
`(q₁ ⊸ r₁) ◃ (q₂ ⊸ r₂)`, a phase-one responder lens whose continuation, fed the
phase-one transcript, is a phase-two responder lens. The adversary plays
`q₁ ◃ q₂`. -/

namespace Lens

/-- The **two-phase evaluation wiring**: reshuffle a two-phase challenger against
a two-phase adversary along the duoidal interchange `duoidalLens` (Niu–Spivak
Eq 6.86), so the phase-one pair and phase-two pair each meet in an evaluation
lens (4.88), run in sequence. -/
def eval₂ (q₁ r₁ q₂ r₂ : PFunctor.{uA, uB}) :
    Lens (((q₁ ⊸ r₁) ◃ (q₂ ⊸ r₂)) ⊗ (q₁ ◃ q₂)) (r₁ ◃ r₂) :=
  (eval q₁ r₁ ◃ₗ eval q₂ r₂) ∘ₗ duoidalLens (q₁ ⊸ r₁) (q₂ ⊸ r₂) q₁ q₂

end Lens

namespace DynSystem

section OrderPair

variable {T₁ : Type u} {T₂ : Type v} {q₁ : PFunctor.{uA₁, uB₁}} {q₂ : PFunctor.{uA₂, uB₂}}

/-- Order two systems into a single two-phase system along `Lens.orderingLens`
(Niu–Spivak Ex 6.85): the pair plays `q₁ ◃ q₂`, phase one first. **The second
phase cannot see the first phase's answer within one composite step**: the two
phases come from the simultaneous product `tensor`, and the ordering lens
makes the phase-two position constant in the phase-one direction. A second
phase that adapts within the step (for example, a guesser that reads the commit
phase's answer) must instead be built directly as a system over `q₁ ◃ q₂`. -/
def orderPair (A₁ : DynSystem T₁ q₁) (A₂ : DynSystem T₂ q₂) :
    DynSystem (T₁ × T₂) (q₁ ◃ q₂) :=
  wrap (Lens.orderingLens q₁ q₂) (A₁.tensor A₂)

@[simp] theorem orderPair_expose (A₁ : DynSystem T₁ q₁) (A₂ : DynSystem T₂ q₂)
    (st : T₁ × T₂) :
    (orderPair A₁ A₂).expose st = ⟨A₁.expose st.1, fun _ => A₂.expose st.2⟩ := rfl

@[simp] theorem orderPair_update (A₁ : DynSystem T₁ q₁) (A₂ : DynSystem T₂ q₂)
    (st : T₁ × T₂) (d : (q₁ ◃ q₂).B ((orderPair A₁ A₂).expose st)) :
    (orderPair A₁ A₂).update st d = (A₁.update st.1 d.1, A₂.update st.2 d.2) := rfl

end OrderPair

section Game₂

variable {S : Type u} {T : Type v} {q₁ r₁ q₂ r₂ : PFunctor.{uA, uB}}

/-- Wire a two-phase challenger against a two-phase adversary along
`Lens.eval₂`: commit phase, then guess phase, exposed on the outer interface
`r₁ ◃ r₂`. The challenger's interface has the direct composite-lens accessors
`compOuter`, `compInner`, and `compPullback` (Niu–Spivak Ex 6.40) as its
elimination rules. -/
def game₂ (chal : DynSystem S ((q₁ ⊸ r₁) ◃ (q₂ ⊸ r₂))) (adv : DynSystem T (q₁ ◃ q₂)) :
    DynSystem (S × T) (r₁ ◃ r₂) :=
  wire₂ (Lens.eval₂ q₁ r₁ q₂ r₂) chal adv

end Game₂

end DynSystem

end PFunctor
