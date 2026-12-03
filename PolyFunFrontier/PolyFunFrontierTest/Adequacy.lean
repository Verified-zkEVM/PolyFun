/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunFrontier.Realizability.Adequacy
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling

/-!
# Machine adequacy on a coin

A one-coin machine, built by hand, satisfies every hypothesis of `PolyRun.isPPTOn` at once: its
handler draws a fair bit, its states are optional bits, and its run makes one query. The adequacy
theorem then gives the uniform PPT certificate of the coin program. The example fails if the
hypotheses of `PolyRun.isPPTOn` stop being jointly satisfiable by a finite machine, for instance if
a hypothesis demands a bound that no run of one query meets.
-/

public section

namespace PolyFunFrontierTest.Adequacy

open PFunctor PFunctor.DynSystem PFunctor.DynSystem.DynComputation Turing.MultiTapeTM
open Cslib Cslib.Probability

/-! ## One fair coin -/

abbrev Coin := monomial Unit Bool

/-- The handler that answers the coin's only request with a fair bit. -/
noncomputable def fair : Handler ProbComp Coin where
  toFun _ := ProbComp.uniform Bool

/-- The coin program asks once and returns the answer. -/
def coinProgram (_ : Unit) : Coin.FreeM Bool := FreeM.lift ()

/-- The coin machine waits at `none` and has returned the bit `b` at `some b`. -/
def coinMachine : DynComputation Coin Unit Bool where
  State := Option Bool
  toDynSystem :=
    (fun
      | none => Sum.inl ()
      | some bit => Sum.inr bit) ⇆
    fun
      | none => fun bit => some bit
      | some _ => PEmpty.elim
  init _ := none

/-- Relate the machine's states to the residual programs. -/
inductive CoinResidual : Option Bool → Coin.FreeM Bool → Prop
  | start : CoinResidual none (coinProgram ())
  | done (bit : Bool) : CoinResidual (some bit) (FreeM.pure bit)

theorem coinImplements : coinMachine.Implements coinProgram := by
  refine implements_of_isSimulation coinMachine coinProgram CoinResidual
    { expose_eq := ?_, update_rel := ?_ } fun _ => .start
  · intro state residual related
    cases related <;> rfl
  · intro state residual related direction
    cases related with
    | start => exact .done direction
    | done => exact PEmpty.elim direction

/-- An index is encoded by its answer bit. -/
def coinIndex : Coin.Idx ↪ List Bool :=
  ⟨fun index => [index.2], by
    rintro ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩ h
    cases h
    rfl⟩

def coinBoundary : Boundary StepClass.multiTapePolyTime Coin Unit Bool :=
  ⟨encUnit, encBool, encUnit, coinIndex⟩

instance coinMachine.instFiniteState : Finite coinMachine.State :=
  inferInstanceAs (Finite (Option Bool))

instance instFiniteCoinIdx : Finite Coin.Idx := inferInstanceAs (Finite (Σ _ : Unit, Bool))

/-- Every map out of the finite state and index types is computed by a lookup machine. -/
def coinRealization : Realization StepClass.multiTapePolyTime coinBoundary where
  machine := coinMachine
  state := encOption encBool
  init_mem := ComputableInPolyTime.const none
  head_mem := ComputableInPolyTime.of_finite _
  update_mem := ComputableInPolyTime.of_finite _

/-- The coin run takes one round, and every state is encoded in at most two bits. -/
def coinRun : PolyRun StepClass.multiTapePolyTime coinBoundary
    fun position answer => answer ∈ (ProbComp.eval (fair position)).support where
  toRealization := coinRealization
  rounds _ := 1
  resolves _ _ _ := trivial
  rounds_poly := ⟨1, 0, fun _ => le_rfl⟩
  space _ := 2
  space_le _ state _ := by
    change (encOption encBool state).length ≤ 2
    rcases state with _ | _ <;> simp
  space_poly := ⟨2, 0, fun _ => le_rfl⟩

/-- The fair coin is strict PPT at the boundary's position and index encodings. -/
theorem fair_isPPTOn : IsPPTOn encUnit coinIndex fun position =>
    (fun answer => (⟨position, answer⟩ : Coin.Idx)) <$> fair position :=
  (isPPTOn_uniform_bool encUnit).map_with (ComputableInPolyTime.of_finite _)

/-- The coin program, handled by the fair coin, is strict PPT by machine adequacy. -/
theorem coinProgram_isPPTOn :
    IsPPTOn encUnit encBool fun input => (coinProgram input).liftM fair :=
  PolyRun.isPPTOn (bd := coinBoundary) fair fair_isPPTOn coinRun coinImplements

end PolyFunFrontierTest.Adequacy
