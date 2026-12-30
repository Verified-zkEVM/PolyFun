/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Configuration
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeFinitePrimitives
-- frontier: CslibFrontier.Tactic.PolyTime

public import PolyFunFrontier.Realizability.Adequacy.OracleClock
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeFinitePrimitives
import CslibFrontier.Tactic.PolyTime

/-!
# The converse of oracle adequacy

Oracle adequacy turns a derivation into cslib-frontier's `IsOraclePPTOn`. This module proves the
converse: every `IsOraclePPTOn` program has the interaction law of a program derived over the
clocked oracle interface and relabelled along `clockLens`.

The certificate of an oracle PPT program is a finite-control machine with a polynomial clock.
cslib-frontier runs it, for exactly as many steps as the clock, as a loop of one step on finite
configurations that cuts every reply to the clock (`finiteRunFrom_take_runOracle`). Each step is
a fair coin, a lookup in the machine's table, and either a local step on the tapes or one query.
`clockStep` is that step over the clocked interface: the coin is the interface's coin, and the
query is a call whose budget is the clock. `clockRun` is the loop followed by reading the output
tape, and relabelled along `clockLens` it is the machine's run (`mapLens_clockRun`).

The step is derived with PolyFun's rules: a branch on whether the machine has halted, the coin,
and a branch on whether the table's action is a query. The table lookup is one polynomial-time
function of finitely many symbols. The derivation holds on the configurations reached in fewer
steps than the clock, whose encodings cslib-frontier's `FiniteConfig.SpaceBound` bounds; the loop
is derived by the counted loop rule with that bound as its invariant.

## Main definitions

* `PFunctor.DynSystem.DynComputation.clockStep`: one step of a clocked oracle machine over the
  clocked interface.
* `PFunctor.DynSystem.DynComputation.clockRun`: the clocked interpreter loop and its output.

## Main statements

* `PFunctor.DynSystem.DynComputation.mapLens_clockStep`,
  `PFunctor.DynSystem.DynComputation.mapLens_clockRun`: relabelled along `clockLens`, the clocked
  step is cslib-frontier's finite step with replies cut to the budget, and the clocked loop is the
  machine's run.
* `PFunctor.DynSystem.DynComputation.isPolyRealizableOn_clockStep`,
  `PFunctor.DynSystem.DynComputation.isPolyRealizableWithSilentOn_clockRun`: the clocked step on
  configurations within the space bound, and the clocked loop on every input, are derived.
* `PFunctor.DynSystem.DynComputation.exists_clockedDerivation_of_isOraclePPTOn`: **the converse
  of oracle adequacy.** Every oracle PPT program has the interaction law of a program derived over
  the clocked interface and relabelled along `clockLens`.
* `PFunctor.DynSystem.DynComputation.exists_polyRun_of_isOraclePPTOn`: the converse at runs, with
  the premises of `PolyRun.isOraclePPTOn`.
* `PFunctor.DynSystem.DynComputation.exists_coinRequests_of_isOraclePPTOn`: an oracle PPT
  representative with the same law that asks the operation `none` for its coins.
-/

@[expose] public section

open Turing Turing.MultiTapeTM Turing.MultiTapeMachine

namespace PFunctor.DynSystem.DynComputation

open Cslib Cslib.Probability StepClass

variable {α : Type} {k : ℕ} {Control Operation : Type}

/-! ## The clocked interpreter -/

section Interpreter

variable [DecidableEq Operation] (machine : MultiTapePTM k Bool Control Operation)

/-- One step of a clocked oracle machine over the clocked interface, with reply budget `fuel`. A
halted configuration stays. A running one flips the interface's coin and takes the action the table
gives: a local step on the tapes, or a call on the channel's pending request that reads at most
`fuel` bits of the reply, which the channel then receives. -/
def clockStep (fuel : ℕ) (cfg : FiniteConfig k Bool Control Operation) :
    FreeM (clockedOracle Operation) (FiniteConfig k Bool Control Operation) :=
  match cfg.tapes.state with
  | none => pure cfg
  | some control => do
    let bit ← FreeM.lift (P := clockedOracle Operation) (Sum.inl ())
    match machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols
        bit with
    | .step action symbol move => pure (cfg.step action symbol move)
    | .query channel next => do
      let reply ← FreeM.lift (P := clockedOracle Operation)
        (Sum.inr ((channel, (cfg.channels channel).1), fuel))
      pure (cfg.receive channel next reply)

/-- The clocked interpreter: `fuel` steps from the initial configuration on `word`, each with reply
budget `fuel`, then the output tape. -/
def clockRun (fuel : ℕ) (word : List Bool) : FreeM (clockedOracle Operation) (List Bool) :=
  (fun cfg : FiniteConfig k Bool Control Operation => cfg.tapes.output) <$>
    Nat.iterateM fuel (clockStep machine fuel) (FiniteConfig.init machine.initial word)

/-- Relabelled along `clockLens`, the clocked step is cslib-frontier's finite step with the fair
coin of `ProbComp.uniform Bool` and replies cut to the budget. -/
theorem mapLens_clockStep (fuel : ℕ) (cfg : FiniteConfig k Bool Control Operation) :
    (clockStep machine fuel cfg).mapLens clockLens =
      machine.finiteStep
        (fun choices => choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun op word => List.take fuel <$> ProbOracleComp.query (op, word)) cfg := by
  unfold clockStep MultiTapeMachine.finiteStep
  cases hstate : cfg.tapes.state with
  | none => rfl
  | some control =>
      simp only [FreeM.mapLens_bind', bind_map_left]
      congr 1 with bit : 1
      cases machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols
          bit with
      | step action symbol move => rfl
      | query channel next =>
          simp only [FreeM.mapLens_bind']
          rfl

/-- Relabelled along `clockLens`, `count` clocked steps are cslib-frontier's loop of `count` finite
steps. -/
theorem mapLens_iterateM_clockStep (fuel count : ℕ) (cfg : FiniteConfig k Bool Control Operation) :
    (Nat.iterateM count (clockStep machine fuel) cfg).mapLens clockLens =
      OracleComp.iterate count (machine.finiteStep
        (fun choices => choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
        (fun op word => List.take fuel <$> ProbOracleComp.query (op, word))) cfg := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [Nat.iterateM_succ, FreeM.mapLens_bind', ih, OracleComp.iterate_succ]
      simp only [mapLens_clockStep]

/-- Relabelled along `clockLens`, the clocked interpreter is the machine's run under the clock
`fuel`. -/
theorem mapLens_clockRun (fuel : ℕ) (word : List Bool) :
    (clockRun machine fuel word).mapLens clockLens = machine.runOracle fuel word := by
  rw [← MultiTapePTM.finiteRunFrom_take_runOracle, clockRun, FreeM.mapLens_map,
    mapLens_iterateM_clockStep]
  rfl

end Interpreter

/-! ## The derivation of the interpreter -/

section Derivation

variable (machine : MultiTapePTM k Bool Control Operation)

/-- What the transition table reads at a configuration with a coin: the control state, the input,
work and answer symbols, and the bit. -/
private abbrev Reading (k : ℕ) (Control Operation : Type) :=
  Option Control × Option Bool × (Fin k → Option Bool) × (Operation → Option Bool) × Bool

/-- The encoding of a reading, by its finite components. -/
private noncomputable abbrev readingEncoding (k : ℕ) (Control Operation : Type) [Finite Control]
    [Fintype Operation] : Reading k Control Operation ↪ List Bool :=
  encProd (encFinite (Option Control)) (encProd (encFinEnum (Option Bool))
    (encProd (encFinEnum (Fin k → Option Bool)) (encProd (encFinite (Operation → Option Bool))
      encBool)))

/-- The reading of a configuration with a coin. -/
private def reading (cfg : FiniteConfig k Bool Control Operation) (bit : Bool) :
    Reading k Control Operation :=
  (cfg.tapes.state, cfg.tapes.inputSymbol, cfg.tapes.workTapeSymbols, cfg.answerSymbols, bit)

/-- The action the table takes at a reading, and none at a halted one. -/
private def tableAction (r : Reading k Control Operation) :
    Option (MultiTapeMachine.Action k Bool Control Operation) :=
  r.1.map fun control => machine.tr control r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2

/-- Whether an action is a query. -/
private def isQueryAction : Option (MultiTapeMachine.Action k Bool Control Operation) → Bool
  | some (.query _ _) => true
  | _ => false

/-- The configuration after a local action, and the configuration itself otherwise. -/
private def localNext : Option (MultiTapeMachine.Action k Bool Control Operation) →
    FiniteConfig k Bool Control Operation → FiniteConfig k Bool Control Operation
  | some (.step action symbol move), cfg => cfg.step action symbol move
  | _, cfg => cfg

/-- The call of a query with budget `fuel`, and the coin otherwise. -/
private def queryPosition : Option (MultiTapeMachine.Action k Bool Control Operation) → ℕ →
    FiniteConfig k Bool Control Operation → (clockedOracle Operation).A
  | some (.query channel _), fuel, cfg => Sum.inr ((channel, (cfg.channels channel).1), fuel)
  | _, _, _ => Sum.inl ()

/-- The reply in an answer index of the clocked interface, and the empty word for a coin. -/
private def replyOf (index : (clockedOracle Operation).Idx) : List Bool :=
  (clockIndex index).elim (fun _ => []) Prod.snd

/-- The bit in an answer index of the clocked interface, and `false` for a reply. -/
private def bitOf (index : (clockedOracle Operation).Idx) : Bool :=
  (clockIndex index).elim id fun _ => false

/-- The configuration after a query receives the reply in an answer index, and the configuration
itself otherwise. -/
private def receiveNext [DecidableEq Operation] :
    Option (MultiTapeMachine.Action k Bool Control Operation) →
      FiniteConfig k Bool Control Operation → (clockedOracle Operation).Idx →
        FiniteConfig k Bool Control Operation
  | some (.query channel next), cfg, index => cfg.receive channel next (replyOf index)
  | _, cfg, _ => cfg

variable {input : α ↪ List Bool} {fuel : α → ℕ}

/-- The inputs of a step under which the step keeps the space bound: configurations reached in
fewer steps than the clock. -/
def clockStepDomain (input : α ↪ List Bool) (fuel : α → ℕ) :
    Set (α × FiniteConfig k Bool Control Operation) :=
  {x | ∃ steps < fuel x.1, FiniteConfig.SpaceBound (input x.1).length steps (fuel x.1) x.2}

private theorem computableInPolyTime_reading [Finite Control] [Fintype Operation] :
    ComputableInPolyTime (fun y : Bool × α × FiniteConfig k Bool Control Operation =>
      reading y.2.2 y.1) (encProd encBool (encProd input encFiniteConfig))
      (readingEncoding k Control Operation) := by
  unfold reading
  fun_prop

/-- One clocked step is derived on the configurations reached in fewer steps than the clock. -/
theorem isPolyRealizableOn_clockStep [Fintype Operation] [DecidableEq Operation]
    [Finite Control] (operation : Operation ↪ List Bool)
    (hfuel : ComputableInPolyTime fuel input encUnary) :
    IsPolyRealizableOn multiTapePolyTime
      ((clockBoundary operation input (encFiniteConfig (k := k) (State := Control)
        (Oracle := Operation))).withInput (encProd input encFiniteConfig))
      clockAllows (clockStepDomain input fuel) fun x => clockStep machine (fuel x.1) x.2 := by
  classical
  let E := encFiniteConfig (k := k) (State := Control) (Oracle := Operation)
  let bd := (clockBoundary operation input E).withInput (encProd input E)
  have hfst := clockBoundary.computableInPolyTime_fst operation input
    (encFiniteConfig (k := k) (State := Control) (Oracle := Operation))
  have hindex : ComputableInPolyTime (clockIndex (Operation := Operation))
      (clockIndexEncoding operation) (clockIndexWordEncoding operation) :=
    .of_eq fun _ => rfl
  have hbit : ComputableInPolyTime (bitOf (Operation := Operation)) (clockIndexEncoding operation)
      encBool := by
    have hflat : ComputableInPolyTime
        (fun z : Bool ⊕ (((Operation × List Bool) × ℕ) × List Bool) => z.elim id fun _ => false)
        (clockIndexWordEncoding operation) encBool := by
      polytime
    exact hflat.comp hindex
  have hreply : ComputableInPolyTime (replyOf (Operation := Operation))
      (clockIndexEncoding operation) encBits := by
    have hflat : ComputableInPolyTime
        (fun z : Bool ⊕ (((Operation × List Bool) × ℕ) × List Bool) =>
          z.elim (fun _ => []) Prod.snd)
        (clockIndexWordEncoding operation) encBits := by
      polytime
    exact hflat.comp hindex
  -- The coin.
  have hcoin : IsPolyRealizableOn multiTapePolyTime (bd.withOut encBool) clockAllows Set.univ
      fun _ => FreeM.lift (P := clockedOracle Operation) (Sum.inl ()) >>= fun direction =>
        pure (bitOf ⟨Sum.inl (), direction⟩) :=
    isPolyRealizableOn_call (bd := bd.withOut encBool) (query := fun _ => Sum.inl ())
      (answer := fun pair => bitOf pair.2) (ComputableInPolyTime.const _)
      (hbit.comp (ComputableInPolyTime.snd _ _))
      (Lens.isAdmissible_id_multiTapePolyTime _ hfst)
      ⟨fun _ => (encBool true).length + (encBool false).length, isPolyBounded_const _ _,
        fun _ _ bit _ => by
          cases bit
          · exact Nat.le_add_left _ _
          · exact Nat.le_add_right _ _⟩
  -- The pure parts of a running step, in polynomial time.
  let I := encProd encBool (encProd input E)
  have hread : ComputableInPolyTime (fun y : Bool × α × FiniteConfig k Bool Control Operation =>
      reading y.2.2 y.1) I (readingEncoding k Control Operation) :=
    computableInPolyTime_reading
  let act : Bool × α × FiniteConfig k Bool Control Operation →
      Option (MultiTapeMachine.Action k Bool Control Operation) := fun y =>
    tableAction machine (reading y.2.2 y.1)
  have hlocal : ComputableInPolyTime (fun y => localNext (act y) y.2.2) I E := by
    refine ComputableInPolyTime.finite_cases
      (tag := fun y : Bool × α × FiniteConfig k Bool Control Operation => reading y.2.2 y.1)
      (branch := fun r (y : Bool × α × FiniteConfig k Bool Control Operation) =>
        localNext (tableAction machine r) y.2.2) hread fun r => ?_
    generalize tableAction machine r = action
    rcases action with _ | (⟨action, symbol, move⟩ | ⟨channel, next⟩)
    · polytime
    · exact (ComputableInPolyTime.finiteConfig_step action symbol move).comp (by polytime)
    · polytime
  have hqpos : ComputableInPolyTime (fun y => queryPosition (act y) (fuel y.2.1) y.2.2) I
      (clockPosEncoding operation) := by
    refine ComputableInPolyTime.finite_cases
      (tag := fun y : Bool × α × FiniteConfig k Bool Control Operation => reading y.2.2 y.1)
      (branch := fun r (y : Bool × α × FiniteConfig k Bool Control Operation) =>
        queryPosition (tableAction machine r) (fuel y.2.1) y.2.2)
      hread fun r => ?_
    generalize tableAction machine r = action
    rcases action with _ | (⟨action, symbol, move⟩ | ⟨channel, next⟩)
    · exact ComputableInPolyTime.const _
    · exact ComputableInPolyTime.const _
    · have hbuffer : ComputableInPolyTime
          (fun y : Bool × α × FiniteConfig k Bool Control Operation =>
            (y.2.2.channels channel).1) I encBits := by
        fun_prop
      have hf : ComputableInPolyTime (fun y : Bool × α × FiniteConfig k Bool Control Operation =>
          fuel y.2.1) I encUnary :=
        hfuel.comp (by polytime)
      change ComputableInPolyTime (fun y : Bool × α × FiniteConfig k Bool Control Operation =>
        (Sum.inr ((channel, (y.2.2.channels channel).1), fuel y.2.1) :
          (clockedOracle Operation).A)) I (clockPosEncoding operation)
      polytime
  have hrecv : ComputableInPolyTime
      (fun pair : (Bool × α × FiniteConfig k Bool Control Operation) ×
          (clockedOracle Operation).Idx => receiveNext (act pair.1) pair.1.2.2 pair.2)
      (encProd I (clockIndexEncoding operation)) E := by
    refine ComputableInPolyTime.finite_cases
      (tag := fun pair : (Bool × α × FiniteConfig k Bool Control Operation) ×
        (clockedOracle Operation).Idx => reading pair.1.2.2 pair.1.1)
      (branch := fun r (pair : (Bool × α × FiniteConfig k Bool Control Operation) ×
          (clockedOracle Operation).Idx) =>
        receiveNext (tableAction machine r) pair.1.2.2 pair.2)
      (hread.comp (ComputableInPolyTime.fst _ _)) fun r => ?_
    generalize tableAction machine r = action
    rcases action with _ | (⟨action, symbol, move⟩ | ⟨channel, next⟩)
    · polytime
    · polytime
    · exact ComputableInPolyTime.finiteConfig_receive (by polytime)
        (hreply.comp (ComputableInPolyTime.snd _ _)) channel next
  have hisQuery : ComputableInPolyTime (fun y => isQueryAction (act y)) I encBool :=
    (ComputableInPolyTime.of_finite fun r => isQueryAction (tableAction machine r)).comp hread
  -- A query, derived on the configurations that keep the space bound.
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Control) (Oracle := Operation)
  let bound : α → ℕ := fun a => cf * ((input a).length + 2 * fuel a + 1)
  have hbound : ComputableInPolyTime bound input encUnary := by
    have hlength := ComputableInPolyTime.encoding_length input
    polytime
  let bd₁ := bd.withInput I
  let qpos := fun y : Bool × α × FiniteConfig k Bool Control Operation =>
    queryPosition (act y) (fuel y.2.1) y.2.2
  have hquery := isPolyRealizableOn_call (bd := bd₁) (allows := clockAllows)
    (s := {y | y.2 ∈ clockStepDomain input fuel}) (query := qpos)
    (answer := fun pair => receiveNext (act pair.1) pair.1.2.2 pair.2) hqpos hrecv
    (Lens.isAdmissible_id_multiTapePolyTime _ hfst) ⟨fun y => bound y.2.1, by
      have h := StepClass.Hom.isPolyBounded_size (C := multiTapePolyTime)
        (hbound.comp (by polytime : ComputableInPolyTime
          (fun y : Bool × α × FiniteConfig k Bool Control Operation => y.2.1) I input))
      simp only [size_encUnary, Function.comp_def] at h
      exact h, by
      rintro ⟨bit, a, cfg⟩ ⟨steps, hsteps, hspace⟩
      dsimp only at hsteps hspace
      change ∀ direction, clockAllows (queryPosition (act (bit, a, cfg)) (fuel a) cfg) direction →
        (E (receiveNext (act (bit, a, cfg)) cfg ⟨queryPosition (act (bit, a, cfg)) (fuel a) cfg,
          direction⟩)).length ≤ bound a
      generalize act (bit, a, cfg) = action
      rcases action with _ | (⟨action, symbol, move⟩ | ⟨channel, next⟩)
      · intro _ _
        exact (hcf _ _ _ cfg hspace).trans (Nat.mul_le_mul_left _ (by omega))
      · intro _ _
        exact (hcf _ _ _ cfg hspace).trans (Nat.mul_le_mul_left _ (by omega))
      · intro reply hreply
        exact (hcf _ _ _ _ (hspace.receive channel next reply hreply)).trans
          (Nat.mul_le_mul_left _ (by omega))⟩
  have hlocalD := isPolyRealizableOn_ofFn (bd := bd₁) (allows := clockAllows) (s := Set.univ)
    hlocal
  -- After the coin: a query or a local step.
  let after : Bool × α × FiniteConfig k Bool Control Operation →
      FreeM (clockedOracle Operation) (FiniteConfig k Bool Control Operation) := fun y =>
    Sum.elim (fun y => FreeM.lift (qpos y) >>= fun direction =>
        pure (receiveNext (act y) y.2.2 ⟨qpos y, direction⟩))
      (fun y => pure (localNext (act y) y.2.2))
      (cond (isQueryAction (act y)) (Sum.inl y) (Sum.inr y))
  have hafter : IsPolyRealizableOn multiTapePolyTime bd₁ clockAllows
      {y | y.2 ∈ clockStepDomain input fuel} after := by
    have hlocalD' : IsPolyRealizableOn multiTapePolyTime (bd₁.withInput I) clockAllows Set.univ
        fun y => pure (localNext (act y) y.2.2) := hlocalD
    have htest : ComputableInPolyTime
        (fun y => cond (isQueryAction (act y)) (Sum.inl y) (Sum.inr y)) I (encSum I I) := by
      polytime
    refine (IsPolyRealizableOn.branch (bd := bd₁) (inputRep := I) (testRep := I) hquery hlocalD'
      htest).mono ?_
    intro y hy
    cases h : isQueryAction (act y)
    · simp [h]
    · simpa [h] using hy
  -- A running step: the coin, then the rest.
  have hrun : IsPolyRealizableOn multiTapePolyTime bd clockAllows (clockStepDomain input fuel)
      fun x => (FreeM.lift (P := clockedOracle Operation) (Sum.inl ()) >>= fun direction =>
        pure (bitOf ⟨Sum.inl (), direction⟩)) >>= fun bit => after (bit, x) :=
    IsPolyRealizableOn.bindWith (bd := bd.withOut encBool) (outRep := E)
      (next := fun x bit => after (bit, x)) (hcoin.mono (Set.subset_univ _))
      (show IsPolyRealizableOn multiTapePolyTime ((bd.withOut encBool).strongMid E) clockAllows _
        fun pair => after (pair.1, pair.2) from hafter.mono (by intro pair hpair; exact hpair.1))
  -- The step: a halted configuration stays.
  have hhalt := isPolyRealizableOn_ofFn (bd := bd) (allows := clockAllows) (s := Set.univ)
    (f := fun x : α × FiniteConfig k Bool Control Operation => x.2) (by polytime)
  have hrunning : ComputableInPolyTime
      (fun x : α × FiniteConfig k Bool Control Operation => x.2.tapes.state.isSome)
      (encProd input E) encBool :=
    (ComputableInPolyTime.of_finite Option.isSome).comp (by fun_prop : ComputableInPolyTime
      (fun x : α × FiniteConfig k Bool Control Operation => x.2.tapes.state) (encProd input E)
        (encFinite (Option Control)))
  have hhalt' : IsPolyRealizableOn multiTapePolyTime (bd.withInput (encProd input E)) clockAllows
      Set.univ fun x : α × FiniteConfig k Bool Control Operation => pure x.2 := hhalt
  have htest : ComputableInPolyTime
      (fun x : α × FiniteConfig k Bool Control Operation =>
        cond x.2.tapes.state.isSome (Sum.inl x) (Sum.inr x))
      (encProd input E) (encSum (encProd input E) (encProd input E)) := by
    polytime
  refine ((IsPolyRealizableOn.branch (bd := bd) (inputRep := encProd input E)
    (testRep := encProd input E) hrun hhalt' htest).mono ?_).congr ?_
  · intro x hx
    cases h : x.2.tapes.state.isSome
    · simp [h]
    · simpa [h] using hx
  · rintro ⟨a, cfg⟩
    dsimp only
    unfold clockStep
    cases hstate : cfg.tapes.state with
    | none => simp
    | some control =>
        simp only [Option.isSome_some, Bool.cond_true, Sum.elim_inl]
        congr 1 with bit : 1
        have hact : act (bit, a, cfg) = some (machine.tr control cfg.tapes.inputSymbol
            cfg.tapes.workTapeSymbols cfg.answerSymbols bit) := by
          simp [act, tableAction, reading, hstate]
        generalize machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit = action at hact ⊢
        rcases action with ⟨action, symbol, move⟩ | ⟨channel, next⟩
        · simp only [after, hact, isQueryAction, Bool.cond_false, Sum.elim_inr]
          rfl
        · simp only [after, qpos, hact, isQueryAction, Bool.cond_true, Sum.elim_inl]
          rw [hact]
          rfl

/-- A clocked step with budget `fuel` keeps the space bound, one step later, along every allowed
answer. -/
theorem wpFold_clockStep [DecidableEq Operation] {inputSize steps fuel : ℕ}
    {cfg : FiniteConfig k Bool Control Operation}
    (h : FiniteConfig.SpaceBound inputSize steps fuel cfg) :
    FreeM.wpFold (OpSpec.demonicUnder clockAllows) (clockStep machine fuel cfg)
      fun cfg' => FiniteConfig.SpaceBound inputSize (steps + 1) fuel cfg' := by
  unfold clockStep
  cases cfg.tapes.state with
  | none => exact h.mono le_rfl (Nat.le_succ _) le_rfl
  | some control =>
      simp only [FreeM.wpFold_bind, FreeM.wpFold_lift]
      intro bit _
      cases machine.tr control cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols
          bit with
      | step action symbol move => exact h.step action symbol move
      | query channel next =>
          simp only [FreeM.wpFold_bind, FreeM.wpFold_lift]
          intro reply hreply
          exact h.receive channel next reply hreply

/-- The clocked interpreter of `machine`, run for `fuel a` steps on the input word, has a polynomial
run with silent calls whose result is the output word. -/
theorem isPolyRealizableWithSilentOn_clockRun [Finite Operation] [DecidableEq Operation]
    [Finite Control] (operation : Operation ↪ List Bool)
    (hfuel : ComputableInPolyTime fuel input encUnary) :
    IsPolyRealizableWithSilentOn multiTapePolyTime
      (clockBoundary operation input encBits).withSilent clockAllows Set.univ
      fun a => clockRun machine (fuel a) (input a) := by
  classical
  have := Fintype.ofFinite Operation
  let E := encFiniteConfig (k := k) (State := Control) (Oracle := Operation)
  let bd := clockBoundary operation input E
  have hfst := clockBoundary.computableInPolyTime_fst operation input E
  have hstep : IsPolyRealizableWithSilentOn multiTapePolyTime
      (bd.withInput (encProd bd.input bd.out)).withSilent clockAllows (clockStepDomain input fuel)
      fun x => clockStep machine (fuel x.1) x.2 :=
    (isPolyRealizableOn_clockStep machine operation hfuel).withSilent hfst
  have hinit : ComputableInPolyTime
      (fun a => FiniteConfig.init (k := k) (Oracle := Operation) machine.initial (input a))
      input E :=
    ComputableInPolyTime.finiteConfig_init (word := fun a => input a)
      (ComputableInPolyTime.of_eq fun _ => rfl) _
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Control) (Oracle := Operation)
  have hbound : ComputableInPolyTime (fun a => cf * ((input a).length + 2 * fuel a + 1)) input
      encUnary := by
    have hlength := ComputableInPolyTime.encoding_length input
    polytime
  have hloop := IsPolyRealizableWithSilentOn.iterateM_multiTapePolyTime (bd := bd)
    (s := Set.univ) (t := clockStepDomain input fuel) hfst hstep hfuel hinit
    (fun a cfg left => FiniteConfig.SpaceBound (input a).length (fuel a - left) (fuel a) cfg)
    (fun a _ => by
      simpa only [Nat.sub_self] using
        FiniteConfig.spaceBound_init (k := k) (Oracle := Operation) machine.initial (input a)
          (fuel a))
    (fun a _ cfg left hleft h => show ∃ steps < fuel a, _ from ⟨fuel a - (left + 1), by omega, h⟩)
    (fun a _ cfg left hleft h => by
      have heq : fuel a - left = fuel a - (left + 1) + 1 := by omega
      simp only [heq]
      exact wpFold_clockStep machine h)
    ⟨fun a => cf * ((input a).length + 2 * fuel a + 1), by
      have h := StepClass.Hom.isPolyBounded_size (C := multiTapePolyTime) hbound
      simp only [size_encUnary] at h
      exact h, fun a _ cfg left hleft h =>
        (hcf _ _ _ cfg h).trans (Nat.mul_le_mul_left _ (by omega))⟩
  have houtput : ComputableInPolyTime
      (fun cfg : FiniteConfig k Bool Control Operation => cfg.tapes.output) E encBits := by
    fun_prop
  exact hloop.mapResult houtput

end Derivation

/-! ## The converse -/

section Converse

variable {β : Type} [DecidableEq Operation] {input : α ↪ List Bool} {output : β ↪ List Bool}
  {program : α → FunctionOracleComp Operation β}

/-- **The converse of oracle adequacy, at derivations.** Every oracle PPT program has the
interaction law of a program derived with silent calls over the clocked interface and relabelled
along `clockLens`: the clocked interpreter of its certificate, run for as many steps as the clock.
The derived program returns the output word, so its law is that of `output <$> program`, which is
what `IsOraclePPTOn` itself compares. -/
theorem exists_clockedDerivation_of_isOraclePPTOn (operation : Operation ↪ List Bool)
    (h : IsOraclePPTOn input output program) :
    ∃ derived : α → FreeM (clockedOracle Operation) (List Bool),
      IsPolyRealizableWithSilentOn multiTapePolyTime
          (clockBoundary operation input encBits).withSilent clockAllows Set.univ derived ∧
        ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
          ProbOracleComp.runWith oracle ((derived a).mapLens clockLens) s =
            ProbOracleComp.runWith oracle (output <$> program a) s := by
  have := h.finite_operations
  obtain ⟨k, Control, _, machine, c, d, hlaw⟩ := h.exists_halting_polyClock
  have hfuel : ComputableInPolyTime (fun a => c * ((input a).length + 1) ^ d) input encUnary := by
    have hlength := ComputableInPolyTime.encoding_length input
    polytime
  refine ⟨fun a => clockRun machine (c * ((input a).length + 1) ^ d) (input a),
    isPolyRealizableWithSilentOn_clockRun machine operation hfuel, fun a State oracle s => ?_⟩
  rw [mapLens_clockRun, ← (hlaw a State oracle s).1, ProbOracleComp.runWith_map]

/-- **The converse of oracle adequacy, at runs.** Every oracle PPT program has the interaction law
of a program implemented by a polynomial run at the standard word boundary with the premises of
`PolyRun.isOraclePPTOn`: the run draws fair bits, reads a prefix of each reply bounded by a
polynomial-time limit, and covers every reply. -/
theorem exists_polyRun_of_isOraclePPTOn (operation : Operation ↪ List Bool)
    (h : IsOraclePPTOn input output program) :
    ∃ (run : PolyRun multiTapePolyTime (wordBoundary operation input encBits)
        (fun _ _ => True) Set.univ) (limit : α → ℕ)
        (program' : α → FunctionOracleComp Operation (List Bool)),
      run.UsesFairCoins ∧ ComputableInPolyTime limit input encUnary ∧
        run.ReadsReplyPrefix limit ∧ run.machine.Implements program' ∧
        ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
          ProbOracleComp.runWith oracle (program' a) s =
            ProbOracleComp.runWith oracle (output <$> program a) s := by
  obtain ⟨derived, hderived, hlaw⟩ := exists_clockedDerivation_of_isOraclePPTOn operation h
  have hcap : ComputableInPolyTime
      (fun position : (clockedOracle Operation).A => position.elim (fun _ => 0) Prod.snd)
      (clockPosEncoding operation) encUnary := by
    polytime
  obtain ⟨run, limit, program', hcoins, hlimit, hprefix, himplements, hlaw'⟩ :=
    hderived.exists_wordRun_mapLens (clockLens_isAdmissible operation input encBits)
      clockAllows_clockLens clockLens_readsReplyPrefix hcap
      fun a => callsIn_clockLens_fairPositions _
  exact ⟨run, limit, program', hcoins, hlimit, hprefix, himplements,
    fun a State oracle s => (hlaw' a State oracle s).trans (hlaw a State oracle s)⟩

/-- **An oracle PPT representative whose coins are requests.** Every oracle PPT program has the
interaction law of an oracle PPT program over the word oracle with the operation `none` added that
draws no coins of its own: where the program draws a coin, the representative asks `none`. Against
`coinOracle oracle`, which answers `none` with a fair bit, it runs as `output <$> program` runs
against `oracle`.

Turning each coin into a request need not preserve the class: a program that draws and discards
exponentially many coins can have a polynomial law, while its coin-request form would make
exponentially many calls, beyond `IsOraclePPTOn.query_bounds`. This is argued, not proved here.
The representative is the clocked interpreter of the program's certificate, whose coins are the
machine's. -/
theorem exists_coinRequests_of_isOraclePPTOn (operation : Operation ↪ List Bool)
    (h : IsOraclePPTOn input output program) :
    ∃ program' : α → FunctionOracleComp (Option Operation) (List Bool),
      IsOraclePPTOn input encBits program' ∧ (∀ a, (program' a).CallsIn (Set.range Sum.inr)) ∧
        ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
          ProbOracleComp.runWith (coinOracle oracle) (program' a) s =
            ProbOracleComp.runWith oracle (output <$> program a) s := by
  have := h.finite_operations
  obtain ⟨derived, hderived, hlaw⟩ := exists_clockedDerivation_of_isOraclePPTOn operation h
  have hcap : ComputableInPolyTime
      (fun position : (clockedOracle Operation).A => position.elim (fun _ => 1) Prod.snd)
      (clockPosEncoding operation) encUnary := by
    polytime
  refine ⟨fun a => (derived a).mapLens coinCallLens,
    hderived.isOraclePPTOn_mapLens (operation := encOption operation)
      (coinCallLens_isAdmissible operation input encBits) clockAllows_coinCallLens
      coinCallLens_readsReplyPrefix hcap fun a => callsIn_coinCallLens_fairPositions _,
    fun a => callsIn_mapLens_coinCallLens _, fun a State oracle s => ?_⟩
  rw [runWith_coinOracle_mapLens_coinCallLens, hlaw]

end Converse

end PFunctor.DynSystem.DynComputation
