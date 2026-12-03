/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Probabilistic.Oracle
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
-- frontier: CslibFrontier.Computability.Probabilistic.Oracle.Composition
-- frontier: CslibFrontier.Computability.Probabilistic.Sampling
-- frontier: CslibFrontier.Languages.Probabilistic.Oracle.Support

public import PolyFunFrontier.Realizability.Adequacy
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Languages.Probabilistic.Oracle.Support

/-!
# Machine adequacy for polynomial runs over a word oracle

cslib-frontier's word oracle programs draw uniform numbers and call external operations on words.
This module states machine adequacy in both directions for `PolyRun`s over that interface,
`DynComputation.wordInterface`, at `StepClass.multiTapePolyTime`.

* `PolyRun.isOraclePPTOn`: a run over the word oracle interface that samples fair bits and reads a
  polynomially bounded prefix of each reply gives `IsOraclePPTOn` for the program it implements.
* `IsOraclePPTOn.exists_polyRun`: every `IsOraclePPTOn` program has the same interaction law as a
  program implemented by such a run. This converse is open: it is stated with `sorry`.

The proof of `PolyRun.isOraclePPTOn` follows the closed case, a run against a strict PPT handler,
which is `PolyRun.isPPTOn` in `PolyFunFrontier/Realizability/Adequacy.lean`. That module also lists
the failures that the hypotheses of `PolyRun` block. The machine runs as a bounded loop of one step.
At a draw the step samples a fair bit and passes it to the transition as an answer from `Fin 2`. At
a call it queries the oracle and passes the first `limit input` bits of the reply to the transition.
A returned state stays where it is. cslib-frontier's query rule `IsOraclePPTOn.query_take` fixes the
operation, so the step dispatches on the finitely many operations. The loop rule
`IsOraclePPTOn.iterateWith_spec` takes reachability from the initial state by any answers as the
invariant and `space` as the size bound.

The law is shown for each stateful oracle. Run against the oracle, the step at a reachable state
is `DynComputation.stutterStep` against the handler that answers draws uniformly and calls by the
oracle. `UsesFairCoins` makes every reachable draw a draw from `Fin 2`, which a fair bit answers
with the same law, and `ReadsReplyPrefix` lets the prefix of a reply stand for the whole reply. At
the monad `StateT State PMF`, `DynComputation.Implements.map_some_liftM_eq_iterateM` then identifies
the loop with the program run against the oracle (`ProbOracleComp.runWith`).

The oracle hypotheses block two further failures:

* `WordAccess` excludes a position encoding from which the oracle request cannot be computed;
* `ReadsReplyPrefix` excludes reading an arbitrarily long reply.
-/

@[expose] public section

open Turing.MultiTapeTM

namespace PFunctor.DynSystem.DynComputation

open Cslib Cslib.Probability StepClass

variable {α β : Type}

/-- The interface of cslib-frontier's word oracle programs: `Sum.inl n` draws uniformly from
`Fin (n + 1)`, and `Sum.inr (op, w)` calls the external operation `op` on the word `w`. -/
abbrev wordInterface (Operation : Type) : PFunctor.{0, 0} :=
  ⟨ℕ ⊕ (Operation × List Bool), probOracleSpec fun _ : Operation × List Bool => List Bool⟩

variable {Operation : Type} [DecidableEq Operation]

/-- Standard access to the word oracle interface at a boundary: a position decodes in polynomial
time to cslib-frontier's request form, and a reply or a fair bit encodes back as an answer. -/
structure WordAccess (bd : Boundary multiTapePolyTime (wordInterface Operation) α β) where
  /-- The encoding of operations. -/
  operation : Operation ↪ List Bool
  /-- A position decodes to a draw size or a request. -/
  request : ComputableInPolyTime (fun position : (wordInterface Operation).A => position) bd.pos
    (encSum encUnary (encPair operation encBits))
  /-- A request with its reply encodes as an answer. -/
  reply : ComputableInPolyTime
    (fun call : (Operation × List Bool) × List Bool =>
      (⟨Sum.inr call.1, call.2⟩ : (wordInterface Operation).Idx))
    (encPair (encPair operation encBits) encBits) bd.idx
  /-- A fair bit encodes as the answer to a draw from `Fin 2`. -/
  coin : ComputableInPolyTime
    (fun bit : Bool => (⟨Sum.inl 1, cond bit 1 0⟩ : (wordInterface Operation).Idx))
    encBool bd.idx

variable {bd : Boundary multiTapePolyTime (wordInterface Operation) α β}

/-- Every draw on a run is a fair bit. -/
def PolyRun.UsesFairCoins (run : PolyRun multiTapePolyTime bd fun _ _ => True) : Prop :=
  ∀ input reached n, run.machine.ReachableUnder (fun _ _ => True) (run.machine.init input) reached →
    run.machine.head reached = Sum.inr (Sum.inl n) → n = 1

/-- Each transition on a run reads at most `limit input` bits of a reply: replies with the same
prefix of that length lead to the same state. -/
def PolyRun.ReadsReplyPrefix (run : PolyRun multiTapePolyTime bd fun _ _ => True)
    (limit : α → ℕ) : Prop :=
  ∀ input reached, run.machine.ReachableUnder (fun _ _ => True) (run.machine.init input) reached →
    ∀ (call : Operation × List Bool) (reply : List Bool),
      run.machine.update? (reached, ⟨Sum.inr call, reply⟩) =
        run.machine.update? (reached, ⟨Sum.inr call, reply.take (limit input)⟩)

/-! ## One step against a word oracle -/

section Step

variable (run : PolyRun multiTapePolyTime bd fun _ _ => True)

/-- The kind of request at the head of a state: `none` once the state has returned, `some none` at
a draw, and `some (some op)` at a call of `op`. -/
private def headKind (state : run.machine.State) : Option (Option Operation) :=
  (run.machine.head state).elim (fun _ => none) fun position =>
    some (position.elim (fun _ => none) fun call => some call.1)

/-- The word of the call at the head of a state, or the empty word at any other state. -/
private def headWord (state : run.machine.State) : List Bool :=
  (run.machine.head state).elim (fun _ => []) fun position =>
    position.elim (fun _ => []) fun call => call.2

/-- One step of the run for each kind of request. A returned state stays where it is. A draw is
answered by a fair bit, as a draw from `Fin 2`. A call of `op` queries the oracle and passes the
first `limit input` bits of the reply to the transition. -/
private noncomputable def oracleStep (limit : α → ℕ) :
    Option (Option Operation) → α × run.machine.State → WordOracleComp Operation run.machine.State
  | none, pair => pure pair.2
  | some none, pair =>
      (fun bit => run.machine.updateFlat (pair.2, ⟨Sum.inl 1, cond bit 1 0⟩)) <$>
        ProbOracleComp.sample (ProbComp.uniform Bool)
  | some (some op), pair =>
      (fun reply => run.machine.updateFlat (pair.2, ⟨Sum.inr (op, headWord run pair.2), reply⟩)) <$>
        (List.take (limit pair.1) <$>
          ProbOracleComp.query (spec := fun _ : Operation × List Bool => List Bool)
            (op, headWord run pair.2))

/-- The step is strict oracle PPT on the input paired with the state. It dispatches on the kind of
request. A draw takes a fair bit. A call of each of the finitely many operations takes one query,
whose reply is cut to `limit input` bits. -/
private theorem isOraclePPTOn_oracleStep [Finite Operation] (access : WordAccess bd) {limit : α → ℕ}
    (hlimit : ComputableInPolyTime limit bd.input encUnary) :
    IsOraclePPTOn (encPair bd.input run.state) run.state fun pair =>
      oracleStep run limit (headKind run pair.2) pair := by
  have hhead : ComputableInPolyTime (fun pair : α × run.machine.State => run.machine.head pair.2)
      (encPair bd.input run.state) (encSum bd.out bd.pos) :=
    run.head_mem.comp (ComputableInPolyTime.snd _ _)
  have hkind : ComputableInPolyTime (fun pair : α × run.machine.State => headKind run pair.2)
      (encPair bd.input run.state) (encOption (encOption access.operation)) :=
    (ComputableInPolyTime.sumElim (.const none) ((ComputableInPolyTime.optionSome _).comp
      ((ComputableInPolyTime.sumElim (.const none) ((ComputableInPolyTime.optionSome _).comp
        (ComputableInPolyTime.fst _ _))).comp access.request))).comp hhead
  have hword : ComputableInPolyTime (fun pair : α × run.machine.State => headWord run pair.2)
      (encPair bd.input run.state) encBits :=
    (ComputableInPolyTime.sumElim (.const []) ((ComputableInPolyTime.sumElim (.const [])
      (ComputableInPolyTime.snd _ _)).comp access.request)).comp hhead
  have hupdate : ComputableInPolyTime run.machine.updateFlat (encPair run.state bd.idx) run.state :=
    ComputableInPolyTime.optionGetDWithInput run.update_mem (ComputableInPolyTime.fst _ _)
  refine IsOraclePPTOn.finite_cases (branch := oracleStep run limit) hkind fun kind => ?_
  rcases kind with _ | _ | op
  · exact (ComputableInPolyTime.snd _ _).isOraclePPTOn
  · exact (isPPTOn_uniform_bool _).isOraclePPTOn.map_with (hupdate.comp
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (access.coin.comp (ComputableInPolyTime.snd _ _))))
  · exact (IsOraclePPTOn.query_take op hword (hlimit.comp (ComputableInPolyTime.fst _ _))).map_with
      (hupdate.comp (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (access.reply.comp (((ComputableInPolyTime.const op).prod
          (hword.comp (ComputableInPolyTime.fst _ _))).prod (ComputableInPolyTime.snd _ _)))))

/-- A transition from a state reachable by any answers lands in a state reachable by any answers:
it follows the exposed query or leaves the state where it is. -/
private theorem reachableUnder_updateFlat {source state : run.machine.State}
    (hreach : run.machine.ReachableUnder (fun _ _ => True) source state)
    (index : (wordInterface Operation).Idx) :
    run.machine.ReachableUnder (fun _ _ => True) source
      (run.machine.updateFlat (state, index)) := by
  rw [run.machine.updateFlat_eq_getD]
  unfold DynComputation.update?
  cases hview : run.machine.view state with
  | inl value => exact hreach
  | inr query =>
      dsimp only [Sum.elim_inr]
      split
      · exact hreach.tail hview _ trivial
      · exact hreach

/-- Every possible result of a step from a state reachable by any answers is reachable by any
answers. -/
private theorem reachableUnder_of_mem_support_oracleStep {limit : α → ℕ}
    {source state : run.machine.State}
    (hreach : run.machine.ReachableUnder (fun _ _ => True) source state)
    (kind : Option (Option Operation)) (input : α) {next : run.machine.State}
    (hnext : next ∈ OracleComp.support (oracleStep run limit kind (input, state))) :
    run.machine.ReachableUnder (fun _ _ => True) source next := by
  rcases kind with _ | _ | op
  · rw [OracleComp.eq_of_mem_supportWith_pure hnext]
    exact hreach
  · obtain ⟨bit, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
    exact reachableUnder_updateFlat run hreach _
  · obtain ⟨reply, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
    exact reachableUnder_updateFlat run hreach _

/-- The handler of the word oracle interface that `ProbOracleComp.runWith oracle` runs a program
against: draws are answered uniformly and calls by `oracle`. -/
private noncomputable def runHandler {State : Type}
    (oracle : Operation × List Bool → StateT State PMF (List Bool)) :
    Handler (StateT State PMF) (wordInterface Operation) :=
  ⟨OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) oracle⟩

/-- Every handler satisfies `CongrUnder` when every answer is allowed: continuations that agree on
all answers are equal. -/
private theorem congrUnder_true {m : Type → Type} [Bind m] {q : PFunctor.{0, 0}}
    (handler : Handler m q) : handler.CongrUnder fun _ _ => True :=
  fun _ _ _ _ hfg => congrArg _ (funext fun direction => hfg direction trivial)

variable {State : Type} (oracle : Operation × List Bool → StateT State PMF (List Bool))

/-- At a state reachable by any answers, the step run against the oracle is the machine's step
against `runHandler oracle`. A draw there is a draw from `Fin 2` (`UsesFairCoins`), which a fair
bit answers with the same law, and the transition reads only the first `limit input` bits of a
reply (`ReadsReplyPrefix`). -/
private theorem interpret_oracleStep {limit : α → ℕ} (hcoins : run.UsesFairCoins)
    (hprefix : run.ReadsReplyPrefix limit) {input : α} {state : run.machine.State}
    (hreach : run.machine.ReachableUnder (fun _ _ => True) (run.machine.init input) state) :
    OracleComp.interpret (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
      oracle) (oracleStep run limit (headKind run state) (input, state)) =
      run.machine.stutterStep (runHandler oracle) state := by
  cases hview : run.machine.view state with
  | inl value =>
      have hkind : headKind run state = none := by
        simp [headKind, run.machine.head_eq_inl_of_view hview]
      rw [hkind, run.machine.stutterStep_return _ hview]
      rfl
  | inr query =>
      rcases query with ⟨position | ⟨op, word⟩, next⟩
      · obtain rfl : position = 1 :=
          hcoins input state position hreach (run.machine.head_eq_inr_of_view hview)
        have hkind : headKind run state = some none := by
          simp [headKind, run.machine.head_eq_inr_of_view hview]
        have hnext : (fun bit : Bool => run.machine.updateFlat (state, ⟨Sum.inl 1, cond bit 1 0⟩)) =
            fun bit => next (finTwoEquiv.symm bit) :=
          funext fun bit => run.machine.updateFlat_of_view_query hview _
        rw [hkind, run.machine.stutterStep_query _ hview]
        simp only [oracleStep]
        rw [hnext]
        refine StateT.ext fun s => ?_
        rw [OracleComp.interpret_map, StateT.run_map, ProbOracleComp.run_interpret_sample,
          StateT.run_map]
        change _ = _ <$> (StateT.lift (ProbComp.unifOracle 1) : StateT State PMF (Fin 2)).run s
        rw [StateT.run_lift, ProbComp.eval_uniform, ProbComp.unifOracle,
          ← Cslib.Probability.PMF.uniformOfFintype_map_equiv finTwoEquiv.symm]
        simp only [PMF.monad_map_eq_map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      · have hkind : headKind run state = some (some op) := by
          simp [headKind, run.machine.head_eq_inr_of_view hview]
        have hword : headWord run state = word := by
          simp [headWord, run.machine.head_eq_inr_of_view hview]
        have hnext : (fun reply => run.machine.updateFlat
            (state, ⟨Sum.inr (op, word), reply.take (limit input)⟩)) = next := by
          funext reply
          rw [run.machine.updateFlat_eq_getD, ← hprefix input state hreach (op, word) reply,
            ← run.machine.updateFlat_eq_getD, run.machine.updateFlat_of_view_query hview]
        rw [hkind, run.machine.stutterStep_query _ hview]
        simp only [oracleStep]
        rw [hword]
        simp only [Functor.map_map, hnext, OracleComp.interpret_map, ProbOracleComp.interpret_query]
        rfl

/-- From a state reachable by any answers, `n` steps run against the oracle are `n` steps of the
machine against `runHandler oracle`. -/
private theorem interpret_iterate_oracleStep {limit : α → ℕ} (hcoins : run.UsesFairCoins)
    (hprefix : run.ReadsReplyPrefix limit) (input : α) (n : ℕ) {state : run.machine.State}
    (hreach : run.machine.ReachableUnder (fun _ _ => True) (run.machine.init input) state) :
    OracleComp.interpret (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
      oracle) (OracleComp.iterate n (fun state => oracleStep run limit (headKind run state)
        (input, state)) state) =
      Nat.iterateM n (run.machine.stutterStep (runHandler oracle)) state := by
  induction n generalizing state with
  | zero => rfl
  | succ n ih =>
      obtain ⟨next, hnext⟩ := run.machine.exists_stutterStep_eq_val_map (runHandler oracle)
        (congrUnder_true _) hreach
      rw [OracleComp.iterate_succ_bind, OracleComp.interpret_bind,
        interpret_oracleStep run oracle hcoins hprefix hreach, Nat.iterateM_succ_bind, hnext,
        bind_map_left, bind_map_left]
      exact bind_congr fun reached => ih reached.2

end Step

/-- A polynomial run over the word oracle interface is strict oracle PPT for the program it
implements. The run reaches the oracle through `WordAccess`, draws only fair bits and reads at most
`limit input` bits of each reply. -/
theorem PolyRun.isOraclePPTOn [Finite Operation]
    (run : PolyRun multiTapePolyTime bd fun _ _ => True) (access : WordAccess bd)
    (hcoins : run.UsesFairCoins) {limit : α → ℕ}
    (hlimit : ComputableInPolyTime limit bd.input encUnary)
    (hprefix : run.ReadsReplyPrefix limit)
    {program : α → WordOracleComp Operation β} (himplements : run.machine.Implements program) :
    IsOraclePPTOn bd.input bd.out program := by
  rcases isEmpty_or_nonempty α with hempty | hnonempty
  · exact (ComputableInPolyTime.of_finite (encIn := bd.input) (encOut := bd.out)
      fun input : α => isEmptyElim input).isOraclePPTOn.congr fun input => isEmptyElim input
  obtain ⟨input₀⟩ := hnonempty
  -- A default result, read off a state that has not returned.
  obtain ⟨⟨value₀, -⟩, -⟩ := (ProbOracleComp.runWith (fun _ (state : Unit) => PMF.pure ([], state))
    (program input₀) ()).support_nonempty
  -- The clock: the polynomial envelope of the rounds, in unary.
  obtain ⟨c, d, hrounds⟩ : ∃ c d : ℕ, ∀ input,
      run.rounds input ≤ c * ((bd.input input).length + 1) ^ d := run.rounds_poly
  have hcount : ComputableInPolyTime (fun input => c * ((bd.input input).length + 1) ^ d)
      bd.input encUnary :=
    ((ComputableInPolyTime.unary_eval (Polynomial.C c * (Polynomial.X + 1) ^ d)).comp
      (ComputableInPolyTime.encoding_length bd.input)).of_enc_eq fun input => by simp
  -- The loop: every state it can reach is reachable by some answers, so it fits `space`.
  have hspace : PolyBounded (fun input => (bd.input input).length) run.space := by
    obtain ⟨c', d', h⟩ := run.space_poly
    exact PolyBounded.of_forall_le c' d' h
  obtain ⟨hloop, -⟩ := IsOraclePPTOn.iterateWith_spec
    (step := fun input state => oracleStep run limit (headKind run state) (input, state))
    hcount run.init_mem (isOraclePPTOn_oracleStep run access hlimit)
    (fun input _ state =>
      run.machine.ReachableUnder (fun _ _ => True) (run.machine.init input) state)
    (fun input => .refl _)
    (fun input _ state _ hreach _ hnext =>
      reachableUnder_of_mem_support_oracleStep run hreach _ input hnext)
    hspace fun input _ state _ hreach => run.space_le input state hreach
  -- The readout: the returned value of a returned state.
  have hreadout : ComputableInPolyTime
      (fun state => (run.machine.head state).elim (fun value => value) fun _ => value₀)
      run.state bd.out :=
    (ComputableInPolyTime.sumElim .id' (.const value₀)).comp run.head_mem
  refine (hloop.map hreadout).congr fun input State oracle s => ?_
  -- The law: against every oracle, the loop is the program run against `runHandler oracle`.
  have hlaw := himplements.map_some_liftM_eq_iterateM (runHandler oracle) (congrUnder_true _)
    ((run.resolves input).mono (hrounds input))
  have hreadout_eq : (fun state => (run.machine.head state).elim (fun value => value)
      fun _ => value₀) = fun state => (run.machine.result? state).getD value₀ := by
    funext state
    cases hview : run.machine.view state with
    | inl value => simp [run.machine.head_eq_inl_of_view hview, result?_return _ hview]
    | inr query => simp [run.machine.head_eq_inr_of_view hview, result?_query _ hview]
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret,
    OracleComp.interpret_map, interpret_iterate_oracleStep run oracle hcoins hprefix input _
      (.refl _), hreadout_eq,
    ← Functor.map_map run.machine.result? (fun result => result.getD value₀), ← hlaw,
    Functor.map_map]
  exact congrArg (fun computation => StateT.run computation s) (id_map' _)

/-- Every strict oracle PPT program has the interaction law of a program implemented by a
polynomial run with standard oracle access, fair coins and bounded reply prefixes. -/
theorem _root_.Cslib.Probability.IsOraclePPTOn.exists_polyRun [Finite Operation]
    {input : α ↪ List Bool} {output : β ↪ List Bool} {program : α → WordOracleComp Operation β}
    (_h : IsOraclePPTOn input output program) :
    ∃ (bd : Boundary multiTapePolyTime (wordInterface Operation) α β)
      (run : PolyRun multiTapePolyTime bd fun _ _ => True) (_access : WordAccess bd)
      (limit : α → ℕ) (program' : α → WordOracleComp Operation β),
      bd.input = input ∧ bd.out = output ∧ run.UsesFairCoins ∧
      ComputableInPolyTime limit bd.input encUnary ∧ run.ReadsReplyPrefix limit ∧
      run.machine.Implements program' ∧
      ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (program' a) s = ProbOracleComp.runWith oracle (program a) s := by
  sorry

end PFunctor.DynSystem.DynComputation
