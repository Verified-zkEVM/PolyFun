/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Probabilistic.PPT
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
-- frontier: CslibFrontier.Computability.Probabilistic.Adaptive
-- frontier: CslibFrontier.Computability.Probabilistic.Finite
-- frontier: CslibFrontier.Probability.PMF.Bind

public import PolyFun.PFunctor.Handler.Free
public import PolyFun.Realizability.PolyRun
public import PolyFunFrontier.Realizability.MultiTape
public import CslibFrontier.Computability.Probabilistic.PPT
import PolyFun.Realizability.PolyRunClosure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Computability.Probabilistic.Finite
import CslibFrontier.Probability.PMF.Bind

/-!
# Machine adequacy for polynomial runs

A `PolyRun` at `StepClass.multiTapePolyTime` is a machine whose step maps are computed in
polynomial time by deterministic multi-tape machines, whose allowed runs take polynomially many
rounds, and whose reachable states have polynomially bounded encodings. If such a run implements
a program and a handler is strict PPT at the boundary's position and index encodings, the program
handled by it is uniform probabilistic polynomial time in cslib-frontier's sense
(`PolyRun.isPPTOn`). The size of a
value is the length of its encoding (`StepClass.multiTapePolyTime.instHasSize`, in
`PolyFunFrontier/Realizability/MultiTape.lean`).

`PolyRun.isPPTOn` takes a run on every input, `Set.univ`. A run on a smaller set `dom` gives a
program that is strict PPT on the inputs in `dom`, encoded as inputs (`PolyRun.isPPTOn_subtype`).
Precomposed with the inclusion of `dom`, the run is a run on every input of the subtype
(`PolyRun.precomp`), to which `PolyRun.isPPTOn` applies.

The proof runs the machine as a bounded loop of `DynComputation.stutterStep`. One step reads the
head, calls the handler at the exposed position and applies the transition to the tagged answer.
The loop runs for a polynomial clock that bounds `rounds`; a returned state stays where it is, so
the extra steps change nothing. Every state the loop reaches is reachable by answers the handler can
give, so `space` bounds its encoding, as cslib-frontier's loop rule `IsPPTOn.iterate_spec` requires.
At the monad `PMF`, `DynComputation.Implements.map_some_liftM_eq_map_result?_iterateM_stutterStep`
identifies the law of the loop with the handled program. The parts of the loop that do not depend on
the handler are separate lemmas, which `PolyRun.isOraclePPTOn` also uses: the clock
(`PolyRun.exists_computableInPolyTime_rounds_le`), the space bound (`PolyRun.polyBounded_space`),
the transition (`Realization.computableInPolyTime_updateFlat`) and the readout
(`Realization.computableInPolyTime_getD_result?`).

The handler certificate that `PolyRun.isPPTOn` takes also bounds the answer indices of a call,
and so its results: `PolyRun.exists_size_answer_le_of_isPPTOn` derives the hypothesis `out_le` of
`PolyRun.call`, defined in `PolyFun/Realizability/PolyRunClosure.lean`, at the answers the handler
can give. With the tag test `htag` from `Lens.isAdmissible_id_multiTapePolyTime`, in
`PolyFunFrontier/Realizability/MultiTape.lean`, a call against such a handler needs only three
polynomial-time maps: its query, its answer map and the map that reads the position of an index.

`Handler.isPPTOn_of_finite_cases` gives the handler certificate for an interface whose positions
fall into finitely many tagged families, each answered by a strict PPT procedure on its own payload
encoding. `PolyRun.isOraclePPTOn` in `PolyFunFrontier/Realizability/Adequacy/Oracle.lean` proves
the oracle form over cslib-frontier's word oracle interface.

Each hypothesis blocks a known failure:

* the realization pins `init`, so no advice enters the initial state;
* `rounds_poly` excludes a loop of exponentially many free steps;
* `space_le` excludes a state that outgrows every polynomial in the input, which per-step
  admissibility allows, such as the result of a call whose answers have no polynomial bound
  (`not_exists_polyRun_call_snd` in PolyFun's tests);
* the handler certificate in `PolyRun.isPPTOn` excludes a non-dyadic sampler.

## Main statements

* `PFunctor.DynSystem.DynComputation.PolyRun.isPPTOn`: a polynomial run on every input against a
  strict PPT handler gives `IsPPTOn` for the handled program it implements.
* `PFunctor.DynSystem.DynComputation.PolyRun.isPPTOn_subtype`: a polynomial run on `dom` gives
  `IsPPTOn` for the handled program on the inputs in `dom`.
* `PFunctor.DynSystem.DynComputation.PolyRun.exists_size_answer_le_of_isPPTOn`: polynomial-time
  query and answer maps and a strict PPT handler bound the results of a call by a polynomial in the
  input, as `PolyRun.call` requires.
* `PFunctor.Handler.isPPTOn_of_finite_cases`: a handler built from finitely many strict PPT
  procedures, selected by a polynomial-time tag, is strict PPT at the position and index encodings.
-/

public section

open Turing.MultiTapeTM

namespace PFunctor.DynSystem.DynComputation

open Cslib Cslib.Probability StepClass

variable {p : PFunctor.{0, 0}} {α β : Type}

/-! ## The parts of a polynomial run -/

section Parts

variable [DecidableEq p.A] {bd : Boundary multiTapePolyTime p α β}

/-- The total transition of a realization runs in polynomial time on the state paired with the
index. An index that is not a step leaves the state where it is. -/
theorem Realization.computableInPolyTime_updateFlat (R : Realization multiTapePolyTime bd) :
    ComputableInPolyTime R.machine.updateFlat (encProd R.state bd.idx) R.state :=
  ComputableInPolyTime.optionGetDWithInput R.update_mem (ComputableInPolyTime.fst _ _)

/-- A realization reads the value of a returned state in polynomial time, with `value` at a state
that has not returned. -/
theorem Realization.computableInPolyTime_getD_result? (R : Realization multiTapePolyTime bd)
    (value : β) :
    ComputableInPolyTime (fun state => (R.machine.result? state).getD value) R.state bd.out :=
  ((ComputableInPolyTime.sumElim .id' (.const value)).comp R.head_mem).of_enc_eq fun state =>
    congrArg bd.out (R.machine.head_elim_eq_getD_result? state value).symm

variable {allows : ∀ position, p.B position → Prop} {dom : Set α}

/-- A polynomial run has a clock: a count, computed in unary in polynomial time, that bounds its
rounds on every input. -/
theorem PolyRun.exists_computableInPolyTime_rounds_le
    (run : PolyRun multiTapePolyTime bd allows dom) :
    ∃ count : α → ℕ, ComputableInPolyTime count bd.input encUnary ∧
      ∀ input, run.rounds input ≤ count input := by
  obtain ⟨c, d, hrounds⟩ : ∃ c d : ℕ, ∀ input,
      run.rounds input ≤ c * ((bd.input input).length + 1) ^ d := run.rounds_poly
  refine ⟨fun input => c * ((bd.input input).length + 1) ^ d, ?_, hrounds⟩
  exact ((ComputableInPolyTime.unary_eval (Polynomial.C c * (Polynomial.X + 1) ^ d)).comp
    (ComputableInPolyTime.encoding_length bd.input)).of_enc_eq fun input => by simp

/-- The space bound of a polynomial run is polynomial in the length of the encoded input. -/
theorem PolyRun.polyBounded_space (run : PolyRun multiTapePolyTime bd allows dom) :
    PolyBounded (fun input => (bd.input input).length) run.space :=
  let ⟨c, d, h⟩ := run.space_poly
  PolyBounded.of_forall_le c d h

end Parts

/-! ## Closed runs -/

/-- The law of one step against a probabilistic handler is the step against the laws of the
handler's answers. -/
private theorem eval_stutterStep (M : DynComputation.{0} p α β) (handler : Handler ProbComp p)
    (state : M.State) :
    ProbComp.eval (M.stutterStep handler state) =
      M.stutterStep (handler.mapTarget fun computation => ProbComp.eval computation) state := by
  cases hview : M.view state with
  | inl value => rw [M.stutterStep_return _ hview, M.stutterStep_return _ hview]; rfl
  | inr query =>
      rcases query with ⟨position, next⟩
      rw [M.stutterStep_query _ hview, M.stutterStep_query _ hview, ProbComp.eval_map]
      rfl

/-- The law of a bounded loop of steps is the same loop in `PMF` against the laws of the
handler's answers. -/
private theorem eval_iterate_stutterStep (M : DynComputation.{0} p α β)
    (handler : Handler ProbComp p) (count : ℕ) (state : M.State) :
    ProbComp.eval (OracleComp.iterate count (M.stutterStep handler) state) =
      Nat.iterateM count
        (M.stutterStep (handler.mapTarget fun computation => ProbComp.eval computation)) state := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [OracleComp.iterate_succ, ProbComp.eval_bind, ih, Nat.iterateM_succ]
      exact congrArg _ (funext (eval_stutterStep M handler))

section Run

variable [DecidableEq p.A]

/-- The step of a realization against a strict PPT handler is strict PPT on the state encoding.
The step reads the head, asks the handler at the exposed position and applies the transition to
the tagged answer; a returned state is left where it is. -/
private theorem Realization.isPPTOn_stutterStep {bd : Boundary multiTapePolyTime p α β}
    (R : Realization multiTapePolyTime bd) (handler : Handler ProbComp p)
    (hhandler : IsPPTOn bd.pos bd.idx fun position =>
      (fun answer => (⟨position, answer⟩ : p.Idx)) <$> handler position) :
    IsPPTOn R.state R.state (R.machine.stutterStep handler) := by
  rcases isEmpty_or_nonempty p.A with hempty | hnonempty
  · refine ComputableInPolyTime.id'.isPPTOn.congr fun state => ?_
    cases hview : R.machine.view state with
    | inl value => rw [R.machine.stutterStep_return handler hview]
    | inr query => exact isEmptyElim query.1
  obtain ⟨position₀⟩ := hnonempty
  have hhead : ComputableInPolyTime R.machine.head R.state (encSum bd.out bd.pos) := R.head_mem
  have hposition : ComputableInPolyTime
      (fun state => (R.machine.head state).elim (fun _ => position₀) fun position => position)
      R.state bd.pos :=
    (ComputableInPolyTime.sumElim (.const position₀) .id').comp hhead
  have hreturned : ComputableInPolyTime
      (fun state => (R.machine.head state).elim (fun _ => true) fun _ => false) R.state encBool :=
    (ComputableInPolyTime.sumElim (.const true) (.const false)).comp hhead
  have hquery := (hhandler.preprocess hposition).map_with
    (f := fun state index => R.machine.updateFlat (state, index)) R.computableInPolyTime_updateFlat
  refine (IsPPTOn.cond hreturned ComputableInPolyTime.id'.isPPTOn hquery).congr fun state => ?_
  cases hview : R.machine.view state with
  | inl value =>
      simp only [R.machine.head_eq_inl_of_view hview, Sum.elim_inl, ite_true,
        R.machine.stutterStep_return handler hview]
  | inr query =>
      rcases query with ⟨position, next⟩
      rw [R.machine.head_eq_inr_of_view hview, R.machine.stutterStep_query handler hview]
      dsimp only [Sum.elim_inr]
      simp only [Bool.false_eq_true, ite_false]
      exact (congrArg ProbComp.eval (Functor.map_map _ _ _)).trans
        (congrArg (fun next => ProbComp.eval (next <$> handler position))
          (funext fun answer => R.machine.updateFlat_of_view_query hview answer))

/-- Let `run` be a polynomial run at `multiTapePolyTime` on every input, whose allowed answers are
those the handler can return, and let it implement `program`. If the handler is strict PPT at the
boundary's position and index encodings, which is what the machine writes and reads, then the
handled program `fun input => (program input).liftM handler` is strict PPT at the boundary's input
and output encodings. -/
theorem PolyRun.isPPTOn {bd : Boundary multiTapePolyTime p α β}
    (handler : Handler ProbComp p)
    (hhandler : IsPPTOn bd.pos bd.idx fun position =>
      (fun answer => (⟨position, answer⟩ : p.Idx)) <$> handler position)
    (run : PolyRun multiTapePolyTime bd
      (fun position answer => answer ∈ (ProbComp.eval (handler position)).support) Set.univ)
    {program : α → FreeM p β} (himplements : run.machine.Implements program) :
    IsPPTOn bd.input bd.out fun input => (program input).liftM handler := by
  rcases isEmpty_or_nonempty α with hempty | hnonempty
  · exact (ComputableInPolyTime.of_finite (encIn := bd.input) (encOut := bd.out)
      fun input : α => isEmptyElim input).isPPTOn.congr fun input => isEmptyElim input
  obtain ⟨input₀⟩ := hnonempty
  obtain ⟨value₀, -⟩ := (ProbComp.eval ((program input₀).liftM handler)).support_nonempty
  let allows : ∀ position, p.B position → Prop := fun position answer =>
    answer ∈ (ProbComp.eval (handler position)).support
  obtain ⟨count, hcount, hrounds⟩ := run.exists_computableInPolyTime_rounds_le
  -- The loop: every iterated state is reachable by allowed answers, so it fits `space`.
  have hpreserve : ∀ input state, run.machine.ReachableUnder allows (run.machine.init input) state →
      ∀ next ∈ (ProbComp.eval (run.machine.stutterStep handler state)).support,
        run.machine.ReachableUnder allows (run.machine.init input) next := by
    intro input state hreach next hnext
    cases hview : run.machine.view state with
    | inl value =>
        rw [run.machine.stutterStep_return handler hview, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hnext
        exact hnext ▸ hreach
    | inr query =>
        rcases query with ⟨position, next'⟩
        rw [run.machine.stutterStep_query handler hview, ProbComp.eval_map,
          PMF.mem_support_map_iff] at hnext
        obtain ⟨answer, hanswer, rfl⟩ := hnext
        exact hreach.tail hview answer hanswer
  obtain ⟨hloop, -⟩ := IsPPTOn.iterate_spec hcount run.init_mem
    (run.isPPTOn_stutterStep handler hhandler)
    (fun input _ state => run.machine.ReachableUnder allows (run.machine.init input) state)
    (fun input => .refl _) (fun input _ state _ => hpreserve input state) run.polyBounded_space
    fun input _ state _ hreach => run.space_le input trivial state hreach
  refine (hloop.map (run.computableInPolyTime_getD_result? value₀)).congr fun input => ?_
  -- The law: the loop against the laws of the handler's answers is the handled program.
  have hcongr : (handler.mapTarget fun computation => ProbComp.eval computation).CongrUnder
      allows :=
    fun position _ f g hfg => PMF.bind_congr_on_support _ f g hfg
  have hlaw := himplements.map_some_liftM_eq_map_result?_iterateM_stutterStep _ hcongr
    ((run.resolves input trivial).mono (hrounds input))
  rw [ProbComp.eval_map, eval_iterate_stutterStep, ← PMF.monad_map_eq_map,
    ← Functor.map_map run.machine.result? (fun result => result.getD value₀),
    ← hlaw, Functor.map_map]
  exact (id_map' _).trans (ProbComp.eval_interpret handler (program input)).symm

/-- A polynomial run on `dom` against a strict PPT handler is strict PPT on the inputs in `dom`,
each encoded as an input. The run precomposed with the inclusion of `dom` is a run on every input
of the subtype, to which `PolyRun.isPPTOn` applies. -/
theorem PolyRun.isPPTOn_subtype {bd : Boundary multiTapePolyTime p α β} {dom : Set α}
    (handler : Handler ProbComp p)
    (hhandler : IsPPTOn bd.pos bd.idx fun position =>
      (fun answer => (⟨position, answer⟩ : p.Idx)) <$> handler position)
    (run : PolyRun multiTapePolyTime bd
      (fun position answer => answer ∈ (ProbComp.eval (handler position)).support) dom)
    {program : α → FreeM p β} (himplements : run.machine.Implements program) :
    IsPPTOn ((Function.Embedding.subtype (· ∈ dom)).trans bd.input) bd.out
      fun input : dom => (program input).liftM handler :=
  have hval : ComputableInPolyTime (Subtype.val : dom → α)
      ((Function.Embedding.subtype (· ∈ dom)).trans bd.input) bd.input :=
    .of_eq fun _ => rfl
  PolyRun.isPPTOn (bd := bd.withInput ((Function.Embedding.subtype (· ∈ dom)).trans bd.input))
    handler hhandler ((run.precomp hval).mono fun input _ => input.property)
    (run.implements_precomp hval himplements)

end Run

/-! ## The results of a call -/

/-- The polynomial bound on results that `PolyRun.call` takes as `out_le`, on every domain `s`,
from polynomial-time query and answer maps and the strict PPT handler certificate that
`PolyRun.isPPTOn` takes. The allowed answers are those the handler can give, as in
`PolyRun.isPPTOn`. The certificate bounds each encoded answer index by a polynomial in the encoded
position, hence in the input, and `PolyRun.exists_size_answer_le_of_size_idx_le` carries that
bound through the answer map. -/
theorem PolyRun.exists_size_answer_le_of_isPPTOn (bd : Boundary multiTapePolyTime p α β)
    {s : Set α} (handler : Handler ProbComp p)
    (hhandler : IsPPTOn bd.pos bd.idx fun position =>
      (fun answer => (⟨position, answer⟩ : p.Idx)) <$> handler position)
    {query : α → p.A} {answer : α × p.Idx → β}
    (hquery : ComputableInPolyTime query bd.input bd.pos)
    (hanswer : ComputableInPolyTime answer (encProd bd.input bd.idx) bd.out) :
    ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input ∈ s, ∀ direction, direction ∈ (ProbComp.eval (handler (query input))).support →
        HasSize.size bd.out (answer (input, ⟨query input, direction⟩)) ≤ bound input := by
  obtain ⟨c, d, hle⟩ := hhandler.length_le
  refine PolyRun.exists_size_answer_le_of_size_idx_le (bd := bd) (s := s) (query := query)
    (allows := fun position answer => answer ∈ (ProbComp.eval (handler position)).support)
    hanswer ⟨fun input => c * (HasSize.size bd.pos (query input) + 1) ^ d,
      ((isPolyBounded_size bd.pos).mul_succ_pow c d).comp hquery,
      fun input _ direction hdirection => hle (query input) _ ?_⟩
  have hmem := (PMF.mem_support_map_iff (fun answer => (⟨query input, answer⟩ : p.Idx)) _ _).mpr
    ⟨direction, hdirection, rfl⟩
  rwa [← ProbComp.eval_map] at hmem

/-! ## Handlers with finitely many kinds of request -/

/-- A handler whose positions fall into finitely many tagged families is strict PPT at the
position and index encodings, in the form `PolyRun.isPPTOn` takes.

A polynomial-time `tag` reads the family of a position. Each family `t` has its own payload and
answer encodings. `payload t` decodes the payload from a position, `procedure t` answers it, and
`reply t` encodes a position with an answer as an index. The procedure is strict PPT on the
payload encoding, and both maps run in polynomial time. `hlaw` says that, at each position, the
handler's tagged answers have the law of the family's procedure, read back through `reply`. The
payload and reply maps are total; their values at positions of other families never reach the
result. -/
theorem _root_.PFunctor.Handler.isPPTOn_of_finite_cases {Tag : Type} [Finite Tag]
    {positionEncoding : p.A ↪ List Bool} {indexEncoding : p.Idx ↪ List Bool}
    {tagEncoding : Tag ↪ List Bool} {Payload Answer : Tag → Type}
    {payloadEncoding : ∀ t, Payload t ↪ List Bool} {answerEncoding : ∀ t, Answer t ↪ List Bool}
    (handler : Handler ProbComp p) {tag : p.A → Tag} {payload : ∀ t, p.A → Payload t}
    {procedure : ∀ t, Payload t → ProbComp (Answer t)} {reply : ∀ t, p.A → Answer t → p.Idx}
    (htag : ComputableInPolyTime tag positionEncoding tagEncoding)
    (hpayload : ∀ t, ComputableInPolyTime (payload t) positionEncoding (payloadEncoding t))
    (hprocedure : ∀ t, IsPPTOn (payloadEncoding t) (answerEncoding t) (procedure t))
    (hreply : ∀ t, ComputableInPolyTime (fun pair : p.A × Answer t => reply t pair.1 pair.2)
      (encProd positionEncoding (answerEncoding t)) indexEncoding)
    (hlaw : ∀ position,
      ProbComp.eval ((fun answer => (⟨position, answer⟩ : p.Idx)) <$> handler position) =
        ProbComp.eval (reply (tag position) position <$>
          procedure (tag position) (payload (tag position) position))) :
    IsPPTOn positionEncoding indexEncoding fun position =>
      (fun answer => (⟨position, answer⟩ : p.Idx)) <$> handler position :=
  (IsPPTOn.finite_cases (branch := fun t position => reply t position <$>
    procedure t (payload t position)) htag fun t =>
      ((hprocedure t).preprocess (hpayload t)).map_with (hreply t)).congr
    fun position => (hlaw position).symm

end PFunctor.DynSystem.DynComputation
