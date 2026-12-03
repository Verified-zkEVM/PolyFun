/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Probabilistic.PPT
-- frontier: CslibFrontier.Computability.Probabilistic.Adaptive
-- frontier: CslibFrontier.Computability.Probabilistic.Finite

public import PolyFun.PFunctor.Handler.Free
public import PolyFun.Realizability.PolyRun
public import PolyFunFrontier.Realizability.MultiTape
public import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Computability.Probabilistic.Finite
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Probability.PMF.Bind

/-!
# Machine adequacy for polynomial runs

A `PolyRun` at `StepClass.multiTapePolyTime` is a machine whose step maps are computed in
polynomial time by deterministic multi-tape machines, whose allowed runs take polynomially many
rounds, and whose reachable states have polynomially bounded encodings. Run against a handler that
is strict PPT at the boundary's position and index encodings, such a machine is a uniform
probabilistic polynomial-time program in cslib-frontier's sense (`PolyRun.isPPTOn`). The size of a
value is the length of its encoding, and these sizes satisfy `StepClass.IsPolySize`.

The proof runs the machine as a bounded loop of `DynComputation.stutterStep`. One step reads the
head, calls the handler at the exposed position and applies the transition to the tagged answer.
The loop runs for a polynomial clock that bounds `rounds`; a returned state stays where it is, so
the extra steps change nothing. Every state the loop reaches is reachable by answers the handler can
give, so `space` bounds its encoding, as cslib-frontier's loop rule `IsPPTOn.iterate_spec` requires.
At the monad `PMF`, `DynComputation.Implements.map_some_liftM_eq_iterateM` identifies the law of the
loop with the handled program.

`Handler.isPPTOn_of_finite_cases` gives the handler certificate for an interface whose positions
fall into finitely many tagged families, each answered by a strict PPT procedure on its own payload
encoding. The open adequacy statements over cslib-frontier's word oracle interface are in
`PolyFunFrontier/Realizability/Adequacy/Oracle.lean`.

Each hypothesis blocks a known failure:

* the realization pins `init`, so no advice enters the initial state;
* `rounds_poly` excludes a loop of exponentially many free steps;
* `space_le` excludes a value that doubles each round, which per-step admissibility allows;
* the handler certificate in `PolyRun.isPPTOn` excludes a non-dyadic sampler.

## Main statements

* `PFunctor.StepClass.multiTapePolyTime.instIsPolySize`: encoding lengths grow polynomially along
  polynomial-time maps and in the components of a pair.
* `PFunctor.DynSystem.DynComputation.PolyRun.isPPTOn`: a polynomial run against a strict PPT
  handler gives `IsPPTOn` for the handled program it implements.
* `PFunctor.Handler.isPPTOn_of_finite_cases`: a handler built from finitely many strict PPT
  procedures, selected by a polynomial-time tag, is strict PPT at the position and index encodings.
-/

@[expose] public section

open Turing.MultiTapeTM

universe u

namespace PFunctor.StepClass

/-! ## Sizes of encoded values -/

/-- The size of a value is the length of its encoding, the measure in Frontier's clocks. -/
instance multiTapePolyTime.instHasSize : multiTapePolyTime.{u}.HasSize where
  size encode value := (encode value).length

/-- Sizes are polynomial along polynomial-time maps, whose output length is bounded by their
running time, and in the components of a framed pair. -/
instance multiTapePolyTime.instIsPolySize : multiTapePolyTime.{u}.IsPolySize where
  size_hom hf := hf.polyBounded_length.exists_le
  size_prod_le a b := ⟨2, 1, fun x y => by
    change (encPair a b (x, y)).length ≤ 2 * ((a x).length + (b y).length + 1) ^ 1
    rw [length_encPair, pow_one]
    dsimp only
    omega⟩

end PFunctor.StepClass

namespace PFunctor.DynSystem.DynComputation

open Cslib Cslib.Probability StepClass

/-! ## Closed runs -/

variable {p : PFunctor.{0, 0}} {α β : Type}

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
  have hupdate : ComputableInPolyTime R.machine.updateFlat (encPair R.state bd.idx) R.state :=
    ComputableInPolyTime.optionGetDWithInput R.update_mem (ComputableInPolyTime.fst _ _)
  have hquery := (hhandler.preprocess hposition).map_with
    (f := fun state index => R.machine.updateFlat (state, index)) hupdate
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

/-- A polynomial run against a strict PPT handler is strict PPT.

The answers a run must cover are those the handler can return. The handler is certified at the
boundary's position and index encodings, which is what the machine writes and reads. -/
theorem PolyRun.isPPTOn {bd : Boundary multiTapePolyTime p α β}
    (handler : Handler ProbComp p)
    (hhandler : IsPPTOn bd.pos bd.idx fun position =>
      (fun answer => (⟨position, answer⟩ : p.Idx)) <$> handler position)
    (run : PolyRun multiTapePolyTime bd fun position answer =>
      answer ∈ (ProbComp.eval (handler position)).support)
    {program : α → FreeM p β} (himplements : run.machine.Implements program) :
    IsPPTOn bd.input bd.out fun input => (program input).liftM handler := by
  rcases isEmpty_or_nonempty α with hempty | hnonempty
  · exact (ComputableInPolyTime.of_finite (encIn := bd.input) (encOut := bd.out)
      fun input : α => isEmptyElim input).isPPTOn.congr fun input => isEmptyElim input
  obtain ⟨input₀⟩ := hnonempty
  obtain ⟨value₀, -⟩ := (ProbComp.eval ((program input₀).liftM handler)).support_nonempty
  let allows : ∀ position, p.B position → Prop := fun position answer =>
    answer ∈ (ProbComp.eval (handler position)).support
  -- The clock: the polynomial envelope of the rounds, in unary.
  obtain ⟨c, d, hrounds⟩ : ∃ c d : ℕ, ∀ input,
      run.rounds input ≤ c * ((bd.input input).length + 1) ^ d := run.rounds_poly
  have hcount : ComputableInPolyTime (fun input => c * ((bd.input input).length + 1) ^ d)
      bd.input encUnary :=
    ((ComputableInPolyTime.unary_eval (Polynomial.C c * (Polynomial.X + 1) ^ d)).comp
      (ComputableInPolyTime.encoding_length bd.input)).of_enc_eq fun input => by simp
  -- The loop: every iterated state is reachable by allowed answers, so it fits `space`.
  have hspace : PolyBounded (fun input => (bd.input input).length) run.space := by
    obtain ⟨c', d', h⟩ := run.space_poly
    exact PolyBounded.of_forall_le c' d' h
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
    (fun input => .refl _) (fun input _ state _ => hpreserve input state) hspace
    fun input _ state _ hreach => run.space_le input state hreach
  -- The readout: the returned value of a returned state.
  have hreadout : ComputableInPolyTime
      (fun state => (run.machine.head state).elim (fun value => value) fun _ => value₀)
      run.state bd.out :=
    (ComputableInPolyTime.sumElim .id' (.const value₀)).comp run.head_mem
  refine (hloop.map hreadout).congr fun input => ?_
  -- The law: the loop against the laws of the handler's answers is the handled program.
  have hcongr : (handler.mapTarget fun computation => ProbComp.eval computation).CongrUnder
      allows :=
    fun position _ f g hfg => PMF.bind_congr_on_support _ f g hfg
  have hlaw := himplements.map_some_liftM_eq_iterateM _ hcongr
    ((run.resolves input).mono (hrounds input))
  have hreadout_eq : (fun state => (run.machine.head state).elim (fun value => value)
      fun _ => value₀) = fun state => (run.machine.result? state).getD value₀ := by
    funext state
    cases hview : run.machine.view state with
    | inl value => simp [run.machine.head_eq_inl_of_view hview, result?_return _ hview]
    | inr query => simp [run.machine.head_eq_inr_of_view hview, result?_query _ hview]
  rw [ProbComp.eval_map, eval_iterate_stutterStep, ← PMF.monad_map_eq_map, hreadout_eq,
    ← Functor.map_map run.machine.result? (fun result => result.getD value₀),
    ← hlaw, Functor.map_map]
  exact (id_map' _).trans (ProbComp.eval_interpret handler (program input)).symm

end Run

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
      (encPair positionEncoding (answerEncoding t)) indexEncoding)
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
