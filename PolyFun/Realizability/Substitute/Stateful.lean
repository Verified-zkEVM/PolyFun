/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.Substitute
public import PolyFun.PFunctor.Handler.CostedOn
public import PolyFun.PFunctor.Handler.Stateful

/-!
# Substituting a stateful handler

A stateful handler `h : Handler.Stateful (FreeM r) σ p` answers each request of `p` from a state in
`σ` with a program over `r` that returns the answer and the next state. Running a program over `p`
through it from `init input` gives `h.run (program input) (init input)`, a program over `r` that
returns the value with the last state. A lazily sampled random oracle, a cache in front of a
stateless sampler, is such a handler: it answers a call it has recorded without a call, and
forwards any other call once and records the answer. This file composes polynomial runs along that
substitution, as `PolyFun/Realizability/Substitute.lean` does for a stateless free handler.

In the category of comonoids that Niu and Spivak write `Cat♯`, what the answering side remembers is
a state comonoid `σy^σ` ([NS24], Example 7.19), and a stateful handler that forwards each call once
is a lens `p ⊗ σy^σ → r` (`StatefulLens.equivLens`). `PolyRun.substituteStateful` is what that
reading becomes at the level of runs, for handlers that make any number of calls per request. It is
stated in run terms because it needs the sizes of encoded states.

`PolyRun.substituteStateful` runs the outer machine as a loop (`PolyRun.loop`) whose loop state is
a state of the outer machine paired with a state of the handler. One iteration,
`PolyRun.substituteStatefulBody`, returns the value with the handler's state at a state that has
returned. At a state that exposes a request, it runs the stateful implementation family
`fun x => (fun y => (⟨x.1, y.1⟩, y.2)) <$> (h x.1).run x.2` at the request and the handler's state,
and steps the outer machine with the answer index it returns, keeping the next state of the handler.
The family's run has the boundary `bd.statefulImplementation stateRep posRep idxRep`. The loop
makes the call `tick` between iterations, so the composite implements
`(h.thenTick tick).run (program input) (init input)` (`PolyRun.implements_substituteStateful`).
The handler's state stays beside the outer state rather than inside the positions, so `σ` needs no
decidable equality and no round compares encoded states.

The outer run covers the answers that `h` can return from the states of an invariant `inv` along
the allowed answers, `h.answersUnder inv allows`. The space of the loop needs a bound on the
handler's state across iterations. A polynomial bound on the next state in terms of the state
before does not give one: doubling the state at each request is polynomial in one step and
exponential over `n` requests. The rule therefore asks for additive growth
(`Handler.Stateful.GrowsAdditively`): from a state of `inv`, every answer at `position` comes with
a next state of `inv` at most `growth position` larger, with `growth` polynomial in the size of the
position. The loop's invariant then bounds the handler's state by the size of `init input` plus
`G input` per round of the outer run, where `G input` bounds the growth at the requests that the
outer run exposes from `input`. It is stated without subtraction: the size of the state plus
`G input` per round left is at most the size of `init input` plus `G input` per round at the start.

On programs, `Handler.Stateful.leavesSatisfyUnder_run` gives the same bound: a program within the
budget `B` under a charge that dominates the growth ends in a state at most `B` larger, and
`Handler.Stateful.leavesSatisfyUnder_run_of_callsIn` gives `k * G` for `k` calls at positions of
growth at most `G`. With `Handler.Stateful.GrowsAdditively.thenTick` and
`Handler.Stateful.answersUnder_of_thenTick` they bound the last state of the composite.

Over `r + y` with the silent call as `tick`, the composite erases to
`h.run (program input) (init input)` (`IsPolyRealizableWithSilentOn.substituteStateful`). That rule
substitutes `h.mapLensInl`, which makes the calls of `h` as calls to `r`, and erases with
`Handler.Stateful.liftM_eraseSilent_run_thenTick`. It takes a derivation of the program over `p`
without silent calls.

## Main definitions

* `PFunctor.Handler.Stateful.answersUnder`: the answers a stateful handler can return from the
  states of an invariant along allowed answers.
* `PFunctor.Handler.Stateful.thenTick`: a stateful handler followed by the call `tick` after each
  answer.
* `PFunctor.Handler.Stateful.GrowsAdditively`: each answer grows the handler's state by at most an
  amount that depends on the request.
* `PFunctor.Handler.Stateful.mapLensInl`: a stateful handler relabelled into `r + y`.
* `PFunctor.DynSystem.DynComputation.Boundary.statefulImplementation`: the boundary of a family that
  answers the requests of a boundary from a state, over another interface.
* `PFunctor.DynSystem.DynComputation.PolyRun.substituteStatefulBody`: one iteration of the outer
  machine, answering a request by the handler from its state.
* `PFunctor.DynSystem.DynComputation.PolyRun.substituteStateful`: the polynomial run of a program
  with a stateful handler substituted.

## Main statements

* `PFunctor.Handler.Stateful.leavesSatisfyUnder_run`,
  `PFunctor.Handler.Stateful.leavesSatisfyUnder_run_of_callsIn`: the last state of a stateful run
  is at most the budget, or the calls times the growth, larger than the first.
* `PFunctor.DynSystem.DynComputation.PolyRun.implements_substituteStateful`: the composite
  implements the program run through the handler, with the call `tick` after each answer.
* `PFunctor.DynSystem.DynComputation.IsPolyRealizableOn.substituteStateful`: the closure rule of
  stateful substitution.
* `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilentOn.substituteStateful`: the closure
  rule with the call after each answer silent, whose conclusion names the program run through the
  handler.

## References

Niu and Spivak [NS24]; see `REFERENCES.md`.
-/

public section

universe u v uA uA' uB

namespace PFunctor

/-! ## Stateful handlers along allowed answers -/

namespace Handler.Stateful

variable {p : PFunctor.{uA, uB}} {r : PFunctor.{uA', uB}} {σ : Type uB}

/-- The answers at a request that the program of `h` can return along the answers that `allows`
admits, from some state of `inv`. -/
def answersUnder (h : Stateful (FreeM r) σ p) (inv : σ → Prop)
    (allows : ∀ position, r.B position → Prop) : ∀ position, p.B position → Prop :=
  fun position direction => ∃ state, inv state ∧
    ∃ state', (direction, state') ∈ ((h position).run state).reachableUnder allows

@[simp] theorem answersUnder_iff (h : Stateful (FreeM r) σ p) (inv : σ → Prop)
    (allows : ∀ position, r.B position → Prop) (position : p.A) (direction : p.B position) :
    h.answersUnder inv allows position direction ↔ ∃ state, inv state ∧
      ∃ state', (direction, state') ∈ ((h position).run state).reachableUnder allows := Iff.rfl

/-- Answer each request with the program of `h`, then make the call `tick`, ignore its answer, and
return the answer and the next state of `h`. -/
@[expose]
def thenTick (h : Stateful (FreeM r) σ p) (tick : r.A) : Stateful (FreeM r) σ p where
  toFun position := StateT.mk fun state => ((h position).run state).bind fun result =>
    (FreeM.lift tick).bind fun _ => FreeM.pure result

@[simp] theorem run_thenTick_apply (h : Stateful (FreeM r) σ p) (tick : r.A) (position : p.A)
    (state : σ) :
    (h.thenTick tick position).run state = ((h position).run state).bind fun result =>
      (FreeM.lift tick).bind fun _ => FreeM.pure result := rfl

/-- `h.GrowsAdditively inv allows size growth`: from a state of `inv`, every answer that the program
of `h` can return at `position` along the answers that `allows` admits comes with a next state of
`inv` whose size is at most the size of the state plus `growth position`. -/
def GrowsAdditively (h : Stateful (FreeM r) σ p) (inv : σ → Prop)
    (allows : ∀ position, r.B position → Prop) (size : σ → ℕ) (growth : p.A → ℕ) : Prop :=
  ∀ position state, inv state → ((h position).run state).LeavesSatisfyUnder allows
    fun result => inv result.2 ∧ size result.2 ≤ size state + growth position

theorem growsAdditively_iff (h : Stateful (FreeM r) σ p) (inv : σ → Prop)
    (allows : ∀ position, r.B position → Prop) (size : σ → ℕ) (growth : p.A → ℕ) :
    h.GrowsAdditively inv allows size growth ↔ ∀ position state, inv state →
      ((h position).run state).LeavesSatisfyUnder allows
        fun result => inv result.2 ∧ size result.2 ≤ size state + growth position := Iff.rfl

variable {h : Stateful (FreeM r) σ p} {inv : σ → Prop} {allows : ∀ position, r.B position → Prop}
  {tick : r.A}

/-- The call `tick` after each answer adds no answer. -/
theorem answersUnder_of_thenTick {position : p.A} {direction : p.B position}
    (hdirection : (h.thenTick tick).answersUnder inv allows position direction) :
    h.answersUnder inv allows position direction := by
  obtain ⟨state, hstate, state', hreach⟩ := hdirection
  rw [run_thenTick_apply, FreeM.reachableUnder_bind'] at hreach
  simp only [Set.mem_iUnion, exists_prop] at hreach
  obtain ⟨result, hresult, hreach⟩ := hreach
  rw [FreeM.reachableUnder_bind'] at hreach
  simp only [FreeM.reachableUnder_lift, Set.mem_iUnion, exists_prop] at hreach
  obtain ⟨_, _, rfl⟩ := hreach
  exact ⟨state, hstate, state', hresult⟩

/-- The call `tick` after each answer keeps the states, so it keeps additive growth. -/
theorem GrowsAdditively.thenTick {size : σ → ℕ} {growth : p.A → ℕ}
    (hh : h.GrowsAdditively inv allows size growth) (tick : r.A) :
    (h.thenTick tick).GrowsAdditively inv allows size growth := fun position state hstate => by
  rw [run_thenTick_apply, FreeM.leavesSatisfyUnder_bind_iff]
  exact (hh position state hstate).mono fun _ hresult _ _ => hresult

/-- The induction behind `Handler.Stateful.leavesSatisfyUnder_run`, from an amount already spent. -/
private theorem leavesSatisfyUnder_run_aux {size : σ → ℕ} {growth : p.A → ℕ}
    (hh : h.GrowsAdditively inv allows size growth) {β : Type uB} {c : p.A → ℕ} {B : ℕ}
    (base : ℕ) (x : FreeM p β) :
    ∀ {spent : ℕ} {state : σ}, inv state → size state ≤ base + spent →
      x.IsChargeBoundUnder c (h.answersUnder inv allows) B spent →
      (x.restrict (h.answersUnder inv allows)).CallsIn {position | growth position ≤ c position} →
        (h.run x state).LeavesSatisfyUnder allows
          fun result => inv result.2 ∧ size result.2 ≤ base + B := by
  induction x using FreeM.rec with
  | pure value =>
      intro spent state hstate hsize hx _
      exact ⟨hstate, hsize.trans (Nat.add_le_add_left hx base)⟩
  | liftBind position next ih =>
      intro spent state hstate hsize hx hc
      rw [run_liftBind]
      change FreeM.LeavesSatisfyUnder allows _ (FreeM.bind _ _)
      rw [FreeM.leavesSatisfyUnder_bind_iff, FreeM.leavesSatisfyUnder_iff_forall_reachable]
      intro result hresult
      obtain ⟨hinv, hle⟩ := (FreeM.leavesSatisfyUnder_iff_forall_reachable _ _ _).1
        (hh position state hstate) result hresult
      have hdirection : h.answersUnder inv allows position result.1 :=
        ⟨state, hstate, result.2, hresult⟩
      have hgrowth : growth position ≤ c position := hc.1
      exact ih result.1 hinv (by omega) (hx.2 result.1 hdirection) (hc.2 ⟨result.1, hdirection⟩)

/-- **The states of a stateful run.** Let `h` grow additively by `growth`, and let `x` be within the
budget `B` under the charge `c`, along the answers that `h` can return from states of `inv`, calling
only positions whose growth is at most their charge. Running `x` through `h` from a state of `inv`
ends, along the answers that `allows` admits, in a state of `inv` whose size is at most the size of
the first state plus `B`.

With `c := growth` the hypothesis on calls holds of every program; with constant charges it is a
bound on the growth at the positions that `x` calls
(`Handler.Stateful.leavesSatisfyUnder_run_of_callsIn`). -/
theorem leavesSatisfyUnder_run {size : σ → ℕ} {growth : p.A → ℕ}
    (hh : h.GrowsAdditively inv allows size growth) {β : Type uB} {x : FreeM p β} {c : p.A → ℕ}
    {B : ℕ} (hx : x.IsChargeBoundUnder c (h.answersUnder inv allows) B)
    (hc : (x.restrict (h.answersUnder inv allows)).CallsIn
      {position | growth position ≤ c position})
    {state : σ} (hstate : inv state) :
    (h.run x state).LeavesSatisfyUnder allows
      fun result => inv result.2 ∧ size result.2 ≤ size state + B :=
  leavesSatisfyUnder_run_aux hh (size state) x hstate (Nat.le_add_right _ 0) hx hc

/-- **Rounds times growth.** Let `h` grow additively by `growth`, and let `x` make at most `k` calls
along the answers that `h` can return from states of `inv`, each at a position whose growth is at
most `G`. Running `x` through `h` from a state of `inv` ends, along the answers that `allows`
admits, in a state of `inv` whose size is at most the size of the first state plus `k * G`. -/
theorem leavesSatisfyUnder_run_of_callsIn {size : σ → ℕ} {growth : p.A → ℕ}
    (hh : h.GrowsAdditively inv allows size growth) {β : Type uB} {x : FreeM p β} {k G : ℕ}
    (hk : x.IsChargeBoundUnder (fun _ => 1) (h.answersUnder inv allows) k)
    (hG : (x.restrict (h.answersUnder inv allows)).CallsIn {position | growth position ≤ G})
    {state : σ} (hstate : inv state) :
    (h.run x state).LeavesSatisfyUnder allows
      fun result => inv result.2 ∧ size result.2 ≤ size state + k * G := by
  let scale : ℕ →+o ℕ :=
    { toFun := fun n => n * G
      map_zero' := zero_mul G
      map_add' := fun m n => add_mul m n G
      monotone' := fun _ _ hmn => Nat.mul_le_mul_right G hmn }
  have hx := hk.map scale
  rw [map_zero] at hx
  exact leavesSatisfyUnder_run hh (c := fun _ => G)
    (hx.mono_charge fun _ => (one_mul G).ge) hG hstate

end Handler.Stateful

/-! ## Stateful handlers with silent calls -/

namespace Handler.Stateful

variable {p : PFunctor.{uA, u}} {r : PFunctor.{u, u}} {σ : Type u}

/-- A stateful handler relabelled into `r + y` along `Lens.inl`: it makes the calls of `h` as calls
to `r`, and no silent call. -/
@[expose]
def mapLensInl (h : Stateful (FreeM r) σ p) : Stateful (FreeM (r + y.{u, u})) σ p where
  toFun position := StateT.mk fun state ↦
    ((h position).run state).mapLens (Lens.inl (Q := y.{u, u}))

@[simp] theorem run_mapLensInl_apply (h : Stateful (FreeM r) σ p) (position : p.A) (state : σ) :
    (h.mapLensInl position).run state =
      ((h position).run state).mapLens (Lens.inl (Q := y.{u, u})) := rfl

/-- The answers that `h.mapLensInl` can return from the states of `inv`, along the allowed answers
of `r` and every silent answer, are those of `h`. -/
theorem answersUnder_mapLensInl (h : Stateful (FreeM r) σ p) (inv : σ → Prop)
    (allows : ∀ position, r.B position → Prop) :
    h.mapLensInl.answersUnder inv (allowsLeft allows) = h.answersUnder inv allows := by
  funext position direction
  simp only [answersUnder_iff, run_mapLensInl_apply, FreeM.reachableUnder_allowsLeft_eraseSilent,
    liftM_mapLens_inl_eraseSilent]

/-- `h.mapLensInl` grows additively along the allowed answers of `r` and every silent answer
exactly when `h` grows additively along the allowed answers. -/
theorem growsAdditively_mapLensInl_iff (h : Stateful (FreeM r) σ p) (inv : σ → Prop)
    (allows : ∀ position, r.B position → Prop) (size : σ → ℕ) (growth : p.A → ℕ) :
    h.mapLensInl.GrowsAdditively inv (allowsLeft allows) size growth ↔
      h.GrowsAdditively inv allows size growth := by
  simp only [growsAdditively_iff, run_mapLensInl_apply,
    FreeM.leavesSatisfyUnder_iff_forall_reachable, FreeM.reachableUnder_allowsLeft_eraseSilent,
    liftM_mapLens_inl_eraseSilent]

/-- Running a program through `h.mapLensInl`, with the silent call after each answer, erases to
running it through `h`. -/
theorem liftM_eraseSilent_run_thenTick (h : Stateful (FreeM r) σ p) {β : Type u} (x : FreeM p β)
    (state : σ) :
    ((h.mapLensInl.thenTick (.inr PUnit.unit)).run x state).liftM (eraseSilent r) =
      h.run x state := by
  induction x using FreeM.rec generalizing state with
  | pure value => rfl
  | liftBind position next ih =>
      rw [run_liftBind, run_liftBind, FreeM.liftM_bind, run_thenTick_apply,
        liftM_eraseSilent_bind_tick, run_mapLensInl_apply, liftM_mapLens_inl_eraseSilent]
      exact congrArg _ (funext fun result ↦ ih result.1 result.2)

end Handler.Stateful

namespace DynSystem.DynComputation

open StepClass

variable {p : PFunctor.{u, u}} {α β σ : Type u}

/-! ## The boundary of a stateful implementation -/

namespace Boundary

variable {C : StepClass.{u, v}} [P : C.HasProd] {r : PFunctor.{u, u}}

/-- The boundary of a family that answers the requests of `bd` from a state, over the interface
`r`. Its input is a position of `bd` with a state, and its result an answer index of `bd` with the
next state. `stateRep` represents the states, and `posRep` and `idxRep` the positions and answer
indices of `r`. -/
@[expose, implicit_reducible]
def statefulImplementation (bd : Boundary C p α β) (stateRep : C.Str σ) (posRep : C.Str r.A)
    (idxRep : C.Str r.Idx) : Boundary C r (p.A × σ) (p.Idx × σ) :=
  ⟨P.prod bd.pos stateRep, P.prod bd.idx stateRep, posRep, idxRep⟩

@[simp] theorem statefulImplementation_input (bd : Boundary C p α β) (stateRep : C.Str σ)
    (posRep : C.Str r.A) (idxRep : C.Str r.Idx) :
    (bd.statefulImplementation stateRep posRep idxRep).input = P.prod bd.pos stateRep := rfl

@[simp] theorem statefulImplementation_out (bd : Boundary C p α β) (stateRep : C.Str σ)
    (posRep : C.Str r.A) (idxRep : C.Str r.Idx) :
    (bd.statefulImplementation stateRep posRep idxRep).out = P.prod bd.idx stateRep := rfl

@[simp] theorem statefulImplementation_pos (bd : Boundary C p α β) (stateRep : C.Str σ)
    (posRep : C.Str r.A) (idxRep : C.Str r.Idx) :
    (bd.statefulImplementation stateRep posRep idxRep).pos = posRep := rfl

@[simp] theorem statefulImplementation_idx (bd : Boundary C p α β) (stateRep : C.Str σ)
    (posRep : C.Str r.A) (idxRep : C.Str r.Idx) :
    (bd.statefulImplementation stateRep posRep idxRep).idx = idxRep := rfl

end Boundary

/-! ## The polynomial run of a stateful substitution -/

variable {r : PFunctor.{u, u}} [DecidableEq p.A]
  {C : StepClass.{u, v}} [P : C.HasProd] [S : C.HasSum] [O : C.HasOption]
  {bd : Boundary C p α β} {allows : ∀ position, r.B position → Prop} {s : Set α} {t : Set p.A}
  {stateRep : C.Str σ} {posRep : C.Str r.A} {idxRep : C.Str r.Idx} {tick : r.A}
  {h : Handler.Stateful (FreeM r) σ p} {inv : σ → Prop} {program : α → FreeM p β}

namespace PolyRun

section SubstituteStateful

/-- A returned value of the outer machine, paired with the state of the handler. -/
private theorem substituteStatefulReturn_mem (R : Realization C bd) :
    C.Hom (P.prod bd.out (P.prod R.state stateRep))
      (S.sum (P.prod R.state stateRep) (P.prod bd.out stateRep)) fun x ↦ Sum.inr (x.1, x.2.2) :=
  C.comp_mem (P.pair_mem (P.fst_mem _ _) (C.comp_mem (P.snd_mem _ _) (P.snd_mem _ _)))
    (S.inr_mem _ _)

/-- The request of the outer machine, paired with the state of the handler. -/
private theorem substituteStatefulInput_mem (R : Realization C bd) :
    C.Hom (P.prod bd.pos (P.prod R.state stateRep)) (P.prod bd.pos stateRep)
      fun x ↦ (x.1, x.2.2) :=
  P.pair_mem (P.fst_mem _ _) (C.comp_mem (P.snd_mem _ _) (P.snd_mem _ _))

/-- The step of the outer machine with the answer index the handler returns, paired with the next
state of the handler. -/
private theorem substituteStatefulNext_mem [C.HasOptionGetD] (R : Realization C bd) :
    C.Hom (P.prod (P.prod bd.idx stateRep) (P.prod bd.pos (P.prod R.state stateRep)))
      (S.sum (P.prod R.state stateRep) (P.prod bd.out stateRep))
      fun x ↦ Sum.inl (R.machine.updateFlat (x.2.2.1, x.1.1), x.1.2) :=
  C.comp_mem
    (P.pair_mem
      (C.comp_mem
        (P.pair_mem
          (C.comp_mem (P.snd_mem _ _) (C.comp_mem (P.snd_mem _ _) (P.fst_mem _ _)))
          (C.comp_mem (P.fst_mem _ _) (P.fst_mem _ _)))
        R.updateFlat_mem)
      (C.comp_mem (P.fst_mem _ _) (P.snd_mem _ _)))
    (S.inl_mem _ _)

/-- The case analysis of a stateful substitution's loop state: the value of a returned outer state,
or the request of an outer state that exposes one, each paired with the loop state. -/
private theorem substituteStatefulTest_mem [C.IsDistributive] (R : Realization C bd) :
    C.Hom (P.prod R.state stateRep)
      (S.sum (P.prod bd.out (P.prod R.state stateRep)) (P.prod bd.pos (P.prod R.state stateRep)))
      fun x ↦ Sum.map (·, x) (·, x) (R.machine.head x.1) :=
  IsDistributive.withInput_mem (a := bd.out) (b := bd.pos)
    (f := fun x : R.machine.State × σ ↦ R.machine.head x.1)
    ((C.comp_mem (P.fst_mem R.state stateRep) R.head_mem).congr fun _ ↦ rfl)

variable [C.HasSize]

/-- A function polynomial in the size of a position is polynomial in the input at every request
that a polynomial run exposes at a state it reaches from an input in its domain. -/
private theorem exists_position_le [C.IsPolySize] {allowsP : ∀ position, p.B position → Prop}
    (R : PolyRun C bd allowsP s) {g : p.A → ℕ} (hg : IsPolyBounded bd.pos g) :
    ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input ∈ s, ∀ state, R.machine.ReachableUnder allowsP (R.machine.init input) state →
        ∀ position next, R.machine.view state = Sum.inr ⟨position, next⟩ →
          g position ≤ bound input := by
  obtain ⟨c₁, d₁, hhead⟩ := R.head_mem.isPolyBounded_size
  obtain ⟨c₂, d₂, hpayload⟩ := exists_size_le_size_inr bd.out bd.pos
  obtain ⟨bound, hbound, hle⟩ := hg.exists_le_of_size_le
    ((R.space_poly.mul_succ_pow c₁ d₁).mul_succ_pow c₂ d₂)
  refine ⟨bound, hbound, fun input hinput state hstate position next hview ↦
    hle input position ?_⟩
  refine (hpayload position).trans ?_
  have hsize : HasSize.size bd.head (R.machine.head state) ≤
      c₁ * (HasSize.size R.state state + 1) ^ d₁ := hhead state
  rw [head_eq_inr_of_view R.machine hview] at hsize
  gcongr
  exact hsize.trans (by gcongr; exact R.space_le input hinput state hstate)

/-- The loop invariant of a stateful substitution from `input`: the outer state is reachable, the
handler's state satisfies `inv`, and its size plus `G input` per round left is at most the size of
the first state plus `G input` per round at the start. -/
private def StatefulInvariant (R : PolyRun C bd (h.answersUnder inv allows) s)
    (stateRep : C.Str σ) (init : α → σ) (G : α → ℕ) (input : α)
    (x : R.machine.State × σ) : Prop :=
  R.machine.ReachableUnder (h.answersUnder inv allows) (R.machine.init input) x.1 ∧ inv x.2 ∧
    HasSize.size stateRep x.2 +
        sInf {k | R.machine.ResolvesInUnder (h.answersUnder inv allows) k x.1} * G input ≤
      HasSize.size stateRep (init input) +
        sInf {k | R.machine.ResolvesInUnder (h.answersUnder inv allows) k (R.machine.init input)} *
          G input

/-- The state bound of the invariant: the handler's state has size at most the size of the first
state plus `G input` per round of the outer run. -/
private theorem StatefulInvariant.size_le {R : PolyRun C bd (h.answersUnder inv allows) s}
    {init : α → σ} {G : α → ℕ} {input : α} (hinput : input ∈ s) {x : R.machine.State × σ}
    (hx : StatefulInvariant R stateRep init G input x) :
    HasSize.size stateRep x.2 ≤ HasSize.size stateRep (init input) + R.rounds input * G input :=
  (Nat.le_add_right _ _).trans (hx.2.2.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.sInf_le (R.resolves input hinput))) _))

/-- Each iteration of a stateful substitution from a loop state of the invariant hands back, along
allowed answers, a loop state of the invariant with fewer rounds left. -/
private theorem wpFold_substituteStatefulBody (R : PolyRun C bd (h.answersUnder inv allows) s)
    {init : α → σ} {growth : p.A → ℕ} {G : α → ℕ}
    (hG : ∀ input ∈ s, ∀ state,
      R.machine.ReachableUnder (h.answersUnder inv allows) (R.machine.init input) state →
        ∀ position next, R.machine.view state = Sum.inr ⟨position, next⟩ →
          growth position ≤ G input)
    (hgrowth : h.GrowsAdditively inv allows (HasSize.size stateRep) growth)
    (input : α) (hinput : input ∈ s) (x : R.machine.State × σ)
    (hx : StatefulInvariant R stateRep init G input x) :
    FreeM.wpFold (OpSpec.demonicUnder allows)
      (Sum.elim (fun y ↦ FreeM.pure (Sum.inr (y.1, y.2.2)))
        (fun y ↦ FreeM.map (fun z ↦ Sum.inl (R.machine.updateFlat (z.2.2.1, z.1.1), z.1.2))
          (FreeM.map (fun value ↦ (value, y))
            ((fun w ↦ ((⟨y.1, w.1⟩ : p.Idx), w.2)) <$> (h y.1).run y.2.2)))
        (Sum.map (·, x) (·, x) (R.machine.head x.1)))
      (Sum.elim (fun next ↦ StatefulInvariant R stateRep init G input next ∧
          sInf {k | R.machine.ResolvesInUnder (h.answersUnder inv allows) k next.1} <
            sInf {k | R.machine.ResolvesInUnder (h.answersUnder inv allows) k x.1})
        fun _ ↦ True) := by
  obtain ⟨state, current⟩ := x
  obtain ⟨hreach, hinv, hsize⟩ := hx
  cases hview : R.machine.view state with
  | inl value =>
      rw [R.machine.head_eq_inl_of_view hview]
      trivial
  | inr query =>
      rcases query with ⟨position, next⟩
      rw [R.machine.head_eq_inr_of_view hview]
      change FreeM.LeavesSatisfyUnder allows _ (FreeM.map _ (FreeM.map _ (FreeM.map _ _)))
      rw [FreeM.leavesSatisfyUnder_map_iff, FreeM.leavesSatisfyUnder_map_iff,
        FreeM.leavesSatisfyUnder_map_iff, FreeM.leavesSatisfyUnder_iff_forall_reachable]
      rintro ⟨direction, following⟩ hresult
      obtain ⟨hinv', hle⟩ := (FreeM.leavesSatisfyUnder_iff_forall_reachable _ _ _).1
        (hgrowth position current hinv) _ hresult
      have hdirection : h.answersUnder inv allows position direction :=
        ⟨current, hinv, following, hresult⟩
      change StatefulInvariant R stateRep init G input
          (R.machine.updateFlat (state, ⟨position, direction⟩), following) ∧
        sInf {k | R.machine.ResolvesInUnder _ k
          (R.machine.updateFlat (state, ⟨position, direction⟩))} < _
      rw [R.machine.updateFlat_of_view_query hview]
      have hlt := R.sInf_resolvesInUnder_lt hinput hreach hview hdirection
      have hG' := hG input hinput state hreach position next hview
      refine ⟨⟨hreach.tail hview direction hdirection, hinv', ?_⟩, hlt⟩
      have hmul := Nat.mul_le_mul_right (G input) (Nat.succ_le_of_lt hlt)
      dsimp only at hle hsize hlt hmul ⊢
      rw [Nat.succ_mul] at hmul
      omega

variable [DecidableEq r.A] [C.IsDistributive] [C.IsPolySize] [C.HasOptionGetD]

/-- One iteration of a stateful substitution, on a state of the outer realization `R` paired with a
state of the handler. At a returned outer state it returns the value with the handler's state. At
an outer state that exposes a request it runs the stateful implementation `RH` at the request and
the handler's state, and hands back the outer state after the answer index that `RH` returns,
with the next state of the handler. Its domain holds the loop states whose request, if any, lies
with the handler's state in the domain `dom` of `RH`. -/
noncomputable def substituteStatefulBody {dom : Set (p.A × σ)} (R : Realization C bd)
    (RH : PolyRun C (bd.statefulImplementation stateRep posRep idxRep) allows dom) :
    PolyRun C ((((bd.withOut (P.prod bd.out stateRep)).withInterface posRep idxRep).withInput
      (P.prod R.state stateRep)).withOut (S.sum (P.prod R.state stateRep) (P.prod bd.out stateRep)))
      allows {x | ∀ position, R.machine.head x.1 = Sum.inr position → (position, x.2) ∈ dom} :=
  ((ofFn (bd := (((bd.withOut (P.prod bd.out stateRep)).withInterface posRep idxRep).withInput
        (P.prod bd.out (P.prod R.state stateRep))).withOut
        (S.sum (P.prod R.state stateRep) (P.prod bd.out stateRep))) (s := Set.univ)
      (substituteStatefulReturn_mem R)).branch
    (inputRep := P.prod bd.pos (P.prod R.state stateRep))
    ((RH.precomp (substituteStatefulInput_mem R)).withInput.mapResult
      (substituteStatefulNext_mem R))
    (substituteStatefulTest_mem R)).mono (by
      intro x hx
      change Sum.elim (· ∈ Set.univ)
        (· ∈ (fun y : p.A × (R.machine.State × σ) ↦ (y.1, y.2.2)) ⁻¹' dom)
        (Sum.map (·, x) (·, x) (R.machine.head x.1))
      cases hhead : R.machine.head x.1 with
      | inl value => exact Set.mem_univ _
      | inr position => exact hx position hhead)

/-- One iteration of a stateful substitution returns the value of a returned outer state with the
handler's state, and at a request runs the handler from its state and steps the outer machine with
the answer index it returns. -/
theorem implements_substituteStatefulBody {dom : Set (p.A × σ)} (R : Realization C bd)
    (RH : PolyRun C (bd.statefulImplementation stateRep posRep idxRep) allows dom)
    (hRH : RH.machine.Implements fun x ↦
      (fun y ↦ ((⟨x.1, y.1⟩ : p.Idx), y.2)) <$> (h x.1).run x.2) :
    (substituteStatefulBody R RH).machine.Implements fun x ↦
      Sum.elim (fun y ↦ FreeM.pure (Sum.inr (y.1, y.2.2)))
        (fun y ↦ FreeM.map (fun z ↦ Sum.inl (R.machine.updateFlat (z.2.2.1, z.1.1), z.1.2))
          (FreeM.map (fun value ↦ (value, y))
            ((fun w ↦ ((⟨y.1, w.1⟩ : p.Idx), w.2)) <$> (h y.1).run y.2.2)))
        (Sum.map (·, x) (·, x) (R.machine.head x.1)) :=
  implements_branch (allows := allows)
    (ofFn (bd := (((bd.withOut (P.prod bd.out stateRep)).withInterface posRep idxRep).withInput
        (P.prod bd.out (P.prod R.state stateRep))).withOut
        (S.sum (P.prod R.state stateRep) (P.prod bd.out stateRep))) (s := Set.univ)
      (substituteStatefulReturn_mem R))
    ((RH.precomp (substituteStatefulInput_mem R)).withInput.mapResult
      (substituteStatefulNext_mem R))
    (substituteStatefulTest_mem R) (implements_ofFn _)
    (implements_mapResult _ _ (implements_withInput _ (implements_precomp _ _ hRH)))

/-- The polynomial run of a program with a stateful handler substituted, on the inputs in `s`, from
the run `R` of the program over `p` and the run `RH` of the stateful implementation family over
`r`. The handler starts at `init input` and the run returns its last state with the value. The run
is `PolyRun.loop` on `substituteStatefulBody`, whose loop state is a state of `R` paired with a
state of the handler, started at the initial state of `R` and `init input`. It makes the call `tick`
after the answer to each request.

`R` covers the answers that `h` can return from the states of `inv` along the answers that `allows`
admits. Every request that `program input` makes along those answers lies in `t` (`hcalls`), and
`RH` is a run on the requests in `t` paired with the states of `inv`. The handler grows additively:
from a state of `inv`, each answer at `position` comes with a next state of `inv` at most
`growth position` larger (`hgrowth`), with `growth` polynomial in the size of the position.

Let `G input` bound `growth` at the requests that `R` exposes from `input`. The loop's invariant is
reachability in `R`, `inv` on the handler's state, and a bound on the size of that state: its size
plus `G input` per round of `R` left is at most the size of `init input` plus `G input` per round
of `R` at the start. It needs no subtraction, and it bounds the handler's state by the size of
`init input` plus `R.rounds input * G input`. Its measure is the least number of rounds within which
`R` returns from the outer state, which drops at each request. -/
noncomputable def substituteStateful
    (R : PolyRun C bd (h.answersUnder inv allows) s) (hR : R.machine.Implements program)
    (RH : PolyRun C (bd.statefulImplementation stateRep posRep idxRep) allows
      {x | x.1 ∈ t ∧ inv x.2})
    (hRH : RH.machine.Implements fun x ↦
      (fun y ↦ ((⟨x.1, y.1⟩ : p.Idx), y.2)) <$> (h x.1).run x.2)
    (hcalls : ∀ input ∈ s, ((program input).restrict (h.answersUnder inv allows)).CallsIn t)
    {init : α → σ} (hinit : C.Hom bd.input stateRep init) (hinv : ∀ input ∈ s, inv (init input))
    {growth : p.A → ℕ} (hgrowth_poly : IsPolyBounded bd.pos growth)
    (hgrowth : h.GrowsAdditively inv allows (HasSize.size stateRep) growth)
    (htick : C.Hom (P.prod R.state stateRep) posRep fun _ ↦ tick)
    (htag : (Lens.id r).IsAdmissible C
      ((bd.withOut (P.prod bd.out stateRep)).withInterface posRep idxRep) posRep idxRep) :
    PolyRun C ((bd.withOut (P.prod bd.out stateRep)).withInterface posRep idxRep) allows s :=
  have hG := exists_position_le R hgrowth_poly
  loop (implements_substituteStatefulBody R.toRealization RH hRH) htick htag
    (P.pair_mem R.init_mem hinit)
    (StatefulInvariant R stateRep init (Classical.choose hG))
    (fun input hinput ↦ ⟨.refl _, hinv input hinput, le_rfl⟩)
    (fun input hinput x hx position hhead ↦ by
      cases hview : R.machine.view x.1 with
      | inl value =>
          rw [R.machine.head_eq_inl_of_view hview] at hhead
          cases hhead
      | inr query =>
          rcases query with ⟨requested, next⟩
          rw [R.machine.head_eq_inr_of_view hview] at hhead
          cases hhead
          exact ⟨hR.mem_of_reachableUnder (hcalls input hinput) hx.1 hview, hx.2.1⟩)
    (fun x ↦ sInf {k | R.machine.ResolvesInUnder (h.answersUnder inv allows) k x.1})
    (wpFold_substituteStatefulBody R (Classical.choose_spec hG).2 hgrowth)
    (by
      obtain ⟨c, d, hpair⟩ := IsPolySize.size_prod_le R.state stateRep
      have hpoly : IsPolyBounded bd.input
          fun input ↦ R.rounds input * Classical.choose hG input :=
        ((R.rounds_poly.add (Classical.choose_spec hG).1).mul_succ_pow 1 2).mono fun input ↦ by
          rw [one_mul, sq]
          exact Nat.mul_le_mul (by omega) (by omega)
      refine ⟨fun input ↦ c * (R.space input + (HasSize.size stateRep (init input) +
          R.rounds input * Classical.choose hG input) + 1) ^ d,
        (R.space_poly.add (hinit.isPolyBounded_size.add hpoly)).mul_succ_pow c d,
        fun input hinput x hx ↦ (hpair x.1 x.2).trans ?_⟩
      dsimp only
      gcongr
      · exact R.space_le input hinput x.1 hx.1
      · exact hx.size_le hinput)
    ⟨R.rounds, R.rounds_poly, fun input hinput ↦ Nat.sInf_le (R.resolves input hinput)⟩

/-- The run of a program with a stateful handler substituted implements the program run through
the handler from `init input`, with the call `tick` after each answer. -/
theorem implements_substituteStateful
    (R : PolyRun C bd (h.answersUnder inv allows) s) (hR : R.machine.Implements program)
    (RH : PolyRun C (bd.statefulImplementation stateRep posRep idxRep) allows
      {x | x.1 ∈ t ∧ inv x.2})
    (hRH : RH.machine.Implements fun x ↦
      (fun y ↦ ((⟨x.1, y.1⟩ : p.Idx), y.2)) <$> (h x.1).run x.2)
    (hcalls : ∀ input ∈ s, ((program input).restrict (h.answersUnder inv allows)).CallsIn t)
    {init : α → σ} (hinit : C.Hom bd.input stateRep init) (hinv : ∀ input ∈ s, inv (init input))
    {growth : p.A → ℕ} (hgrowth_poly : IsPolyBounded bd.pos growth)
    (hgrowth : h.GrowsAdditively inv allows (HasSize.size stateRep) growth)
    (htick : C.Hom (P.prod R.state stateRep) posRep fun _ ↦ tick)
    (htag : (Lens.id r).IsAdmissible C
      ((bd.withOut (P.prod bd.out stateRep)).withInterface posRep idxRep) posRep idxRep) :
    (substituteStateful R hR RH hRH hcalls hinit hinv hgrowth_poly hgrowth htick
      htag).machine.Implements fun input ↦ (h.thenTick tick).run (program input) (init input) := by
  classical
  intro input
  -- A state of `R` whose behavior is a program runs as that program, through the handler.
  let finite : R.machine.State → Prop := fun state ↦
    ∃ residual, R.machine.toDynSystem.behavior state = FreeM.toResumption residual
  let substituted : R.machine.State × σ → FreeM r (β × σ) := fun x ↦
    if hx : finite x.1 then (h.thenTick tick).run (Classical.choose hx) x.2
    else (h.thenTick tick).run (program input) x.2
  have hsubstituted : ∀ state current residual,
      R.machine.toDynSystem.behavior state = FreeM.toResumption residual →
        substituted (state, current) = (h.thenTick tick).run residual current := by
    intro state current residual hres
    have hfinite : finite state := ⟨residual, hres⟩
    simp only [substituted, hfinite, ↓reduceDIte]
    rw [FreeM.toResumption_injective ((Classical.choose_spec hfinite).symm.trans hres)]
  refine (behavior_loop_init_eq_of_invariant tick
    (implements_substituteStatefulBody R.toRealization RH hRH) (fun x ↦ finite x.1) ?_
    (program := substituted) ?_ (state := (R.machine.init input, init input))
    ⟨program input, hR input⟩).trans (congrArg FreeM.toResumption
      (hsubstituted _ _ _ (hR input)))
  · rintro ⟨state, current⟩ ⟨residual, hres⟩
    cases residual with
    | pure value =>
        rw [R.machine.head_eq_inl_of_view (R.machine.view_eq_inl_of_behavior_eq_toResumption_pure
          hres)]
        trivial
    | liftBind position rest =>
        obtain ⟨successor, hview, hsuccessor⟩ :=
          R.machine.exists_view_eq_inr_of_behavior_eq_toResumption_liftBind hres
        rw [R.machine.head_eq_inr_of_view hview]
        change FreeM.LeavesSatisfyUnder _ _ (FreeM.map _ (FreeM.map _ (FreeM.map _ _)))
        rw [FreeM.leavesSatisfyUnder_map_iff, FreeM.leavesSatisfyUnder_map_iff,
          FreeM.leavesSatisfyUnder_map_iff]
        refine FreeM.wpFold_demonicUnder_of_forall _ (fun result ↦ ?_) _
        change finite (R.machine.updateFlat (state, ⟨position, result.1⟩))
        rw [R.machine.updateFlat_of_view_query hview]
        exact ⟨rest result.1, hsuccessor result.1⟩
  · rintro ⟨state, current⟩ ⟨residual, hres⟩
    rw [hsubstituted state current residual hres]
    cases residual with
    | pure value =>
        rw [R.machine.head_eq_inl_of_view (R.machine.view_eq_inl_of_behavior_eq_toResumption_pure
          hres)]
        rfl
    | liftBind position rest =>
        obtain ⟨successor, hview, hsuccessor⟩ :=
          R.machine.exists_view_eq_inr_of_behavior_eq_toResumption_liftBind hres
        rw [R.machine.head_eq_inr_of_view hview, Handler.Stateful.run_liftBind,
          Handler.Stateful.run_thenTick_apply]
        change FreeM.bind (((h position).run current).bind fun result ↦
            (FreeM.lift tick).bind fun _ ↦ FreeM.pure result)
              (fun result ↦ (h.thenTick tick).run (rest result.1) result.2) =
          (FreeM.map _ (FreeM.map _ (FreeM.map _ ((h position).run current)))).bind _
        simp only [FreeM.bind_map, FreeM.map_map, FreeM.bind_assoc, Function.comp_def]
        refine congrArg (FreeM.bind ((h position).run current)) (funext fun result ↦ ?_)
        rw [R.machine.updateFlat_of_view_query hview, Sum.elim_inl,
          hsubstituted _ _ _ (hsuccessor result.1)]
        rfl

end SubstituteStateful

end PolyRun

/-! ## The closure rule -/

variable [C.HasSize] [DecidableEq r.A] [C.IsDistributive] [C.IsPolySize] [C.HasOptionGetD]

/-- Substituting a stateful handler for the requests of a program keeps a polynomial run, with the
call `tick` after the answer to each request. The program has a polynomial run on `s` over the
answers that `h` can return from the states of `inv` along the answers that `allows` admits. The
stateful implementation family has one on the requests in `t` paired with the states of `inv`, and
`t` holds every request that the program makes along those answers (`hcalls`). The handler starts
at `init input`, a state of `inv`, and grows additively by `growth` (`hgrowth`). The constant call
`tick` is admissible from every representation paired with `stateRep` (`htick`), as the state
representation of the program's run is not known. -/
theorem IsPolyRealizableOn.substituteStateful
    (hprogram : IsPolyRealizableOn C bd (h.answersUnder inv allows) s program)
    (himpl : IsPolyRealizableOn C (bd.statefulImplementation stateRep posRep idxRep) allows
      {x | x.1 ∈ t ∧ inv x.2} fun x ↦ (fun y ↦ ((⟨x.1, y.1⟩ : p.Idx), y.2)) <$> (h x.1).run x.2)
    (hcalls : ∀ input ∈ s, ((program input).restrict (h.answersUnder inv allows)).CallsIn t)
    {init : α → σ} (hinit : C.Hom bd.input stateRep init) (hinv : ∀ input ∈ s, inv (init input))
    {growth : p.A → ℕ} (hgrowth_poly : IsPolyBounded bd.pos growth)
    (hgrowth : h.GrowsAdditively inv allows (HasSize.size stateRep) growth)
    (htick : ∀ {T : Type u} (rep : C.Str T), C.Hom (P.prod rep stateRep) posRep fun _ ↦ tick)
    (htag : (Lens.id r).IsAdmissible C
      ((bd.withOut (P.prod bd.out stateRep)).withInterface posRep idxRep) posRep idxRep) :
    IsPolyRealizableOn C ((bd.withOut (P.prod bd.out stateRep)).withInterface posRep idxRep) allows
      s fun input ↦ (h.thenTick tick).run (program input) (init input) :=
  let ⟨R, hR⟩ := hprogram
  let ⟨RH, hRH⟩ := himpl
  ⟨R.substituteStateful hR RH hRH hcalls hinit hinv hgrowth_poly hgrowth (htick R.state) htag,
    R.implements_substituteStateful hR RH hRH hcalls hinit hinv hgrowth_poly hgrowth
      (htick R.state) htag⟩

/-- Substituting a stateful handler for the requests of a program gives a polynomial run with silent
calls of the program run through the handler. The hypotheses are those of
`IsPolyRealizableOn.substituteStateful`, with the stateful implementation family over `r` at the
representations `posR` and `idxR`. The run over `r + y` substitutes `h.mapLensInl`, from the
implementation's run relabelled along `Lens.inl`, which `hlens` makes admissible, and makes the
silent call after each answer. -/
theorem IsPolyRealizableWithSilentOn.substituteStateful {posR : C.Str r.A} {idxR : C.Str r.Idx}
    {posRep : C.Str (r + y.{u, u}).A} {idxRep : C.Str (r + y.{u, u}).Idx}
    (hprogram : IsPolyRealizableOn C bd (h.answersUnder inv allows) s program)
    (himpl : IsPolyRealizableOn C (bd.statefulImplementation stateRep posR idxR) allows
      {x | x.1 ∈ t ∧ inv x.2} fun x ↦ (fun y ↦ ((⟨x.1, y.1⟩ : p.Idx), y.2)) <$> (h x.1).run x.2)
    (hcalls : ∀ input ∈ s, ((program input).restrict (h.answersUnder inv allows)).CallsIn t)
    {init : α → σ} (hinit : C.Hom bd.input stateRep init) (hinv : ∀ input ∈ s, inv (init input))
    {growth : p.A → ℕ} (hgrowth_poly : IsPolyBounded bd.pos growth)
    (hgrowth : h.GrowsAdditively inv allows (HasSize.size stateRep) growth)
    (hlens : (Lens.inl (P := r) (Q := y.{u, u})).IsAdmissible C
      (bd.statefulImplementation stateRep posR idxR) posRep idxRep)
    (htick : ∀ {T : Type u} (rep : C.Str T),
      C.Hom (P.prod rep stateRep) posRep fun _ ↦ (.inr PUnit.unit : (r + y.{u, u}).A))
    (htag : (Lens.id (r + y.{u, u})).IsAdmissible C
      ((bd.withOut (P.prod bd.out stateRep)).withInterface posRep idxRep) posRep idxRep) :
    IsPolyRealizableWithSilentOn C
      ((bd.withOut (P.prod bd.out stateRep)).withInterface posRep idxRep) allows s
      fun input ↦ h.run (program input) (init input) := by
  have himplSilent : IsPolyRealizableOn C (bd.statefulImplementation stateRep posRep idxRep)
      (allowsLeft allows) {x | x.1 ∈ t ∧ inv x.2} fun x ↦
        (fun y ↦ ((⟨x.1, y.1⟩ : p.Idx), y.2)) <$> (h.mapLensInl x.1).run x.2 :=
    (himpl.wrap (allowsQ := allowsLeft allows) hlens fun _ _ hdirection ↦ hdirection).congr
      fun x ↦ FreeM.mapLens_map _ _ _
  rw [← Handler.Stateful.answersUnder_mapLensInl h inv allows] at hprogram hcalls
  exact ⟨_, hprogram.substituteStateful himplSilent hcalls hinit hinv hgrowth_poly
    ((Handler.Stateful.growsAdditively_mapLensInl_iff _ _ _ _ _).2 hgrowth) htick htag,
    fun input ↦ Handler.Stateful.liftM_eraseSilent_run_thenTick h (program input) (init input)⟩

end DynSystem.DynComputation

end PFunctor
