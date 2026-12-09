/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Cost.Support
public import PolyFun.PFunctor.Handler.Kleisli
public import PolyFun.Realizability.Silent

/-!
# Substituting programs for requests

A free handler `impl : Handler (FreeM r) p` answers each request of `p` with a program over `r`.
Substituting it into a program over `p` gives `(program input).liftM impl`, a program over `r`.
This file composes polynomial runs along that substitution: a polynomial run of `program` over `p`
and a polynomial run of the implementation family over `r` give a polynomial run of the substituted
program.

The implementation family is `fun position => (⟨position, ·⟩) <$> impl position`. It reads a
position of `p` and returns the answer index of `p` at it. Its run has the boundary
`bd.implementation posRep idxRep`, whose input and result are the positions and answer indices of
`bd`, with `posRep` and `idxRep` for the interface `r`.

The composite runs the outer machine as a loop (`PolyRun.loop`). Its loop state is a state of the
outer machine. One iteration, `PolyRun.substituteBody`, returns the value at a state that has
returned. At a state that exposes a request, it runs the implementation at the request and steps
the outer machine with the answer index the implementation returns. The loop makes the call
`tick` between iterations, so the composite implements the substituted program with `tick` after
the answer to each request (`Handler.thenTick`, through `behavior_loop_init_eq_of_invariant`).
Over `q + y` with the silent call as `tick`, the calls erase to the substituted program
(`IsPolyRealizableWithSilentOn.substitute`).

The answers the outer run must cover are those that the implementation can return along the
allowed answers of `r`, `impl.answersUnder allows`. The implementation's run is needed only at the
requests that the outer program makes along those answers. The hypothesis `hcalls` states this on
the program, through `FreeM.restrict` and `FreeM.CallsIn`, and
`DynComputation.Implements.mem_of_reachableUnder` carries it to the states the outer machine
reaches. As for every `PolyRun.loop`, the composite returns within `(k + 1) * (m + 1)` rounds. Here
`k` is the least number of rounds within which the outer run returns from the start, at most the
outer run's rounds. `m` is the largest number of rounds of the implementation's run at a request
that the outer machine exposes at a state it reaches. The space is the largest size of a state that
the composite reaches, polynomial by the space bounds of both runs.

Stepping the outer machine with a computed answer index is a total transition of the outer
machine, `DynComputation.updateFlat`. A step class admits the partial transition `update?`; the
total one reads it with the state as the fallback, which `StepClass.HasOptionGetD` makes
admissible. The constant call `tick` must be admissible from the outer run's state representation
(`htick`), and the tag test of `r` is that of `Realization.loop` (`htag`).

`IsPolyRealizableOn.substitute` and `IsPolyRealizableWithSilentOn.substitute` take a derivation of
the outer program over `p`, without silent calls.
`IsPolyRealizableWithSilentOn.substitute_silent` takes one with silent calls, such as one of the
loops of `PolyFun/Realizability/Silent.lean` or the conclusion of an earlier substitution, so
substitutions chain. It substitutes the handler extended to the silent summand of `p + y`, which
answers a silent call with the unit (`Handler.answersUnder_sum_silent`), and erases the composite
to the substituted program (`Handler.eraseSilent_comp_sum_silent_thenTick`). The implementation
family of the extended handler branches on the positions of `p + y` (`IsPolyRealizableOn.branch`).
The rule therefore asks that the split of their representation into those of `p` and of the silent
position be admissible.

`Handler.substFunctor impl`, the substitution as a functor of Kleisli categories, sends `program`
to `fun input => (program input).liftM impl`. Through it the rule reads: when `impl` has a
polynomial run, the functor sends a program with a polynomial run after erasing silent calls to
another such program. The contract moves from `impl.answersUnder allows` to `allows`
(`IsPolyRealizableWithSilentOn.substFunctor_map`).

## Main definitions

* `PFunctor.Handler.answersUnder`: the answers a free handler can return along allowed answers.
* `PFunctor.DynSystem.DynComputation.Boundary.implementation`: the boundary of a family that
  answers the requests of a boundary over another interface.
* `PFunctor.DynSystem.DynComputation.PolyRun.substituteBody`: one iteration of the outer machine,
  answering a request by the implementation.
* `PFunctor.DynSystem.DynComputation.PolyRun.substitute`: the polynomial run of a substituted
  program.

## Main statements

* `PFunctor.Handler.answersUnder_sum_silent`: the answers of a free handler extended to the silent
  summand.
* `PFunctor.DynSystem.DynComputation.PolyRun.implements_substitute`: the composite implements the
  substituted program with the call `tick` after each answer.
* `PFunctor.DynSystem.DynComputation.IsPolyRealizableOn.substitute`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilentOn.substitute`,
  `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilentOn.substitute_silent`: the closure
  rules of substitution.
* `PFunctor.DynSystem.DynComputation.IsPolyRealizableWithSilentOn.substFunctor_map`:
  `IsPolyRealizableWithSilentOn.substitute_silent` through `Handler.substFunctor`.
-/

public section

universe u v uA uB uA' uB'

namespace PFunctor

/-! ## Answers of free handlers -/

namespace Handler

/-- The answers at a request that the program of `impl` can return along the answers that `allows`
admits. -/
def answersUnder {p : PFunctor.{uA, uB}} {r : PFunctor.{uA', uB'}}
    (impl : Handler (FreeM r) p) (allows : ∀ position, r.B position → Prop) :
    ∀ position, p.B position → Prop :=
  fun position direction => direction ∈ (impl position).reachableUnder allows

@[simp] theorem answersUnder_iff {p : PFunctor.{uA, uB}} {r : PFunctor.{uA', uB'}}
    (impl : Handler (FreeM r) p) (allows : ∀ position, r.B position → Prop) (position : p.A)
    (direction : p.B position) :
    impl.answersUnder allows position direction ↔
      direction ∈ (impl position).reachableUnder allows := Iff.rfl

/-- The answers that a free handler relabelled into `r + y` can return along the allowed answers
of `r` and every silent answer are those of the handler. -/
theorem answersUnder_mapTarget_mapLens_inl {p : PFunctor.{uA, u}} {r : PFunctor.{u, u}}
    (impl : Handler (FreeM r) p) (allows : ∀ position, r.B position → Prop) :
    (impl.mapTarget fun x => x.mapLens (Lens.inl (Q := y.{u, u}))).answersUnder
      (allowsLeft allows) = impl.answersUnder allows := by
  funext position direction
  rw [answersUnder, answersUnder, mapTarget_apply,
    FreeM.reachableUnder_allowsLeft_eraseSilent, liftM_mapLens_inl_eraseSilent]

/-- Relabel a free handler into `r + y` and put `Handler.silent` beside it on the silent summand of
`p + y`. Along the allowed answers of `r` and every silent answer, the result can return the
answers of the handler at a call to `p`, and every answer at a silent call. -/
theorem answersUnder_sum_silent {p : PFunctor.{u, u}} {r : PFunctor.{u, u}}
    (impl : Handler (FreeM r) p) (allows : ∀ position, r.B position → Prop) :
    ((impl.mapTarget fun x => x.mapLens (Lens.inl (Q := y.{u, u}))).sum
      (silent : Handler (FreeM (r + y.{u, u})) y.{u, u})).answersUnder (allowsLeft allows) =
      allowsLeft (impl.answersUnder allows) := by
  funext position direction
  cases position with
  | inl position =>
      exact congrFun (congrFun (answersUnder_mapTarget_mapLens_inl impl allows) position) direction
  | inr position =>
      refine propext (iff_of_true ?_ trivial)
      rw [answersUnder_iff, sum_inr, silent_apply, FreeM.reachableUnder_pure]
      rfl

end Handler

namespace FreeM

/-- Along the answers of `allowsLeft allows`, a program over `p + y` calls `p` only in `t` when its
erasure calls only in `t` along the answers of `allows`. -/
private theorem callsIn_restrict_allowsLeft {p : PFunctor.{u, u}} {γ : Type u}
    (allows : ∀ position, p.B position → Prop) {t : Set p.A} (x : FreeM (p + y.{u, u}) γ)
    (hx : ((x.liftM (Handler.eraseSilent p)).restrict allows).CallsIn t) :
    (x.restrict (allowsLeft allows)).CallsIn
      {position | Sum.elim (· ∈ t) (· ∈ Set.univ) position} := by
  induction x using FreeM.rec with
  | pure value => exact callsIn_pure value
  | liftBind position next ih =>
      cases position with
      | inl position => exact ⟨hx.1, fun direction ↦ ih direction.1 (hx.2 direction)⟩
      | inr position => exact ⟨trivial, fun direction ↦ ih direction.1 hx⟩

end FreeM

namespace DynSystem.DynComputation

open StepClass

variable {p : PFunctor.{u, u}} {α β : Type u}

/-! ## The boundary of an implementation -/

namespace Boundary

variable {C : StepClass.{u, v}} {r : PFunctor.{u, u}}

/-- The boundary of a family that answers the requests of `bd` over the interface `r`: the
positions of `bd` as input, the answer indices of `bd` as result, and `posRep` and `idxRep` for the
positions and answer indices of `r`. -/
@[expose, implicit_reducible]
def implementation (bd : Boundary C p α β) (posRep : C.Str r.A) (idxRep : C.Str r.Idx) :
    Boundary C r p.A p.Idx :=
  ⟨bd.pos, bd.idx, posRep, idxRep⟩

@[simp] theorem implementation_input (bd : Boundary C p α β) (posRep : C.Str r.A)
    (idxRep : C.Str r.Idx) : (bd.implementation posRep idxRep).input = bd.pos := rfl

@[simp] theorem implementation_out (bd : Boundary C p α β) (posRep : C.Str r.A)
    (idxRep : C.Str r.Idx) : (bd.implementation posRep idxRep).out = bd.idx := rfl

@[simp] theorem implementation_pos (bd : Boundary C p α β) (posRep : C.Str r.A)
    (idxRep : C.Str r.Idx) : (bd.implementation posRep idxRep).pos = posRep := rfl

@[simp] theorem implementation_idx (bd : Boundary C p α β) (posRep : C.Str r.A)
    (idxRep : C.Str r.Idx) : (bd.implementation posRep idxRep).idx = idxRep := rfl

end Boundary

/-! ## The polynomial run of a substitution -/

variable {r : PFunctor.{u, u}} [DecidableEq p.A]
  {C : StepClass.{u, v}} [P : C.HasProd] [S : C.HasSum] [O : C.HasOption]
  {bd : Boundary C p α β} {allows : ∀ position, r.B position → Prop} {s : Set α} {t : Set p.A}
  {posRep : C.Str r.A} {idxRep : C.Str r.Idx} {tick : r.A} {impl : Handler (FreeM r) p}
  {program : α → FreeM p β}

namespace PolyRun

section Substitute

/-- The total transition of a realization is admissible when reading an optional value with a
retained fallback is. -/
private theorem updateFlat_mem [C.HasOptionGetD] (R : Realization C bd) :
    C.Hom (P.prod R.state bd.idx) R.state R.machine.updateFlat :=
  (C.comp_mem (P.pair_mem R.update_mem (P.fst_mem R.state bd.idx))
    (HasOptionGetD.getD_mem R.state)).congr fun _ ↦ rfl

/-- The step of the outer machine with the answer index the implementation returns. -/
private theorem substituteNext_mem [C.HasOptionGetD] (R : Realization C bd) :
    C.Hom (P.prod bd.idx (P.prod bd.pos R.state)) (S.sum R.state bd.out)
      fun x ↦ Sum.inl (R.machine.updateFlat (x.2.2, x.1)) :=
  C.comp_mem
    (C.comp_mem (P.pair_mem (C.comp_mem (P.snd_mem _ _) (P.snd_mem _ _)) (P.fst_mem _ _))
      (updateFlat_mem R))
    (S.inl_mem R.state bd.out)

/-- The case analysis of a substitution's loop state: the value of a returned state, or the request
of a state that exposes one, each paired with the state. -/
private theorem substituteTest_mem [C.IsDistributive] (R : Realization C bd) :
    C.Hom R.state (S.sum (P.prod bd.out R.state) (P.prod bd.pos R.state))
      fun state ↦ Sum.map (·, state) (·, state) (R.machine.head state) :=
  IsDistributive.withInput_mem (a := bd.out) (b := bd.pos) R.head_mem

variable [C.HasSize]

/-- The loop states of a substitution that the outer machine reaches expose only requests in the
domain of the implementation's run. -/
private theorem substitute_state_mem {R : PolyRun C bd (impl.answersUnder allows) s}
    (hR : R.machine.Implements program)
    (hcalls : ∀ input ∈ s, ((program input).restrict (impl.answersUnder allows)).CallsIn t)
    (input : α) (hinput : input ∈ s) (state : R.machine.State)
    (hstate : R.machine.ReachableUnder (impl.answersUnder allows) (R.machine.init input) state) :
    state ∈ {state | ∀ position, R.machine.head state = Sum.inr position → position ∈ t} := by
  intro position hhead
  cases hview : R.machine.view state with
  | inl value =>
      rw [R.machine.head_eq_inl_of_view hview] at hhead
      cases hhead
  | inr query =>
      rcases query with ⟨requested, next⟩
      rw [R.machine.head_eq_inr_of_view hview] at hhead
      cases hhead
      exact hR.mem_of_reachableUnder (hcalls input hinput) hstate hview

/-- Each iteration of a substitution from a reachable outer state hands back, along allowed
answers, a reachable outer state with fewer rounds left. -/
private theorem wpFold_substituteBody (R : PolyRun C bd (impl.answersUnder allows) s)
    (input : α) (hinput : input ∈ s) (state : R.machine.State)
    (hstate : R.machine.ReachableUnder (impl.answersUnder allows) (R.machine.init input) state) :
    FreeM.wpFold (OpSpec.demonicUnder allows)
      (Sum.elim (fun x ↦ FreeM.pure (Sum.inr x.1))
        (fun x ↦ FreeM.map (fun y ↦ Sum.inl (R.machine.updateFlat (y.2.2, y.1)))
          (FreeM.map (fun value ↦ (value, x))
            ((fun direction ↦ (⟨x.1, direction⟩ : p.Idx)) <$> impl x.1)))
        (Sum.map (·, state) (·, state) (R.machine.head state)))
      (Sum.elim (fun next ↦
        R.machine.ReachableUnder (impl.answersUnder allows) (R.machine.init input) next ∧
          sInf {k | R.machine.ResolvesInUnder (impl.answersUnder allows) k next} <
            sInf {k | R.machine.ResolvesInUnder (impl.answersUnder allows) k state})
        fun _ ↦ True) := by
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
      intro direction hdirection
      change R.machine.ReachableUnder _ _ (R.machine.updateFlat (state, ⟨position, direction⟩)) ∧
        sInf {k | R.machine.ResolvesInUnder _ k
          (R.machine.updateFlat (state, ⟨position, direction⟩))} < _
      rw [R.machine.updateFlat_of_view_query hview]
      refine ⟨hstate.tail hview direction hdirection, ?_⟩
      have hmem : sInf {k | R.machine.ResolvesInUnder (impl.answersUnder allows) k state} ∈
          {k | R.machine.ResolvesInUnder (impl.answersUnder allows) k state} :=
        Nat.sInf_mem ⟨_, (R.resolves input hinput).of_reachableUnder hstate⟩
      generalize sInf {k | R.machine.ResolvesInUnder (impl.answersUnder allows) k state} = k at hmem
      cases k with
      | zero =>
          exact absurd hmem
            (R.machine.not_resolvesInUnder_query_zero (impl.answersUnder allows) _ _ _ hview)
      | succ k =>
          exact Nat.lt_succ_of_le (Nat.sInf_le
            ((R.machine.resolvesInUnder_query_succ_iff (impl.answersUnder allows) k _ _ _
              hview).mp hmem direction hdirection))

variable [DecidableEq r.A] [C.IsDistributive] [C.IsPolySize] [C.HasOptionGetD]

/-- One iteration of a substitution, on a state of the outer realization `R`. At a state that has
returned it returns the value. At a state that exposes a request it runs the implementation `RN` at
the request and hands back the outer state after the answer index that `RN` returns. Its domain
holds the states whose request, if any, lies in the domain `t` of `RN`. -/
noncomputable def substituteBody
    (R : Realization C bd) (RN : PolyRun C (bd.implementation posRep idxRep) allows t) :
    PolyRun C (((bd.withInterface posRep idxRep).withInput R.state).withOut
      (S.sum R.state bd.out)) allows
      {state | ∀ position, R.machine.head state = Sum.inr position → position ∈ t} :=
  ((ofFn (bd := ((bd.withInterface posRep idxRep).withInput (P.prod bd.out R.state)).withOut
      (S.sum R.state bd.out)) (s := Set.univ)
    (C.comp_mem (P.fst_mem bd.out R.state) (S.inr_mem R.state bd.out))).branch
    (inputRep := P.prod bd.pos R.state)
    ((RN.precomp (P.fst_mem bd.pos R.state)).withInput.mapResult (substituteNext_mem R))
    (substituteTest_mem R)).mono (by
      intro state hstate
      change Sum.elim (· ∈ Set.univ) (· ∈ Prod.fst ⁻¹' t)
        (Sum.map (·, state) (·, state) (R.machine.head state))
      cases hhead : R.machine.head state with
      | inl value => exact Set.mem_univ _
      | inr position => exact hstate position hhead)

/-- One iteration of a substitution returns the value of a returned state, and at a request runs
the implementation and steps the outer machine with the answer index it returns. -/
theorem implements_substituteBody
    (R : Realization C bd) (RN : PolyRun C (bd.implementation posRep idxRep) allows t)
    (hRN : RN.machine.Implements fun position ↦
      (fun direction ↦ (⟨position, direction⟩ : p.Idx)) <$> impl position) :
    (substituteBody R RN).machine.Implements fun state ↦
      Sum.elim (fun x ↦ FreeM.pure (Sum.inr x.1))
        (fun x ↦ FreeM.map (fun y ↦ Sum.inl (R.machine.updateFlat (y.2.2, y.1)))
          (FreeM.map (fun value ↦ (value, x))
            ((fun direction ↦ (⟨x.1, direction⟩ : p.Idx)) <$> impl x.1)))
        (Sum.map (·, state) (·, state) (R.machine.head state)) :=
  implements_branch (allows := allows)
    (ofFn (bd := ((bd.withInterface posRep idxRep).withInput (P.prod bd.out R.state)).withOut
        (S.sum R.state bd.out)) (s := Set.univ)
      (C.comp_mem (P.fst_mem bd.out R.state) (S.inr_mem R.state bd.out)))
    ((RN.precomp (P.fst_mem bd.pos R.state)).withInput.mapResult (substituteNext_mem R))
    (substituteTest_mem R) (implements_ofFn _)
    (implements_mapResult _ _ (implements_withInput _ (implements_precomp _ _ hRN)))

/-- The polynomial run of a substituted program on the inputs in `s`, from the run `R` of the
program over `p` and the run `RN` of the implementation over `r`. The run is `PolyRun.loop` on
`substituteBody`, whose loop state is a state of `R`, started at the initial state of `R`. It makes
the call `tick` after the answer to each request.

`R` covers the answers that `impl` can return along the answers that `allows` admits. Every request
that `program input` makes along those answers lies in the domain `t` of `RN` (`hcalls`). The
loop's invariant is reachability in `R`. Its measure is the least number of rounds within which
`R` returns from a state, at most `R.rounds input` from the start, and it drops at each request. -/
noncomputable def substitute
    (R : PolyRun C bd (impl.answersUnder allows) s) (hR : R.machine.Implements program)
    (RN : PolyRun C (bd.implementation posRep idxRep) allows t)
    (hRN : RN.machine.Implements fun position ↦
      (fun direction ↦ (⟨position, direction⟩ : p.Idx)) <$> impl position)
    (hcalls : ∀ input ∈ s, ((program input).restrict (impl.answersUnder allows)).CallsIn t)
    (htick : C.Hom R.state posRep fun _ ↦ tick)
    (htag : (Lens.id r).IsAdmissible C (bd.withInterface posRep idxRep) posRep idxRep) :
    PolyRun C (bd.withInterface posRep idxRep) allows s :=
  loop (implements_substituteBody R.toRealization RN hRN) htick htag R.init_mem
    (fun input state ↦
      R.machine.ReachableUnder (impl.answersUnder allows) (R.machine.init input) state)
    (fun _ _ ↦ .refl _) (substitute_state_mem hR hcalls)
    (fun state ↦ sInf {k | R.machine.ResolvesInUnder (impl.answersUnder allows) k state})
    (wpFold_substituteBody R)
    ⟨R.space, R.space_poly, fun input hinput state hstate ↦ R.space_le input hinput state hstate⟩
    ⟨R.rounds, R.rounds_poly, fun input hinput ↦ Nat.sInf_le (R.resolves input hinput)⟩

/-- The run of a substituted program implements the program with `impl` substituted for each
request and the call `tick` after each answer. -/
theorem implements_substitute
    (R : PolyRun C bd (impl.answersUnder allows) s) (hR : R.machine.Implements program)
    (RN : PolyRun C (bd.implementation posRep idxRep) allows t)
    (hRN : RN.machine.Implements fun position ↦
      (fun direction ↦ (⟨position, direction⟩ : p.Idx)) <$> impl position)
    (hcalls : ∀ input ∈ s, ((program input).restrict (impl.answersUnder allows)).CallsIn t)
    (htick : C.Hom R.state posRep fun _ ↦ tick)
    (htag : (Lens.id r).IsAdmissible C (bd.withInterface posRep idxRep) posRep idxRep) :
    (substitute R hR RN hRN hcalls htick htag).machine.Implements fun input ↦
      (program input).liftM (impl.thenTick tick) := by
  classical
  intro input
  -- A state of `R` whose behavior is a program runs as that program, substituted.
  let finite : R.machine.State → Prop := fun state ↦
    ∃ residual, R.machine.toDynSystem.behavior state = FreeM.toResumption residual
  let substituted : R.machine.State → FreeM r β := fun state ↦
    if h : finite state then (Classical.choose h).liftM (impl.thenTick tick)
    else (program input).liftM (impl.thenTick tick)
  have hsubstituted : ∀ state residual,
      R.machine.toDynSystem.behavior state = FreeM.toResumption residual →
        substituted state = residual.liftM (impl.thenTick tick) := by
    intro state residual hres
    have hfinite : finite state := ⟨residual, hres⟩
    simp only [substituted, hfinite, ↓reduceDIte]
    rw [FreeM.toResumption_injective ((Classical.choose_spec hfinite).symm.trans hres)]
  refine (behavior_loop_init_eq_of_invariant tick
    (implements_substituteBody R.toRealization RN hRN) finite ?_ (program := substituted) ?_
    ⟨program input, hR input⟩).trans (congrArg FreeM.toResumption
      (hsubstituted _ _ (hR input)))
  · rintro state ⟨residual, hres⟩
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
        refine FreeM.wpFold_demonicUnder_of_forall _ (fun direction ↦ ?_) _
        change finite (R.machine.updateFlat (state, ⟨position, direction⟩))
        rw [R.machine.updateFlat_of_view_query hview]
        exact ⟨rest direction, hsuccessor direction⟩
  · rintro state ⟨residual, hres⟩
    rw [hsubstituted state residual hres]
    cases residual with
    | pure value =>
        rw [R.machine.head_eq_inl_of_view (R.machine.view_eq_inl_of_behavior_eq_toResumption_pure
          hres)]
        rfl
    | liftBind position rest =>
        obtain ⟨successor, hview, hsuccessor⟩ :=
          R.machine.exists_view_eq_inr_of_behavior_eq_toResumption_liftBind hres
        rw [R.machine.head_eq_inr_of_view hview]
        change ((impl position).bind fun direction ↦ (FreeM.lift tick).bind fun _ ↦
            FreeM.pure direction).bind
              (fun direction ↦ (rest direction).liftM (impl.thenTick tick)) =
          (FreeM.map _ (FreeM.map _ (FreeM.map _ (impl position)))).bind _
        simp only [FreeM.bind_map, FreeM.map_map, FreeM.bind_assoc, Function.comp_def]
        refine congrArg (FreeM.bind (impl position)) (funext fun direction ↦ ?_)
        rw [R.machine.updateFlat_of_view_query hview, Sum.elim_inl,
          hsubstituted _ _ (hsuccessor direction)]
        rfl

end Substitute

end PolyRun

/-! ## Closure rules -/

section Rules

variable [DecidableEq r.A] [C.HasSize] [C.IsDistributive] [C.IsPolySize] [C.HasOptionGetD]

/-- Substituting a free handler for the requests of a program keeps a polynomial run, with the call
`tick` after the answer to each request. The program has a polynomial run on `s` over the answers
that `impl` can return along the answers that `allows` admits. The implementation family has one on
a domain `t` that holds every request that the program makes along those answers (`hcalls`). The
constant call `tick` is admissible from every representation (`htick`), as the state
representation of the program's run is not known, and the step class reads an optional value with
a retained fallback (`StepClass.HasOptionGetD`). -/
theorem IsPolyRealizableOn.substitute
    (h : IsPolyRealizableOn C bd (impl.answersUnder allows) s program)
    (himpl : IsPolyRealizableOn C (bd.implementation posRep idxRep) allows t fun position ↦
      (fun direction ↦ (⟨position, direction⟩ : p.Idx)) <$> impl position)
    (hcalls : ∀ input ∈ s, ((program input).restrict (impl.answersUnder allows)).CallsIn t)
    (htick : ∀ {T : Type u} (stateRep : C.Str T), C.Hom stateRep posRep fun _ ↦ tick)
    (htag : (Lens.id r).IsAdmissible C (bd.withInterface posRep idxRep) posRep idxRep) :
    IsPolyRealizableOn C (bd.withInterface posRep idxRep) allows s fun input ↦
      (program input).liftM (impl.thenTick tick) :=
  let ⟨R, hR⟩ := h
  let ⟨RN, hRN⟩ := himpl
  ⟨R.substitute hR RN hRN hcalls (htick R.state) htag,
    R.implements_substitute hR RN hRN hcalls (htick R.state) htag⟩

/-- Substituting a free handler over `q` for the requests of a program over `p` gives a polynomial
run with silent calls of the substituted program. The program has a polynomial run on `s` over the
answers that `impl` can return along the answers that `allows` admits, and the implementation
family a polynomial run over `q` on a domain `t` that holds every request the program makes along
those answers (`hcalls`). The composite makes the silent call after each answer.
`IsPolyRealizableOn.substitute` gives the run over `q + y`, from the implementation's run relabelled
along `Lens.inl`, which `hlens` makes admissible. -/
theorem IsPolyRealizableWithSilentOn.substitute {q : PFunctor.{u, u}} [DecidableEq q.A]
    {posQ : C.Str q.A} {idxQ : C.Str q.Idx} {posRep : C.Str (q + y.{u, u}).A}
    {idxRep : C.Str (q + y.{u, u}).Idx} {allows : ∀ position, q.B position → Prop}
    {impl : Handler (FreeM q) p}
    (h : IsPolyRealizableOn C bd (impl.answersUnder allows) s program)
    (himpl : IsPolyRealizableOn C (bd.implementation posQ idxQ) allows t fun position ↦
      (fun direction ↦ (⟨position, direction⟩ : p.Idx)) <$> impl position)
    (hcalls : ∀ input ∈ s, ((program input).restrict (impl.answersUnder allows)).CallsIn t)
    (hlens : (Lens.inl (P := q) (Q := y.{u, u})).IsAdmissible C (bd.implementation posQ idxQ)
      posRep idxRep)
    (htick : ∀ {T : Type u} (stateRep : C.Str T),
      C.Hom stateRep posRep fun _ ↦ (.inr PUnit.unit : (q + y.{u, u}).A))
    (htag : (Lens.id (q + y.{u, u})).IsAdmissible C (bd.withInterface posRep idxRep) posRep
      idxRep) :
    IsPolyRealizableWithSilentOn C (bd.withInterface posRep idxRep) allows s fun input ↦
      (program input).liftM impl := by
  have himplSilent : IsPolyRealizableOn C (bd.implementation posRep idxRep)
      (allowsLeft allows) t fun position ↦
        (fun direction ↦ (⟨position, direction⟩ : p.Idx)) <$>
          (impl.mapTarget fun x ↦ x.mapLens (Lens.inl (Q := y.{u, u}))) position :=
    (himpl.wrap (allowsQ := allowsLeft allows) hlens fun _ _ hdirection ↦ hdirection).congr
      fun position ↦ FreeM.mapLens_map _ _ _
  rw [← Handler.answersUnder_mapTarget_mapLens_inl impl allows] at h hcalls
  exact ⟨_, h.substitute himplSilent hcalls htick htag, fun input ↦ by
    rw [← Handler.liftM_comp, Handler.eraseSilent_comp_thenTick]⟩

/-- Substituting a free handler over `q` into a program with a polynomial run with silent calls
gives a polynomial run with silent calls of the substituted program. Unlike
`IsPolyRealizableWithSilentOn.substitute`, the program's own run may make silent calls, so the
conclusion is again a hypothesis of this rule, and substitutions chain.

The program has a polynomial run with silent calls on `s`, at the representations `posP` and `idxP`
of the positions and answer indices of `p + y`. Its contract is the answers that `impl` can return
along the answers that `allows` admits. The implementation family has a polynomial run over `q`
on a domain `t` that holds every request the program makes along those answers (`hcalls`). The run
of the composite answers a call to `p` by the implementation and a silent call by the unit, and
makes the silent call of `q + y` after each answer. Choosing between the two needs a case split on
the positions of `p + y`, from `posP` to the sum of `bd.pos` and a representation `silentRep` of
the silent position (`hpos`). The answer indices of `p` and the silent answer index must be
admissible into `idxP` (`hidx`, `hsilent`). `hlens`, `htick` and `htag` are the hypotheses of
`IsPolyRealizableWithSilentOn.substitute`.

`Handler.substFunctor impl` sends `program` to `fun input ↦ (program input).liftM impl`
(`IsPolyRealizableWithSilentOn.substFunctor_map`). Through it the rule reads: if `impl` has a
polynomial run, then the functor sends a program with a polynomial run after erasing silent calls
to another one. The contract changes along the way, from the answers that `impl` can return to the
answers that `allows` admits. -/
theorem IsPolyRealizableWithSilentOn.substitute_silent {q : PFunctor.{u, u}} [DecidableEq q.A]
    {posQ : C.Str q.A} {idxQ : C.Str q.Idx} {posP : C.Str (p + y.{u, u}).A}
    {idxP : C.Str (p + y.{u, u}).Idx} {silentRep : C.Str y.{u, u}.A}
    {posRep : C.Str (q + y.{u, u}).A} {idxRep : C.Str (q + y.{u, u}).Idx}
    {allows : ∀ position, q.B position → Prop} {impl : Handler (FreeM q) p}
    (h : IsPolyRealizableWithSilentOn C (bd.withInterface posP idxP) (impl.answersUnder allows) s
      program)
    (himpl : IsPolyRealizableOn C (bd.implementation posQ idxQ) allows t fun position ↦
      (fun direction ↦ (⟨position, direction⟩ : p.Idx)) <$> impl position)
    (hcalls : ∀ input ∈ s, ((program input).restrict (impl.answersUnder allows)).CallsIn t)
    (hpos : C.Hom posP (S.sum bd.pos silentRep) fun position ↦ position)
    (hidx : C.Hom bd.idx idxP fun index ↦ (⟨.inl index.1, index.2⟩ : (p + y.{u, u}).Idx))
    (hsilent : C.Hom silentRep idxP
      fun position ↦ (⟨.inr position, PUnit.unit⟩ : (p + y.{u, u}).Idx))
    (hlens : (Lens.inl (P := q) (Q := y.{u, u})).IsAdmissible C (bd.implementation posQ idxQ)
      posRep idxRep)
    (htick : ∀ {T : Type u} (stateRep : C.Str T),
      C.Hom stateRep posRep fun _ ↦ (.inr PUnit.unit : (q + y.{u, u}).A))
    (htag : (Lens.id (q + y.{u, u})).IsAdmissible C (bd.withInterface posRep idxRep) posRep
      idxRep) :
    IsPolyRealizableWithSilentOn C (bd.withInterface posRep idxRep) allows s fun input ↦
      (program input).liftM impl := by
  obtain ⟨ticked, hticked, herase⟩ := h
  -- The implementation family of the handler extended to the silent summand, by cases on the
  -- position: the relabelled implementation at a call to `p`, the unit at a silent call.
  have himplSilent : IsPolyRealizableOn C
      ((bd.withInterface posP idxP).implementation posRep idxRep) (allowsLeft allows)
      {position | Sum.elim (· ∈ t) (· ∈ Set.univ) position} fun position ↦
        (fun direction ↦ (⟨position, direction⟩ : (p + y.{u, u}).Idx)) <$>
          ((impl.mapTarget fun x ↦ x.mapLens (Lens.inl (Q := y.{u, u}))).sum
            (Handler.silent : Handler (FreeM (q + y.{u, u})) y.{u, u})) position :=
    (((himpl.wrap (allowsQ := allowsLeft allows) hlens fun _ _ hdirection ↦ hdirection).mapResult
      hidx).branch (isPolyRealizableOn_ofFn (s := Set.univ) hsilent) hpos).congr fun position ↦ by
        cases position with
        | inl position =>
            exact (congrArg (FreeM.map _) (FreeM.mapLens_map _ _ _)).trans (FreeM.map_map _ _ _)
        | inr position => rfl
  have hcallsSilent : ∀ input ∈ s, ((ticked input).restrict
      (((impl.mapTarget fun x ↦ x.mapLens (Lens.inl (Q := y.{u, u}))).sum
        (Handler.silent : Handler (FreeM (q + y.{u, u})) y.{u, u})).answersUnder
          (allowsLeft allows))).CallsIn {position | Sum.elim (· ∈ t) (· ∈ Set.univ) position} := by
    intro input hinput
    rw [Handler.answersUnder_sum_silent]
    exact FreeM.callsIn_restrict_allowsLeft _ _ ((herase input).symm ▸ hcalls input hinput)
  rw [← Handler.answersUnder_sum_silent] at hticked
  exact ⟨_, hticked.substitute himplSilent hcallsSilent htick htag, fun input ↦ by
    rw [← Handler.liftM_comp, Handler.eraseSilent_comp_sum_silent_thenTick, Handler.liftM_comp,
      herase]⟩

/-- `IsPolyRealizableWithSilentOn.substitute_silent` through `Handler.substFunctor impl`: the
functor sends `program`, an arrow from `α` to `β` of the Kleisli category of `FreeM p`, to an arrow
with a polynomial run with silent calls over `q + y`, under the answers that `allows` admits. -/
theorem IsPolyRealizableWithSilentOn.substFunctor_map {q : PFunctor.{u, u}} [DecidableEq q.A]
    {posQ : C.Str q.A} {idxQ : C.Str q.Idx} {posP : C.Str (p + y.{u, u}).A}
    {idxP : C.Str (p + y.{u, u}).Idx} {silentRep : C.Str y.{u, u}.A}
    {posRep : C.Str (q + y.{u, u}).A} {idxRep : C.Str (q + y.{u, u}).Idx}
    {allows : ∀ position, q.B position → Prop} {impl : Handler (FreeM q) p}
    (h : IsPolyRealizableWithSilentOn C (bd.withInterface posP idxP) (impl.answersUnder allows) s
      program)
    (himpl : IsPolyRealizableOn C (bd.implementation posQ idxQ) allows t fun position ↦
      (fun direction ↦ (⟨position, direction⟩ : p.Idx)) <$> impl position)
    (hcalls : ∀ input ∈ s, ((program input).restrict (impl.answersUnder allows)).CallsIn t)
    (hpos : C.Hom posP (S.sum bd.pos silentRep) fun position ↦ position)
    (hidx : C.Hom bd.idx idxP fun index ↦ (⟨.inl index.1, index.2⟩ : (p + y.{u, u}).Idx))
    (hsilent : C.Hom silentRep idxP
      fun position ↦ (⟨.inr position, PUnit.unit⟩ : (p + y.{u, u}).Idx))
    (hlens : (Lens.inl (P := q) (Q := y.{u, u})).IsAdmissible C (bd.implementation posQ idxQ)
      posRep idxRep)
    (htick : ∀ {T : Type u} (stateRep : C.Str T),
      C.Hom stateRep posRep fun _ ↦ (.inr PUnit.unit : (q + y.{u, u}).A))
    (htag : (Lens.id (q + y.{u, u})).IsAdmissible C (bd.withInterface posRep idxRep) posRep
      idxRep) :
    IsPolyRealizableWithSilentOn C (bd.withInterface posRep idxRep) allows s
      ((Handler.substFunctor impl).map (X := α) (Y := β) program) :=
  h.substitute_silent himpl hcalls hpos hidx hsilent hlens htick htag

end Rules

end DynSystem.DynComputation

end PFunctor
