/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Dynamical.DynComputation.BoundedClosure
public import PolyFun.PFunctor.Dynamical.DynComputation.Loop
public import PolyFun.Realizability.Closure
public import PolyFun.Realizability.PolyRun

/-!
# Admissible loops

`DynComputation.loop tick B`, in `PolyFun/PFunctor/Dynamical/DynComputation/Loop.lean`, runs the
body `B` from a loop state until it returns `Sum.inr value`, with the call `tick` between two
iterations. This file makes it admissible and gives it a polynomial run.

`Realization.loop` reuses the state representation of the body's realization. Its readout reads
the body's readout and exposes `tick` where the body hands back a loop state, so the constant map
`fun _ => tick` on loop states must be admissible. Its transition advances the body, or, where the
body hands back a loop state, tests that the answer is tagged with `tick` and starts the body again.
That test is the pullback of the identity lens, as for `Realization.call` in
`PolyFun/Realizability/Closure.lean`.

`PolyRun.loop` runs the loop from a loop state `start input` computed from the input. It bounds the
rounds and the space from the body's run and two facts about the loop states that the body hands
back. An invariant on loop states, relative to the input, holds of `start input` and is kept by
every iteration. It puts every loop state in the domain of the body's run and bounds its size by a
polynomial in the size of the input. A measure decreases along every iteration, and a polynomial
in the size of the input bounds it at `start input`. These facts are asked for at the inputs in the
domain of the loop's run, and the facts about iterations are stated on the program `body` that the
body's run implements. `DynComputation.Implements.post_of_reachableUnder`, in
`PolyFun/PFunctor/Dynamical/DynComputation/Charge.lean`, carries them to the states that the machine
reaches. The invariant is what keeps a loop state from growing across iterations, which bounds on
each iteration alone do not control. The loop then returns within
`(measure (start input) + 1) * (r + 1)` rounds, where `r` bounds the rounds of the body at the loop
states of the invariant, and its space is the largest size of a state that the loop reaches.

## Main definitions

* `PFunctor.DynSystem.DynComputation.Realization.loop`: the realization of a loop, on the
  realization of its body.
* `PFunctor.DynSystem.DynComputation.PolyRun.loop`: the polynomial run of a loop from a loop state
  computed from the input, on the polynomial run of its body.

## Main statements

* `PFunctor.DynSystem.DynComputation.head_loop`, `PFunctor.DynSystem.DynComputation.update?_loop`:
  the readout and the transition of a loop, through those of its body.
* `PFunctor.DynSystem.DynComputation.PolyRun.implements_loop`: the polynomial run of a loop
  implements, at `start input`, every family of free programs that satisfies the loop's unfolding
  equation over the body's program.
-/

@[expose] public section

universe u v

namespace PFunctor.DynSystem.DynComputation

open StepClass

variable {p : PFunctor.{u, u}} {α β : Type u}

/-! ## The step maps of a loop -/

section StepMaps

variable (tick : p.A) (B : DynComputation.{u} p α (α ⊕ β))

/-- The readout of a loop is the body's readout, with `tick` exposed where the body hands back a
loop state. -/
theorem head_loop (state : B.State) :
    (B.loop tick).head state =
      Sum.elim (Sum.elim (fun _ ↦ Sum.inr tick) Sum.inl) Sum.inr (B.head state) := by
  rw [head_eq_sumMap_view, view_loop, head_eq_sumMap_view]
  rcases B.view state with (_ | _) | _ <;> rfl

variable [DecidableEq p.A]

/-- The transition of a loop advances the body at a query of the body. Where the body hands back
the loop state `next`, an answer tagged with `tick` starts the body from `next`. Where the body
returns, no answer is a step. -/
theorem update?_loop (state : B.State) (index : p.Idx) :
    (B.loop tick).update? (state, index) =
      Sum.elim
        (Sum.elim
          (fun next ↦ ((Lens.id p).pullHeadIdx β (Sum.inr tick, index)).map fun _ ↦ B.init next)
          fun _ ↦ none)
        (fun _ ↦ B.update? (state, index)) (B.head state) := by
  obtain ⟨position, direction⟩ := index
  rw [head_eq_sumMap_view]
  rcases hview : B.view state with (next | value) | ⟨position', successor⟩
  · by_cases h : position = tick
    · subst h
      rw [update?_of_view_query _ (view_loop_of_continue hview) direction]
      exact (congrArg (Option.map fun _ ↦ B.init next)
        ((Lens.id p).pullHeadIdx_inr_toFunA β position direction)).symm
    · rw [update?_of_view_query_of_ne _ (view_loop_of_continue hview)
        (index := ⟨position, direction⟩) h]
      exact (congrArg (Option.map fun _ ↦ B.init next)
        ((Lens.id p).pullHeadIdx_inr_of_ne β tick h)).symm
  · exact update?_of_view_return _ (view_loop_of_return hview) _
  · unfold update?
    rw [view_loop_of_query hview, hview]
    rfl

end StepMaps

variable [DecidableEq p.A] {C : StepClass.{u, v}} [P : C.HasProd] [S : C.HasSum] [O : C.HasOption]
  {bd : Boundary C p α β} {tick : p.A}

/-! ## The realization of a loop -/

/-- The admissible realization of a loop, `DynComputation.loop`, on the realization `R` of its
body. The loop states are represented by `bd.input`, and the body returns into their sum with the
results. The state representation, the initialization and the queries are those of `R`.

The readout exposes `tick` where the body hands back a loop state, which needs the constant map
`htick`. The transition checks that an answer at such a state is tagged with `tick`. That tag test
is the pullback of the identity lens, so the hypothesis `htag` is that the identity lens is
`Lens.IsAdmissible`, as for `Realization.call`. Distributivity lets the transition dispatch on the
body's readout while it retains the state and the answer index. -/
@[simps machine state]
def Realization.loop [C.IsDistributive] (R : Realization C (bd.withOut (S.sum bd.input bd.out)))
    (htick : C.Hom bd.input bd.pos fun _ ↦ tick)
    (htag : (Lens.id p).IsAdmissible C bd bd.pos bd.idx) : Realization C bd where
  machine := R.machine.loop tick
  state := R.state
  init_mem := R.init_mem
  head_mem := (C.comp_mem R.head_mem (S.elim_mem
      (S.elim_mem (C.comp_mem htick (S.inr_mem bd.out bd.pos)) (S.inl_mem bd.out bd.pos))
      (S.inr_mem bd.out bd.pos))).congr fun state ↦ (head_loop tick R.machine state).symm
  update_mem := by
    -- The body hands back a loop state: test the tag against `tick`, then start the body again.
    have hcontinue : C.Hom (P.prod bd.input (P.prod R.state bd.idx)) (O.option R.state)
        fun y ↦ ((Lens.id p).pullHeadIdx β (Sum.inr tick, y.2.2)).map fun _ ↦ R.machine.init y.1 :=
      (C.comp_mem
        (P.pair_mem
          (C.comp_mem
            (P.pair_mem (C.comp_mem (P.fst_mem bd.input (P.prod R.state bd.idx))
                (C.comp_mem htick (S.inr_mem bd.out bd.pos)))
              (C.comp_mem (P.snd_mem bd.input (P.prod R.state bd.idx))
                (P.snd_mem R.state bd.idx)))
            htag.onPull)
          (P.fst_mem bd.input (P.prod R.state bd.idx)))
        (HasOption.omapCtx_mem (C.comp_mem (P.snd_mem bd.idx bd.input) R.init_mem))).congr
        fun _ ↦ rfl
    -- The body has returned, or hands back a loop state.
    have hreturned : C.Hom (P.prod (S.sum bd.input bd.out) (P.prod R.state bd.idx))
        (O.option R.state) fun y ↦ Sum.elim
          (fun next ↦ ((Lens.id p).pullHeadIdx β (Sum.inr tick, y.2.2)).map
            fun _ ↦ R.machine.init next)
          (fun _ ↦ none) y.1 :=
      IsDistributive.elimCtx_mem hcontinue (O.none_mem _ R.state)
    -- The body exposes a query: advance it.
    have hquery : C.Hom (P.prod bd.pos (P.prod R.state bd.idx)) (O.option R.state)
        fun y ↦ R.machine.update? y.2 :=
      C.comp_mem (P.snd_mem bd.pos (P.prod R.state bd.idx)) R.update_mem
    refine (C.comp_mem
      (P.withInput_mem (C.comp_mem (P.fst_mem R.state bd.idx) R.head_mem))
      (IsDistributive.elimCtx_mem hreturned hquery)).congr ?_
    rintro ⟨state, index⟩
    exact (update?_loop tick R.machine state index).symm

/-! ## The polynomial run of a loop -/

variable [C.HasSize] {allows : ∀ position, p.B position → Prop}

namespace PolyRun

section Loop

variable [C.IsDistributive] {σ : Type u} {stateRep : C.Str σ} {s : Set α} {t : Set σ}
  {R : PolyRun C ((bd.withInput stateRep).withOut (S.sum stateRep bd.out)) allows t}
  {body : σ → FreeM p (σ ⊕ β)} {start : α → σ}

/-- The polynomial run of a loop on the inputs in `s`: `Realization.loop` on the polynomial run `R`
of its body, started at the loop state `start input`. `R` implements `body`, a program on loop
states that returns the next loop state or the result, and is a run on the loop states in `t`.

For an input in `s`, `invariant input` describes the loop states reached from `start input`: it
holds of `start input`, and along allowed answers every loop state that `body` hands back from a
loop state of `invariant input` is again one, with a smaller `measure` (`step`). Its loop states lie
in `t` (`invariant_mem`), and it bounds their size by a polynomial in the size of `input`
(`invariant_le`). A polynomial in that size bounds `measure (start input)` too (`measure_le`).

From an input in `s` the loop returns within `(measure (start input) + 1) * (r + 1)` rounds, where
`r` is the largest number of rounds of `R` at a loop state of `invariant input`: at most
`measure (start input) + 1` iterations, each followed by at most one call to `tick`. Outside `s`
the rounds are zero. The space is the largest size of a state that the loop reaches. Both are
polynomial because the rounds and the space of `R` are polynomial in the size of the loop state.
The invariant is what keeps loop states from growing across iterations, which bounds on each
iteration alone do not control. -/
@[simps! rounds]
noncomputable def loop (hbody : R.machine.Implements body)
    (htick : C.Hom stateRep bd.pos fun _ ↦ tick)
    (htag : (Lens.id p).IsAdmissible C bd bd.pos bd.idx) (hstart : C.Hom bd.input stateRep start)
    (invariant : α → σ → Prop) (invariant_start : ∀ input ∈ s, invariant input (start input))
    (invariant_mem : ∀ input ∈ s, ∀ state, invariant input state → state ∈ t)
    (measure : σ → ℕ)
    (step : ∀ input ∈ s, ∀ state, invariant input state →
      FreeM.wpFold (OpSpec.demonicUnder allows) (body state)
        (Sum.elim (fun next ↦ invariant input next ∧ measure next < measure state) fun _ ↦ True))
    (invariant_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input ∈ s, ∀ state, invariant input state → HasSize.size stateRep state ≤ bound input)
    (measure_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input ∈ s, measure (start input) ≤ bound input) :
    PolyRun C bd allows s :=
  have hstep : ∀ input ∈ s, ∀ state target next, invariant input state →
      R.machine.ReachableUnder allows (R.machine.init state) target →
        R.machine.view target = Sum.inl (Sum.inl next) →
          invariant input next ∧ measure next < measure state :=
    fun input hinput state _ next h hreach hview ↦
      hbody.post_of_reachableUnder (step input hinput state h) hreach hview
  ofReachableBound ((R.toRealization.loop htick ⟨htag.onPos, htag.onPull⟩).precomp hstart)
    (fun input ↦ (⨆ _ : input ∈ s, measure (start input) + 1) *
      ((⨆ state : {state // input ∈ s ∧ invariant input state}, R.rounds state.val) + 1))
    (fun input hinput ↦ by
      obtain ⟨bound, hboundPoly, hbound⟩ := invariant_le
      obtain ⟨roundsBound, -, hrounds⟩ := R.rounds_poly.exists_le_of_size_le hboundPoly
      rw [ciSup_pos hinput]
      refine (resolvesInUnder_setInit_iff _ allows _ _ _).mpr
        (resolvesInUnder_loop (invariant input) measure _ (fun state h ↦ ?_)
          (hstep input hinput) (invariant_start input hinput))
      exact (R.resolves state (invariant_mem input hinput state h)).mono
        (le_ciSup (f := fun state : {state // input ∈ s ∧ invariant input state} ↦
            R.rounds state.val)
          ⟨roundsBound input, by
            rintro _ ⟨state, rfl⟩
            exact hrounds input state.val
              (hbound input state.property.1 state.val state.property.2)⟩
          ⟨state, hinput, h⟩))
    (by
      obtain ⟨bound, hboundPoly, hbound⟩ := invariant_le
      obtain ⟨roundsBound, hroundsPoly, hrounds⟩ :=
        R.rounds_poly.exists_le_of_size_le hboundPoly
      obtain ⟨measureBound, hmeasurePoly, hmeasure⟩ := measure_le
      refine ((hmeasurePoly.add hroundsPoly).mul_succ_pow 1 2).mono fun input ↦ ?_
      have hm : (⨆ _ : input ∈ s, measure (start input) + 1) ≤ measureBound input + 1 :=
        ciSup_le' fun hinput ↦ Nat.succ_le_succ (hmeasure input hinput)
      have hle : (⨆ state : {state // input ∈ s ∧ invariant input state}, R.rounds state.val) ≤
          roundsBound input :=
        ciSup_le' fun state ↦
          hrounds input state.val (hbound input state.property.1 state.val state.property.2)
      calc (⨆ _ : input ∈ s, measure (start input) + 1) *
            ((⨆ state : {state // input ∈ s ∧ invariant input state}, R.rounds state.val) + 1)
          ≤ (measureBound input + roundsBound input + 1) *
              (measureBound input + roundsBound input + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ = 1 * (measureBound input + roundsBound input + 1) ^ 2 := by rw [one_mul, sq])
    (by
      obtain ⟨bound, hboundPoly, hbound⟩ := invariant_le
      obtain ⟨spaceBound, hspacePoly, hspace⟩ := R.space_poly.exists_le_of_size_le hboundPoly
      refine ⟨spaceBound, hspacePoly, fun input hinput reached hreach ↦ ?_⟩
      obtain ⟨state, hstate, hreached⟩ := exists_of_reachableUnder_loop (invariant input)
        (fun state target next h hreach hview ↦ (hstep input hinput state target next h hreach
          hview).1)
        (invariant_start input hinput) ((reachableUnder_setInit_iff _ allows _ _ _).mp hreach)
      exact (R.space_le state (invariant_mem input hinput state hstate) reached hreached).trans
        (hspace input state (hbound input hinput state hstate)))

/-- The polynomial run of a loop implements every family `program` that satisfies the loop's
unfolding equation over `body`, started at `start input`: run `body`, and at `Sum.inl next` make
the call `tick` and continue with `program next`, while at `Sum.inr value` return `value`. -/
theorem implements_loop (hbody : R.machine.Implements body)
    (htick : C.Hom stateRep bd.pos fun _ ↦ tick)
    (htag : (Lens.id p).IsAdmissible C bd bd.pos bd.idx) (hstart : C.Hom bd.input stateRep start)
    (invariant : α → σ → Prop) (invariant_start : ∀ input ∈ s, invariant input (start input))
    (invariant_mem : ∀ input ∈ s, ∀ state, invariant input state → state ∈ t)
    (measure : σ → ℕ)
    (step : ∀ input ∈ s, ∀ state, invariant input state →
      FreeM.wpFold (OpSpec.demonicUnder allows) (body state)
        (Sum.elim (fun next ↦ invariant input next ∧ measure next < measure state) fun _ ↦ True))
    (invariant_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input ∈ s, ∀ state, invariant input state → HasSize.size stateRep state ≤ bound input)
    (measure_le : ∃ bound : α → ℕ, IsPolyBounded bd.input bound ∧
      ∀ input ∈ s, measure (start input) ≤ bound input)
    {program : σ → FreeM p β}
    (hprogram : ∀ state, program state = (body state).bind
      (Sum.elim (fun next ↦ (FreeM.lift tick).bind fun _ ↦ program next) FreeM.pure)) :
    (loop hbody htick htag hstart invariant invariant_start invariant_mem measure step invariant_le
      measure_le).machine.Implements fun input ↦ program (start input) :=
  (hbody.loop tick hprogram).contramapInput start

end Loop

end PolyRun

end PFunctor.DynSystem.DynComputation
