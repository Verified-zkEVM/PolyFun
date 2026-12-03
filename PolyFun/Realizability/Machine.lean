/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Dynamical.DynComputation.Iterate

/-!
# First-order step maps of a returning dynamical computation

A `DynComputation`'s dynamics are carried by `view`, whose codomain
`β ⊕ p.Obj State` stores a *function-valued* continuation and whose second
component is dependent on the exposed position. Neither shape can be constrained
by a predicate on plain functions. This module presents the same dynamics as
first-order maps between plain types:

* `head : State → β ⊕ p.A`, the one-step readout: the value returned at a
  resolved state, or the query position exposed at an unresolved one. This is
  the computational-view reordering of the position map of the computation's
  operation-first underlying lens.
* `update? : State × p.Idx → Option State`, the continuation, flattened onto the
  whole index space `p.Idx = Σ a, p.B a`. `none` means the pair is not a step the
  computation can take: the state has already returned, or the answer is tagged
  with a position the computation is not exposing.

`updateFlat`, `expose`, and `stepD` are derived compatibility accessors: a total
state-to-state transition, a total query selector, and the deterministic one-step
transition against a fixed pure handler. The optional readout is `DynComputation.result?`,
in `PolyFun/PFunctor/Dynamical/DynComputation/Iterate.lean`, which `result?_eq_some_iff`
relates to `head`. `stepD` is `DynComputation.stutterStep` in `Id` when the state and the
directions share a universe (`stepD_eq_stutterStep`). These accessors are
useful for execution and for clients of a total transition, but they are not the compositional
resource boundary. A quantitative realization should cost `head` and the partial
`update?` directly. Junk inputs and already-returned states then cannot acquire a
conventional total-step cost.

## Main definitions

* `PFunctor.DynSystem.DynComputation.head`: the one-step readout.
* `PFunctor.DynSystem.DynComputation.update?`: the partial transition, flattened over the
  whole index space.
* `PFunctor.DynSystem.DynComputation.updateFlat`: the total transition that keeps the state
  where `update?` is `none`.
* `PFunctor.Lens.pullHeadIdx`: the flattened answer pullback of a lens, with no preimage at a
  resolved readout or a mismatched tag.

## Main statements

* `PFunctor.DynSystem.DynComputation.update?_seqComp_inl`: at a left state of a sequential
  composition, the partial transition advances the first phase or hands off to the second,
  for every answer index.
* `PFunctor.DynSystem.DynComputation.update?_wrap`: the partial transition of a wrapped
  computation pulls the answer back along the lens.
* `PFunctor.DynSystem.DynComputation.update?_withInput`,
  `PFunctor.DynSystem.DynComputation.update?_sumElim_inl`,
  `PFunctor.DynSystem.DynComputation.update?_sumElim_inr`: retaining the input and case analysis
  on the input step the machine that runs and keep the rest of the state.
* `PFunctor.DynSystem.DynComputation.ofStep_step_eq_of_flat_eq`: a step function is
  determined by the `head` and `update?` it induces.

## Implementation notes

**Partiality is load-bearing.** The total variant `updateFlat`, which collapses
`none` to the unchanged state, does not compose across a state coproduct with a
handoff: at a left state whose intermediate value has been handed to the second
phase, a mismatched tag leaves the composite in the *left* summand while the
second phase alone would stay at its own initial state. Reconciling those junk
values would require the ambient class to contain a decidable-equality test on
interface positions. With `none` they agree, and `update?_seqComp_inl` becomes an
equation unconditional in the answer index.

Nothing constrains where `none` occurs beyond what the semantics forces, and the
run semantics never feeds a direction at a position other than the exposed one.
The flattening therefore carries no coherence side conditions; the only cost is
`DecidableEq p.A`.

`ofStep_step_eq_of_flat_eq` records that the presentation is faithful: a step
function is determined by the `head` and `update?` it induces. Constraining
those two maps (plus `init`) is therefore a constraint on the machine itself and not on an
arbitrary projection of it.

Every map here is spelled with `Sum` and `Option` combinators rather than with
`match`. An auto-generated matcher abstracts the computation and blocks
unification across distinct input types, whereas combinator applications reduce
by congruence over the shared `view`; that is exactly why the `setInit`
transport lemmas below hold by `rfl`.
-/

@[expose] public section

universe u v w uA uB uA₂ uB₂ uα uβ uγ

namespace PFunctor

/- The step maps pair positions and directions through Mathlib's `Idx` definition.
Unifying those dependent pairs needs `Idx` to unfold at implicit transparency.
`implicit_reducible` keeps it opaque to simp and typeclass resolution. Mathlib
already gives `Obj` the corresponding transparency for positions and continuations. -/
attribute [local implicit_reducible] PFunctor.Idx

namespace DynSystem.DynComputation

variable {p : PFunctor.{uA, uB}} {α : Type uα} {β : Type uβ}

/-! ## The one-step readout -/

/-- The one-step readout of a returning computation: the value returned at a
resolved state, or the query position exposed at an unresolved one.

This is the computational readout of `view`: the operation-first raw carrier
stores positions as `p.A ⊕ β`, while clients observe returns first as
`β ⊕ p.A`. Computations sharing `toMachine` still share this map
definitionally, and interface or result transport act on it by plain
post-composition. -/
def head (M : DynComputation.{u} p α β) : M.State → β ⊕ p.A :=
  fun state => Sum.map id Sigma.fst (M.view state)

private theorem sumMap_fst_unpack {X : Type w}
    (step : (p + C.{uβ, uB} β).Obj X) :
    Sum.map id Sigma.fst (Resumption.unpack (β := β) step) = step.1.swap := by
  rcases step with ⟨position, next⟩
  cases position <;> rfl

theorem head_def (M : DynComputation.{u} p α β) (state : M.State) :
    M.head state = (M.toDynSystem.expose state).swap := by
  change Sum.map id Sigma.fst (Resumption.unpack (M.toDynSystem.out state)) = _
  exact sumMap_fst_unpack (M.toDynSystem.out state)

/-- The readout is the position component of the one-step view: it forgets the
continuation and keeps the returned value or the exposed position. -/
theorem head_eq_sumMap_view (M : DynComputation.{u} p α β) (state : M.State) :
    M.head state = Sum.map id Sigma.fst (M.view state) :=
  rfl

theorem head_eq_inl_of_view (M : DynComputation.{u} p α β)
    {state : M.State} {value : β} (hview : M.view state = Sum.inl value) :
    M.head state = Sum.inl value := by
  rw [head_eq_sumMap_view, hview]; rfl

theorem head_eq_inr_of_view (M : DynComputation.{u} p α β)
    {state : M.State} {query : p.Obj M.State}
    (hview : M.view state = Sum.inr query) :
    M.head state = Sum.inr query.1 := by
  rw [head_eq_sumMap_view, hview]; rfl

/-- An implementation of an immediate return exposes that return at its initial state. -/
theorem head_init_eq_of_implements_pure (M : DynComputation.{u} p α β) {g : α → β}
    (h : M.Implements fun v ↦ FreeM.pure (g v)) (v : α) :
    M.head (M.init v) = Sum.inl (g v) := by
  have firstStep := congrArg Resumption.dest (h v)
  rw [dest_denote] at firstStep
  change Sum.map (fun result ↦ result) (p.map M.toDynSystem.behavior) (M.view (M.init v)) =
    Sum.inl (g v) at firstStep
  cases viewEquation : M.view (M.init v) with
  | inl result =>
      rw [viewEquation] at firstStep
      simp only [Sum.map_inl, Sum.inl.injEq] at firstStep
      simpa [firstStep] using M.head_eq_inl_of_view viewEquation
  | inr query =>
      simp_all

/-! ## The flattened transition -/

/-- The continuation of a returning computation, flattened onto the whole index
space as a *partial* function.

`none` means the pair is not a step the computation can take: the state has
already returned, or the answer is tagged with a position the computation is not
exposing. `some state'` means the answer is one the computation is waiting for and
`state'` is where it goes.

Partiality is what makes the flattening compositional. The total variant
`updateFlat` collapses `none` to the unchanged state, which supplies a convenient
plain state-to-state compatibility map, but does not compose across a state
coproduct with a handoff: at a left state whose intermediate value has been handed
over, the composite stays in the left summand on a mismatched tag while the second
phase alone would stay at its own initial state. With `none` both are `none`. -/
def update? [DecidableEq p.A] (M : DynComputation.{u} p α β) :
    M.State × p.Idx → Option M.State := fun step =>
  (M.view step.1).elim (fun _ => none)
    (fun query =>
      if h : step.2.1 = query.1 then some (query.2 (h ▸ step.2.2)) else none)

theorem update?_of_view_return [DecidableEq p.A] (M : DynComputation.{u} p α β)
    {state : M.State} {value : β} (hview : M.view state = Sum.inl value)
    (index : p.Idx) : M.update? (state, index) = none := by
  unfold update?; rw [hview]; rfl

theorem update?_of_view_query [DecidableEq p.A] (M : DynComputation.{u} p α β)
    {state : M.State} {position : p.A} {next : p.B position → M.State}
    (hview : M.view state = Sum.inr ⟨position, next⟩)
    (direction : p.B position) :
    M.update? (state, ⟨position, direction⟩) = some (next direction) := by
  unfold update?; simp_all

theorem update?_of_view_query_of_ne [DecidableEq p.A]
    (M : DynComputation.{u} p α β) {state : M.State} {query : p.Obj M.State}
    (hview : M.view state = Sum.inr query) {index : p.Idx}
    (hne : index.1 ≠ query.1) : M.update? (state, index) = none := by
  unfold update?; simp_all

/-- The total variant of the flattened transition: a mismatched tag or an already
returned state leaves the state unchanged.

It is derived from `update?`, so the two never disagree about which answers are
steps. Quantitative and compositional clients should nevertheless charge
`update?`: the `getD` convention deliberately erases whether a tagged answer was
an enabled transition. -/
def updateFlat [DecidableEq p.A] (M : DynComputation.{u} p α β)
    (step : M.State × p.Idx) : M.State :=
  (M.update? step).getD step.1

theorem updateFlat_eq_getD [DecidableEq p.A] (M : DynComputation.{u} p α β)
    (step : M.State × p.Idx) :
    M.updateFlat step = (M.update? step).getD step.1 := rfl

theorem updateFlat_of_view_return [DecidableEq p.A] (M : DynComputation.{u} p α β)
    {state : M.State} {value : β} (hview : M.view state = Sum.inl value)
    (index : p.Idx) : M.updateFlat (state, index) = state := by
  unfold updateFlat; rw [M.update?_of_view_return hview index]; rfl

theorem updateFlat_of_view_query [DecidableEq p.A] (M : DynComputation.{u} p α β)
    {state : M.State} {position : p.A} {next : p.B position → M.State}
    (hview : M.view state = Sum.inr ⟨position, next⟩)
    (direction : p.B position) :
    M.updateFlat (state, ⟨position, direction⟩) = next direction := by
  unfold updateFlat; rw [M.update?_of_view_query hview direction]; rfl

theorem updateFlat_of_view_query_of_ne [DecidableEq p.A]
    (M : DynComputation.{u} p α β) {state : M.State} {query : p.Obj M.State}
    (hview : M.view state = Sum.inr query) {index : p.Idx}
    (hne : index.1 ≠ query.1) : M.updateFlat (state, index) = state := by
  unfold updateFlat; rw [M.update?_of_view_query_of_ne hview hne]; rfl

/-- A transition from a state reachable by any answers lands in a state reachable by any answers:
it follows the exposed query or leaves the state where it is. -/
theorem ReachableUnder.updateFlat [DecidableEq p.A] {M : DynComputation.{u} p α β}
    {source state : M.State} (h : M.ReachableUnder (fun _ _ => True) source state)
    (index : p.Idx) : M.ReachableUnder (fun _ _ => True) source (M.updateFlat (state, index)) := by
  cases hview : M.view state with
  | inl value => rwa [M.updateFlat_of_view_return hview]
  | inr query =>
      rcases query with ⟨position, next⟩
      rcases index with ⟨position', direction⟩
      by_cases hposition : position' = position
      · subst hposition
        rw [M.updateFlat_of_view_query hview]
        exact h.tail hview direction trivial
      · rwa [M.updateFlat_of_view_query_of_ne (index := ⟨position', direction⟩) hview hposition]

/-! ## Derived machine-facing accessors -/

@[deprecated result? (since := "2026-12-02")] alias output := result?

/-- The query a computation selects at a state. At a resolved state, where no
query is exposed, this is the interface's default position; the run semantics
never consults that value. -/
def expose [Inhabited p.A] (M : DynComputation.{u} p α β) (state : M.State) : p.A :=
  (M.head state).elim (fun _ => default) id

/-- The deterministic one-step transition of a computation against a fixed pure
handler. A resolved state is absorbing. -/
def stepD (M : DynComputation.{u} p α β) (handler : (a : p.A) → p.B a)
    (state : M.State) : M.State :=
  (M.view state).elim (fun _ => state) (fun query => query.2 (handler query.1))

/-- A state returns `value` exactly when its one-step readout is `Sum.inl value`. -/
@[simp] theorem result?_eq_some_iff (M : DynComputation.{u} p α β)
    (state : M.State) (value : β) :
    M.result? state = some value ↔ M.head state = Sum.inl value := by
  unfold result? head
  cases M.view state <;> simp

@[deprecated result?_eq_some_iff (since := "2026-12-02")]
alias output_eq_some_iff := result?_eq_some_iff

/-- Reading the one-step readout with `value` at a query gives the returned value of the state,
or `value` at a state that has not returned. -/
theorem head_elim_eq_getD_result? (M : DynComputation.{u} p α β) (state : M.State) (value : β) :
    (M.head state).elim id (fun _ => value) = (M.result? state).getD value := by
  unfold result? head
  cases M.view state <;> rfl

@[simp] theorem stepD_of_view_return (M : DynComputation.{u} p α β)
    (handler : (a : p.A) → p.B a) {state : M.State} {value : β}
    (hview : M.view state = Sum.inl value) : M.stepD handler state = state := by
  unfold stepD; rw [hview]; rfl

@[simp] theorem stepD_of_view_query (M : DynComputation.{u} p α β)
    (handler : (a : p.A) → p.B a) {state : M.State} {query : p.Obj M.State}
    (hview : M.view state = Sum.inr query) :
    M.stepD handler state = query.2 (handler query.1) := by
  unfold stepD; rw [hview]; rfl

/-- When the state and the directions share a universe, the deterministic step against a pure
handler is `stutterStep` in `Id` against the same answers. -/
theorem stepD_eq_stutterStep {q : PFunctor.{uA, uB}} (M : DynComputation.{uB} q α β)
    (handler : (a : q.A) → q.B a) (state : M.State) :
    M.stepD handler state = M.stutterStep (m := Id) ⟨handler⟩ state := rfl

/-! ## Transport along replacement of the initialization

Every step map is shared definitionally by computations that share `toMachine`.
-/

@[simp] theorem head_setInit {γ : Type uγ} (M : DynComputation.{u} p α β)
    (g : γ → M.State) (state : M.State) :
    (M.setInit g).head state = M.head state := rfl

@[simp] theorem update?_setInit [DecidableEq p.A] {γ : Type uγ}
    (M : DynComputation.{u} p α β) (g : γ → M.State) (step : M.State × p.Idx) :
    (M.setInit g).update? step = M.update? step := rfl

@[simp] theorem updateFlat_setInit [DecidableEq p.A] {γ : Type uγ}
    (M : DynComputation.{u} p α β) (g : γ → M.State) (step : M.State × p.Idx) :
    (M.setInit g).updateFlat step = M.updateFlat step := rfl

@[simp] theorem result?_setInit {γ : Type uγ} (M : DynComputation.{u} p α β)
    (g : γ → M.State) (state : M.State) :
    (M.setInit g).result? state = M.result? state := rfl

@[deprecated result?_setInit (since := "2026-12-02")] alias output_setInit := result?_setInit

@[simp] theorem expose_setInit [Inhabited p.A] {γ : Type uγ}
    (M : DynComputation.{u} p α β) (g : γ → M.State) (state : M.State) :
    (M.setInit g).expose state = M.expose state := rfl

@[simp] theorem stepD_setInit {γ : Type uγ} (M : DynComputation.{u} p α β)
    (g : γ → M.State) (handler : (a : p.A) → p.B a) (state : M.State) :
    (M.setInit g).stepD handler state = M.stepD handler state := rfl

/-! ## Transport along result mapping -/

@[simp] theorem head_mapResult {γ : Type uγ} (M : DynComputation.{u} p α β)
    (f : β → γ) (state : M.State) :
    (M.mapResult f).head state = Sum.map f id (M.head state) := by
  unfold head
  rw [mapResult_view]
  cases M.view state <;> rfl

@[simp] theorem update?_mapResult [DecidableEq p.A] {γ : Type uγ}
    (M : DynComputation.{u} p α β) (f : β → γ) (step : M.State × p.Idx) :
    (M.mapResult f).update? step = M.update? step := by
  unfold update?
  rw [mapResult_view]
  cases hview : M.view step.1 with
  | inl value => rfl
  | inr query => rfl

@[simp] theorem updateFlat_mapResult [DecidableEq p.A] {γ : Type uγ}
    (M : DynComputation.{u} p α β) (f : β → γ) (step : M.State × p.Idx) :
    (M.mapResult f).updateFlat step = M.updateFlat step := by
  unfold updateFlat
  rw [M.update?_mapResult f step]

/-! ## Transport along interface transport -/

@[simp] theorem head_wrap {q : PFunctor.{uA₂, uB₂}} (M : DynComputation.{u} p α β)
    (lens : Lens p q) (state : M.State) :
    (M.wrap lens).head state = Sum.map id lens.toFunA (M.head state) := by
  unfold head
  rw [wrap_view]
  cases M.view state <;> rfl

/-- The flattened index pullback of a lens, absorbing the resolved case: an answer
at the position the lens exposes for `a` is pulled back to an answer at `a`, while
a resolved readout or a mismatched tag has no preimage.

The domain carries the machine's whole readout `β ⊕ p.A` rather than just a
position. Absorbing the resolved case here is what lets interface transport avoid
`expose` and hence avoid needing an admissible constant `default`. -/
def _root_.PFunctor.Lens.pullHeadIdx {q : PFunctor.{uA₂, uB₂}} [DecidableEq q.A]
    (lens : Lens p q) (β : Type uβ) : (β ⊕ p.A) × q.Idx → Option p.Idx := fun x =>
  x.1.elim (fun _ => none)
    (fun a =>
      if h : x.2.1 = lens.toFunA a then
        some ⟨a, lens.toFunB a (h ▸ x.2.2)⟩
      else none)

section PullHeadIdx

variable {q : PFunctor.{uA₂, uB₂}} [DecidableEq q.A] (lens : Lens p q) (β : Type uβ)

/-- A resolved readout has no preimage. -/
@[simp] theorem _root_.PFunctor.Lens.pullHeadIdx_inl (value : β) (index : q.Idx) :
    lens.pullHeadIdx β (Sum.inl value, index) = none := rfl

/-- An answer at the position that the lens exposes for `position` pulls back to an answer at
`position`. -/
@[simp] theorem _root_.PFunctor.Lens.pullHeadIdx_inr_toFunA (position : p.A)
    (direction : q.B (lens.toFunA position)) :
    lens.pullHeadIdx β (Sum.inr position, ⟨lens.toFunA position, direction⟩) =
      some ⟨position, lens.toFunB position direction⟩ :=
  dite_eq_left rfl

/-- An answer tagged with another position has no preimage. -/
theorem _root_.PFunctor.Lens.pullHeadIdx_inr_of_ne (position : p.A) {index : q.Idx}
    (hne : index.1 ≠ lens.toFunA position) :
    lens.pullHeadIdx β (Sum.inr position, index) = none :=
  dite_eq_right hne

end PullHeadIdx

/-- Interface transport pulls an answer back along the lens before feeding it to
the underlying computation. The resolved case needs no special handling: the
underlying `update?` is already `none` there. -/
theorem update?_wrap {q : PFunctor.{uA₂, uB₂}} [DecidableEq p.A] [DecidableEq q.A]
    (M : DynComputation.{u} p α β) (lens : Lens p q) (state : M.State)
    (iposition : q.A) (idirection : q.B iposition) :
    (M.wrap lens).update? (state, ⟨iposition, idirection⟩) =
      (lens.pullHeadIdx β (M.head state, ⟨iposition, idirection⟩)).bind
        fun index => M.update? (state, index) := by
  cases hview : M.view state with
  | inl value =>
      rw [update?_of_view_return (M.wrap lens)
          (show (M.wrap lens).view state = Sum.inl value by rw [wrap_view, hview])
          ⟨iposition, idirection⟩,
        head_eq_inl_of_view M hview, Lens.pullHeadIdx_inl, Option.bind_none]
  | inr query =>
      rcases query with ⟨position, next⟩
      have hcomp : (M.wrap lens).view state =
          Sum.inr ⟨lens.toFunA position,
            fun direction => next (lens.toFunB position direction)⟩ := by
        rw [wrap_view, hview]
      rw [head_eq_inr_of_view M hview]
      by_cases h : iposition = lens.toFunA position
      · subst h
        rw [update?_of_view_query (M.wrap lens) hcomp idirection, Lens.pullHeadIdx_inr_toFunA,
          Option.bind_some, update?_of_view_query M hview]
      · rw [update?_of_view_query_of_ne (M.wrap lens) hcomp h,
          Lens.pullHeadIdx_inr_of_ne lens β position h, Option.bind_none]

/-! ## The step maps of a sequential composition -/

section SeqComp

variable {γ : Type uγ}

theorem seqComp_view_inl_of_return (M₁ : DynComputation.{u} p α β)
    (M₂ : DynComputation.{v} p β γ) {state₁ : M₁.State} {value : β}
    (hview : M₁.view state₁ = Sum.inl value) :
    (M₁.seqComp M₂).view (Sum.inl state₁) =
      Sum.map (fun result : γ => result)
        (p.map (Sum.inr : M₂.State → M₁.State ⊕ M₂.State))
        (M₂.view (M₂.init value)) := by
  simp_all

theorem seqComp_view_inl_of_query (M₁ : DynComputation.{u} p α β)
    (M₂ : DynComputation.{v} p β γ) {state₁ : M₁.State}
    {position : p.A} {next : p.B position → M₁.State}
    (hview : M₁.view state₁ = Sum.inr ⟨position, next⟩) :
    (M₁.seqComp M₂).view (Sum.inl state₁) =
      Sum.inr ⟨position, fun direction => Sum.inl (next direction)⟩ := by
  rw [seqComp_view_inl, hview]
  rfl

@[simp] theorem head_seqComp_inr (M₁ : DynComputation.{u} p α β)
    (M₂ : DynComputation.{v} p β γ) (state₂ : M₂.State) :
    (M₁.seqComp M₂).head (Sum.inr state₂) = M₂.head state₂ := by
  rw [head_eq_sumMap_view (M₁.seqComp M₂) (Sum.inr state₂), seqComp_view_inr,
    head_eq_sumMap_view M₂ state₂]
  cases M₂.view state₂ <;> rfl

/-- At a left state the composite reads off `M₁`; a returned intermediate value
is handed over to `M₂`'s initial readout in the same observation. -/
@[simp] theorem head_seqComp_inl (M₁ : DynComputation.{u} p α β)
    (M₂ : DynComputation.{v} p β γ) (state₁ : M₁.State) :
    (M₁.seqComp M₂).head (Sum.inl state₁) =
      Sum.elim (fun value => M₂.head (M₂.init value)) Sum.inr (M₁.head state₁) := by
  rw [head_eq_sumMap_view (M₁.seqComp M₂) (Sum.inl state₁)]
  cases hview : M₁.view state₁ with
  | inl value =>
      rw [seqComp_view_inl_of_return M₁ M₂ hview, head_eq_inl_of_view M₁ hview,
        Sum.elim_inl, head_eq_sumMap_view M₂ (M₂.init value)]
      cases M₂.view (M₂.init value) <;> rfl
  | inr query =>
      rcases query with ⟨position, next⟩
      rw [seqComp_view_inl_of_query M₁ M₂ hview, head_eq_inr_of_view M₁ hview]
      rfl

@[simp] theorem update?_seqComp_inr [DecidableEq p.A]
    (M₁ : DynComputation.{u} p α β) (M₂ : DynComputation.{v} p β γ)
    (state₂ : M₂.State) (index : p.Idx) :
    (M₁.seqComp M₂).update? (Sum.inr state₂, index) =
      Option.map Sum.inr (M₂.update? (state₂, index)) := by
  obtain ⟨position, direction⟩ := index
  cases hview : M₂.view state₂ with
  | inl value =>
      rw [update?_of_view_return (M₁.seqComp M₂)
          (show (M₁.seqComp M₂).view (Sum.inr state₂) = Sum.inl value by
            rw [seqComp_view_inr, hview]; rfl),
        update?_of_view_return M₂ hview]
      rfl
  | inr query =>
      rcases query with ⟨position₂, next₂⟩
      have hcomp : (M₁.seqComp M₂).view (Sum.inr state₂) =
          Sum.inr ⟨position₂, fun direction => Sum.inr (next₂ direction)⟩ := by
        rw [seqComp_view_inr, hview]; rfl
      by_cases h : position = position₂
      · subst h
        rw [update?_of_view_query (M₁.seqComp M₂) hcomp direction,
          update?_of_view_query M₂ hview direction]
        rfl
      · rw [update?_of_view_query_of_ne (M₁.seqComp M₂) hcomp h,
          update?_of_view_query_of_ne M₂ hview h]
        rfl

/-- At a left state the composite advances `M₁`, unless `M₁` has already returned
an intermediate value, in which case control has been handed to `M₂` initialized
at that value.

This equation is **unconditional in the answer index**, which is exactly what
partiality buys. With the total `updateFlat` no such equation holds: on a
mismatched tag the composite stays at `Sum.inl state₁` while `M₂` alone would stay
at `M₂.init value`. With `none` both agree, and the case where `M₂` also returns
immediately is subsumed for the same reason.

This single lemma therefore covers what the total variant would need three conditional
lemmas for: a matching-tag case, a mismatched-tag case, and a both-phases-returned case.
For the total variant this file states only the two uniform lemmas
`updateFlat_seqComp_inr` and `updateFlat_seqComp_inl_of_query`, and
`updateFlat_eq_getD` recovers the other cases from this one. -/
@[simp] theorem update?_seqComp_inl [DecidableEq p.A]
    (M₁ : DynComputation.{u} p α β) (M₂ : DynComputation.{v} p β γ)
    (state₁ : M₁.State) (index : p.Idx) :
    (M₁.seqComp M₂).update? (Sum.inl state₁, index) =
      Sum.elim (fun value => Option.map Sum.inr (M₂.update? (M₂.init value, index)))
        (fun _ : p.A => Option.map Sum.inl (M₁.update? (state₁, index)))
        (M₁.head state₁) := by
  obtain ⟨position, direction⟩ := index
  cases hview : M₁.view state₁ with
  | inr query =>
      rcases query with ⟨position₁, next₁⟩
      rw [head_eq_inr_of_view M₁ hview, Sum.elim_inr]
      have hcomp := seqComp_view_inl_of_query M₁ M₂ hview
      by_cases h : position = position₁
      · subst h
        rw [update?_of_view_query (M₁.seqComp M₂) hcomp direction,
          update?_of_view_query M₁ hview direction]
        rfl
      · rw [update?_of_view_query_of_ne (M₁.seqComp M₂) hcomp h,
          update?_of_view_query_of_ne M₁ hview h]
        rfl
  | inl value =>
      rw [head_eq_inl_of_view M₁ hview, Sum.elim_inl]
      cases hview₂ : M₂.view (M₂.init value) with
      | inl result =>
          rw [update?_of_view_return (M₁.seqComp M₂)
              (state := Sum.inl state₁) (value := result)
              (by rw [seqComp_view_inl_of_return M₁ M₂ hview, hview₂]; rfl),
            update?_of_view_return M₂ hview₂]
          rfl
      | inr query₂ =>
          rcases query₂ with ⟨position₂, next₂⟩
          have hcomp : (M₁.seqComp M₂).view (Sum.inl state₁) =
              Sum.inr ⟨position₂, fun d => Sum.inr (next₂ d)⟩ := by
            rw [seqComp_view_inl_of_return M₁ M₂ hview, hview₂]; rfl
          by_cases h : position = position₂
          · subst h
            rw [update?_of_view_query (M₁.seqComp M₂) hcomp direction,
              update?_of_view_query M₂ hview₂ direction]
            rfl
          · rw [update?_of_view_query_of_ne (M₁.seqComp M₂) hcomp h,
              update?_of_view_query_of_ne M₂ hview₂ h]
            rfl

@[simp] theorem updateFlat_seqComp_inr [DecidableEq p.A]
    (M₁ : DynComputation.{u} p α β) (M₂ : DynComputation.{v} p β γ)
    (state₂ : M₂.State) (index : p.Idx) :
    (M₁.seqComp M₂).updateFlat (Sum.inr state₂, index) =
      Sum.inr (M₂.updateFlat (state₂, index)) := by
  unfold updateFlat
  rw [update?_seqComp_inr]
  cases M₂.update? (state₂, index) <;> rfl

/-- At a left state exposing a query, the composite advances `M₁` inside the left
summand. -/
theorem updateFlat_seqComp_inl_of_query [DecidableEq p.A]
    (M₁ : DynComputation.{u} p α β) (M₂ : DynComputation.{v} p β γ)
    {state₁ : M₁.State} {position₁ : p.A} {next₁ : p.B position₁ → M₁.State}
    (hview : M₁.view state₁ = Sum.inr ⟨position₁, next₁⟩) (index : p.Idx) :
    (M₁.seqComp M₂).updateFlat (Sum.inl state₁, index) =
      Sum.inl (M₁.updateFlat (state₁, index)) := by
  unfold updateFlat
  rw [update?_seqComp_inl, head_eq_inr_of_view M₁ hview, Sum.elim_inr]
  cases M₁.update? (state₁, index) <;> rfl

end SeqComp

/-! ## The step maps of retaining the input -/

/-- The input-retaining readout attaches the carried input to a returned value. -/
@[simp] theorem head_withInput (M : DynComputation.{u} p α β) (state : M.State × α) :
    M.withInput.head state = Sum.map (fun value ↦ (value, state.2)) id (M.head state.1) := by
  rw [head_eq_sumMap_view, head_eq_sumMap_view, view_withInput]
  rcases M.view state.1 with value | ⟨position, next⟩ <;> rfl

/-- The input-retaining partial transition steps the first component and keeps the carried
input. -/
@[simp] theorem update?_withInput [DecidableEq p.A] (M : DynComputation.{u} p α β)
    (state : M.State × α) (index : p.Idx) :
    M.withInput.update? (state, index) =
      Option.map (fun next ↦ (next, state.2)) (M.update? (state.1, index)) := by
  obtain ⟨position, direction⟩ := index
  rcases hview : M.view state.1 with value | ⟨position', next⟩
  · rw [update?_of_view_return M.withInput (view_withInput_of_return M hview),
      update?_of_view_return M hview]
    rfl
  · have hcomp := view_withInput_of_query M hview
    by_cases h : position = position'
    · subst h
      rw [update?_of_view_query M.withInput hcomp direction,
        update?_of_view_query M hview direction]
      rfl
    · rw [update?_of_view_query_of_ne M.withInput hcomp h,
        update?_of_view_query_of_ne M hview h]
      rfl

/-! ## The step maps of case analysis on the input -/

section SumElim

variable {γ : Type uγ}

/-- A state map that commutes with the one-step views preserves the readout. -/
private theorem head_eq_of_view_eq_map {δ : Type w} (M : DynComputation.{u} p α β)
    {N : DynComputation.{v} p δ β} (f : M.State → N.State) {state : M.State}
    (hf : N.view (f state) = Sum.map id (p.map f) (M.view state)) :
    N.head (f state) = M.head state := by
  rw [head_eq_sumMap_view, hf, head_eq_sumMap_view]
  cases M.view state <;> rfl

/-- A state map that commutes with the one-step views commutes with the partial transition. -/
private theorem update?_eq_of_view_eq_map [DecidableEq p.A] {δ : Type w}
    (M : DynComputation.{u} p α β) {N : DynComputation.{v} p δ β} (f : M.State → N.State)
    {state : M.State} (hf : N.view (f state) = Sum.map id (p.map f) (M.view state))
    (index : p.Idx) : N.update? (f state, index) = Option.map f (M.update? (state, index)) := by
  obtain ⟨position, direction⟩ := index
  rcases hview : M.view state with value | ⟨position', next⟩
  · rw [update?_of_view_return N (by rw [hf, hview]; rfl), update?_of_view_return M hview]
    rfl
  · have hN : N.view (f state) = Sum.inr ⟨position', fun direction ↦ f (next direction)⟩ := by
      rw [hf, hview]; rfl
    by_cases h : position = position'
    · subst h
      rw [update?_of_view_query N hN direction, update?_of_view_query M hview direction]
      rfl
    · rw [update?_of_view_query_of_ne N hN h, update?_of_view_query_of_ne M hview h]
      rfl

@[simp] theorem head_sumElim_inl (M₁ : DynComputation.{u} p α β)
    (M₂ : DynComputation.{v} p γ β) (state : M₁.State) :
    (M₁.sumElim M₂).head (Sum.inl state) = M₁.head state :=
  head_eq_of_view_eq_map M₁ (N := M₁.sumElim M₂) Sum.inl (view_sumElim_inl M₁ M₂ state)

@[simp] theorem head_sumElim_inr (M₁ : DynComputation.{u} p α β)
    (M₂ : DynComputation.{v} p γ β) (state : M₂.State) :
    (M₁.sumElim M₂).head (Sum.inr state) = M₂.head state :=
  head_eq_of_view_eq_map M₂ (N := M₁.sumElim M₂) Sum.inr (view_sumElim_inr M₁ M₂ state)

@[simp] theorem update?_sumElim_inl [DecidableEq p.A] (M₁ : DynComputation.{u} p α β)
    (M₂ : DynComputation.{v} p γ β) (state : M₁.State) (index : p.Idx) :
    (M₁.sumElim M₂).update? (Sum.inl state, index) =
      Option.map Sum.inl (M₁.update? (state, index)) :=
  update?_eq_of_view_eq_map M₁ (N := M₁.sumElim M₂) Sum.inl (view_sumElim_inl M₁ M₂ state) index

@[simp] theorem update?_sumElim_inr [DecidableEq p.A] (M₁ : DynComputation.{u} p α β)
    (M₂ : DynComputation.{v} p γ β) (state : M₂.State) (index : p.Idx) :
    (M₁.sumElim M₂).update? (Sum.inr state, index) =
      Option.map Sum.inr (M₂.update? (state, index)) :=
  update?_eq_of_view_eq_map M₂ (N := M₁.sumElim M₂) Sum.inr (view_sumElim_inr M₁ M₂ state) index

end SumElim

/-! ## Faithfulness of the flat presentation

The flat step maps lose nothing: a step function is determined by the readout and
the partial transition it induces. So presenting a computation by
`(State, init, head, update?)` is a genuine presentation rather than a lossy
projection. That is why constraining those three maps is the right notion of an
admissible machine.
-/

/-- A step function is determined by the readout and the partial transition it
induces. -/
theorem ofStep_step_eq_of_flat_eq [DecidableEq p.A] {S : Type u}
    (step₁ step₂ : S → β ⊕ p.Obj S) (init : α → S)
    (hhead : ∀ state, (ofStep (p := p) step₁ init).head state =
      (ofStep (p := p) step₂ init).head state)
    (hupdate : ∀ pair, (ofStep (p := p) step₁ init).update? pair =
      (ofStep (p := p) step₂ init).update? pair) :
    step₁ = step₂ := by
  funext state
  have hview₁ : (ofStep (p := p) step₁ init).view state = step₁ state :=
    view_ofStep step₁ init state
  have hview₂ : (ofStep (p := p) step₂ init).view state = step₂ state :=
    view_ofStep step₂ init state
  have hpos := hhead state
  rw [head_eq_sumMap_view, head_eq_sumMap_view, hview₁, hview₂] at hpos
  cases h₁ : step₁ state with
  | inl value₁ =>
      cases h₂ : step₂ state with
      | inl value₂ =>
          rw [h₁, h₂] at hpos
          change Sum.inl value₁ = Sum.inl value₂ at hpos
          rw [Sum.inl.inj hpos]
      | inr query₂ =>
          rw [h₁, h₂] at hpos
          change Sum.inl value₁ = Sum.inr query₂.1 at hpos
          exact absurd hpos (by simp)
  | inr query₁ =>
      cases h₂ : step₂ state with
      | inl value₂ =>
          rw [h₁, h₂] at hpos
          change Sum.inr query₁.1 = Sum.inl value₂ at hpos
          exact absurd hpos (by simp)
      | inr query₂ =>
          rcases query₁ with ⟨position₁, next₁⟩
          rcases query₂ with ⟨position₂, next₂⟩
          have hposEq : position₁ = position₂ := by
            rw [h₁, h₂] at hpos
            change Sum.inr position₁ = Sum.inr position₂ at hpos
            exact Sum.inr.inj hpos
          subst hposEq
          refine congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (funext fun d => ?_)))
          have := hupdate (state, ⟨position₁, d⟩)
          rw [update?_of_view_query _ (hview₁.trans h₁) d,
            update?_of_view_query _ (hview₂.trans h₂) d] at this
          exact Option.some.inj this

end DynSystem.DynComputation

end PFunctor
