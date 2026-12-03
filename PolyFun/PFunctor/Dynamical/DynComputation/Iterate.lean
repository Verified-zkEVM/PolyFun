/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Dynamical.DynComputation.Bounded
public import ToCslib.Control.Monad.Iterate

/-!
# Runs as iterations of one step

A `DynComputation` run against a handler can be read one step at a time. `stutterStep handler`
moves a state that exposes a query to its successor at the handler's answer, and leaves a returned
state where it is. Iterating it `n` times with `Nat.iterateM` and reading off the returned value
with `result?` gives the handled program, provided the run returns within `n` queries on every
branch of allowed answers. The handler must not distinguish continuations that agree on the allowed
answers. In a monad with `WeaklyLawfulMonadAttach`, this holds when every answer the handler can
return is allowed (`MonadAttach.bind_congr_of_canReturn`, in `PolyFun/Control/Monad/Support.lean`).

`ReachableUnder allows source target` says that answering the queries exposed from `source` with
answers that `allows` accepts can lead to `target`. Every result of such an iteration is reachable
in this sense from its starting state.

## Main definitions

* `PFunctor.DynSystem.DynComputation.ReachableUnder`: the states reachable by allowed answers.
* `PFunctor.DynSystem.DynComputation.result?`: the value a state returns, or `none` at a query.
* `PFunctor.DynSystem.DynComputation.stutterStep`: one step against a handler, which leaves a
  returned state unchanged.

## Main statements

* `PFunctor.DynSystem.DynComputation.Implements.map_some_liftM_eq_iterateM`: for a machine that
  implements `program` and returns within `k ≤ n` allowed queries, `n` steps from the initial
  state of `input` give the handled program `program input`, with its result wrapped in `some`.
* `PFunctor.DynSystem.DynComputation.exists_iterateM_stutterStep_eq_val_map`: every result of the
  iteration is reachable by allowed answers from the starting state.
-/

@[expose] public section

universe u v uA uB uα uβ

namespace PFunctor

namespace DynSystem.DynComputation

/-! ## States reachable by allowed answers -/

section Reachable

variable {p : PFunctor.{uA, uB}} {α : Type uα} {β : Type uβ}

/-- `M.ReachableUnder allows source target`: answering the queries exposed from `source` by
answers that `allows` accepts can lead to `target`. -/
inductive ReachableUnder (M : DynComputation.{u} p α β)
    (allows : ∀ position, p.B position → Prop) : M.State → M.State → Prop
  /-- Every state reaches itself. -/
  | refl (state : M.State) : ReachableUnder M allows state state
  /-- An allowed answer to an exposed query continues the run. -/
  | step {source target : M.State} {position : p.A} {next : p.B position → M.State}
      (hview : M.view source = Sum.inr ⟨position, next⟩) (direction : p.B position)
      (hallows : allows position direction)
      (hreach : ReachableUnder M allows (next direction) target) :
      ReachableUnder M allows source target

variable {M : DynComputation.{u} p α β} {allows : ∀ position, p.B position → Prop}

/-- Reachability by allowed answers is transitive. -/
theorem ReachableUnder.trans {source middle target : M.State}
    (h₁ : M.ReachableUnder allows source middle) (h₂ : M.ReachableUnder allows middle target) :
    M.ReachableUnder allows source target := by
  induction h₁ with
  | refl => exact h₂
  | step hview direction hallows _ ih => exact .step hview direction hallows (ih h₂)

/-- A state reachable by allowed answers reaches the successor of its query at every allowed
answer. -/
theorem ReachableUnder.tail {source state : M.State} (h : M.ReachableUnder allows source state)
    {position : p.A} {next : p.B position → M.State}
    (hview : M.view state = Sum.inr ⟨position, next⟩) (direction : p.B position)
    (hallows : allows position direction) :
    M.ReachableUnder allows source (next direction) :=
  h.trans (.step hview direction hallows (.refl _))

/-- Allowing more answers reaches more states. -/
theorem ReachableUnder.mono_allows {allows' : ∀ position, p.B position → Prop}
    (hAllows : ∀ position direction, allows position direction → allows' position direction)
    {source target : M.State} (h : M.ReachableUnder allows source target) :
    M.ReachableUnder allows' source target := by
  induction h with
  | refl => exact .refl _
  | step hview direction hallows _ ih =>
      exact .step hview direction (hAllows _ direction hallows) ih

end Reachable

/-! ## The returned value of a state -/

section Result

variable {p : PFunctor.{uA, uB}} {α : Type uα} {β : Type uβ}

/-- The value that `state` returns, or `none` when `state` exposes a query. -/
def result? (M : DynComputation.{u} p α β) (state : M.State) : Option β :=
  match M.view state with
  | Sum.inl value => some value
  | Sum.inr _ => none

theorem result?_return (M : DynComputation.{u} p α β) {state : M.State} {value : β}
    (hview : M.view state = Sum.inl value) : M.result? state = some value := by
  simp [result?, hview]

theorem result?_query (M : DynComputation.{u} p α β) {state : M.State} {position : p.A}
    {next : p.B position → M.State} (hview : M.view state = Sum.inr ⟨position, next⟩) :
    M.result? state = none := by
  simp [result?, hview]

end Result

/-! ## One step against a handler -/

section Step

variable {q : PFunctor.{uA, uB}} {α : Type uα} {β : Type uβ} {m : Type uB → Type v}

/-- One step of a run against `handler`. A state that exposes a query moves to its successor at
the handler's answer. A returned state stays where it is, so that a run of a fixed number of steps
keeps its returned state. -/
def stutterStep [Pure m] [Functor m] (M : DynComputation.{uB} q α β) (handler : Handler m q)
    (state : M.State) : m M.State :=
  match M.view state with
  | Sum.inl _ => pure state
  | Sum.inr ⟨position, next⟩ => next <$> handler position

@[simp] theorem stutterStep_return [Pure m] [Functor m] (M : DynComputation.{uB} q α β)
    (handler : Handler m q) {state : M.State} {value : β}
    (hview : M.view state = Sum.inl value) : M.stutterStep handler state = pure state := by
  simp [stutterStep, hview]

theorem stutterStep_query [Pure m] [Functor m] (M : DynComputation.{uB} q α β)
    (handler : Handler m q) {state : M.State} {position : q.A} {next : q.B position → M.State}
    (hview : M.view state = Sum.inr ⟨position, next⟩) :
    M.stutterStep handler state = next <$> handler position := by
  simp [stutterStep, hview]

/-! ## Reachability along the iteration -/

variable [Monad m] [LawfulMonad m] {allows : ∀ position, q.B position → Prop}

/-- Let `handler` not distinguish continuations that agree on the allowed answers. Then one step
from a state reachable by allowed answers lands in a state reachable by allowed answers: the step
factors through the subtype of reachable states. -/
theorem exists_stutterStep_eq_val_map (M : DynComputation.{uB} q α β) (handler : Handler m q)
    (hallows : ∀ position {γ : Type uB} (f g : q.B position → m γ),
      (∀ direction, allows position direction → f direction = g direction) →
        handler position >>= f = handler position >>= g)
    {source state : M.State} (hreach : M.ReachableUnder allows source state) :
    ∃ y : m {target // M.ReachableUnder allows source target},
      M.stutterStep handler state = Subtype.val <$> y := by
  classical
  cases hview : M.view state with
  | inl value => exact ⟨pure ⟨state, hreach⟩, by rw [M.stutterStep_return handler hview, map_pure]⟩
  | inr query =>
      rcases query with ⟨position, next⟩
      refine ⟨(fun direction => if hdirection : allows position direction then
        ⟨next direction, hreach.tail hview direction hdirection⟩ else ⟨state, hreach⟩) <$>
          handler position, ?_⟩
      rw [M.stutterStep_query handler hview, ← comp_map, map_eq_bind_pure_comp,
        map_eq_bind_pure_comp]
      exact hallows position _ _ fun direction hdirection => by simp [hdirection]

/-- Let `handler` not distinguish continuations that agree on the allowed answers. Then every
result of `n` steps from a state reachable by allowed answers is reachable by allowed answers: the
iteration factors through the subtype of reachable states. -/
theorem exists_iterateM_stutterStep_eq_val_map (M : DynComputation.{uB} q α β)
    (handler : Handler m q)
    (hallows : ∀ position {γ : Type uB} (f g : q.B position → m γ),
      (∀ direction, allows position direction → f direction = g direction) →
        handler position >>= f = handler position >>= g)
    (n : ℕ) {source state : M.State} (hreach : M.ReachableUnder allows source state) :
    ∃ y : m {target // M.ReachableUnder allows source target},
      Nat.iterateM n (M.stutterStep handler) state = Subtype.val <$> y :=
  Nat.exists_iterateM_eq_val_map
    (fun _ hstate => M.exists_stutterStep_eq_val_map handler hallows hstate) n hreach

end Step

/-! ## Iteration gives the handled program -/

section Handled

variable {q : PFunctor.{uA, uB}} {α : Type uα} {β : Type uB} {m : Type uB → Type v}
  [Monad m] [LawfulMonad m] {allows : ∀ position, q.B position → Prop}

/-- Iterating `stutterStep` gives the handled program. Let `state` be a state whose behavior is
`program` and that returns within `k ≤ n` visible queries along every branch of allowed answers.
Let `handler` not distinguish continuations that agree on the allowed answers. Then `n` steps
from `state`, read off by `result?`, give `program` handled by `handler` with its result wrapped
in `some`. -/
theorem map_some_liftM_eq_iterateM_of_behavior_eq (M : DynComputation.{uB} q α β)
    (handler : Handler m q)
    (hallows : ∀ position {γ : Type uB} (f g : q.B position → m γ),
      (∀ direction, allows position direction → f direction = g direction) →
        handler position >>= f = handler position >>= g)
    {k n : ℕ} (hkn : k ≤ n) {state : M.State} {program : FreeM q β}
    (hsem : M.toDynSystem.behavior state = FreeM.toResumption program)
    (hres : M.ResolvesInUnder allows k state) :
    some <$> program.liftM handler =
      M.result? <$> Nat.iterateM n (M.stutterStep handler) state := by
  induction n generalizing k state program with
  | zero =>
      cases program with
      | pure value =>
          have hview := M.view_eq_inl_of_behavior_eq_toResumption_pure hsem
          simp [M.result?_return hview]
      | liftBind position next =>
          obtain ⟨successor, hview, -⟩ :=
            M.exists_view_eq_inr_of_behavior_eq_toResumption_liftBind hsem
          obtain rfl : k = 0 := Nat.le_zero.mp hkn
          exact absurd hres (M.not_resolvesInUnder_query_zero allows state position successor hview)
  | succ n ih =>
      cases program with
      | pure value =>
          have hview := M.view_eq_inl_of_behavior_eq_toResumption_pure hsem
          rw [Nat.iterateM_succ', M.stutterStep_return handler hview, pure_bind]
          exact ih (Nat.zero_le n) hsem (M.resolvesInUnder_return allows 0 state value hview)
      | liftBind position next =>
          obtain ⟨successor, hview, hnext⟩ :=
            M.exists_view_eq_inr_of_behavior_eq_toResumption_liftBind hsem
          cases k with
          | zero =>
              exact absurd hres
                (M.not_resolvesInUnder_query_zero allows state position successor hview)
          | succ k =>
              rw [M.resolvesInUnder_query_succ_iff allows k state position successor hview]
                at hres
              rw [Nat.iterateM_succ', M.stutterStep_query handler hview, bind_map_left, map_bind]
              simp only [FreeM.liftM, map_bind]
              exact hallows position _ _ fun direction hdirection =>
                ih (Nat.le_of_succ_le_succ hkn) (hnext direction) (hres direction hdirection)

/-- Iterating `stutterStep` from an initial state gives the handled program. Let `M` implement
`program`, return within `k ≤ n` visible queries from the initial state of `input` along every
branch of allowed answers, and let `handler` not distinguish continuations that agree on the
allowed answers. Then `n` steps from that state, read off by `result?`, give `program input`
handled by `handler` with its result wrapped in `some`. -/
theorem Implements.map_some_liftM_eq_iterateM {M : DynComputation.{uB} q α β}
    {program : α → FreeM q β} (h : M.Implements program) (handler : Handler m q)
    (hallows : ∀ position {γ : Type uB} (f g : q.B position → m γ),
      (∀ direction, allows position direction → f direction = g direction) →
        handler position >>= f = handler position >>= g)
    {k n : ℕ} (hkn : k ≤ n) {input : α} (hres : M.ResolvesInUnder allows k (M.init input)) :
    some <$> (program input).liftM handler =
      M.result? <$> Nat.iterateM n (M.stutterStep handler) (M.init input) :=
  M.map_some_liftM_eq_iterateM_of_behavior_eq handler hallows hkn (h input) hres

end Handled

end DynSystem.DynComputation

end PFunctor
