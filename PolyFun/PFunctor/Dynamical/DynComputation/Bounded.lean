/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.Dynamical.DynComputation
public import PolyFun.PFunctor.Resumption.Truncate
public import PolyFun.PFunctor.Handler
public import PolyFun.PFunctor.Handler.Free

/-!
# Bounded execution of returning dynamical computations

This file runs a `DynComputation` for a bounded number of queries. `DynComputation.unroll k`
turns the computation into a free program of depth at most `k` that returns `some value` when
the computation returns and `none` when the fuel runs out at a query. A returning state uses no
fuel, and each visible query uses exactly one unit. The unrolled program is the canonical
truncation of the computation's `Resumption` semantics (`unroll_eq_truncate`). Facts about the
executable runs therefore transfer to the semantics.

A state satisfies `ResolvesIn k state` when its bounded execution never reaches a query with
zero fuel. A query with no possible answers satisfies the predicate as long as fuel remains.
`ImplementsWithin program k` says that the `k`-query run from every input is the program
`program input` with its results wrapped in `some`. Equivalently, the computation implements
`program` and resolves within `k` queries from every initial state. `runWith` interprets a
bounded run through a monadic handler.

`ResolvesInUnder` and `ReachableUnder` follow only the answers that an answer relation allows.
Suppose a machine implements a program and returns within `k` queries along the allowed answers.
Then its `k`-query run through a handler is the handled program, provided the handler does not
distinguish continuations that agree on those answers (`Handler.CongrUnder`). This is
`Implements.runWithInput_eq`.

## Main definitions

* `PFunctor.DynSystem.DynComputation.unroll`: the bounded free program from a state.
* `PFunctor.DynSystem.DynComputation.run`: the bounded free program from an input's initial state.
* `PFunctor.DynSystem.DynComputation.ResolvesIn`: absence of a fuel cutoff from a state.
* `PFunctor.DynSystem.DynComputation.ResolvesInUnder`: every answer branch allowed by a
  relation has at most `k` visible queries. A pending query at positive budget satisfies this
  predicate vacuously if the relation allows no answer.
* `PFunctor.DynSystem.DynComputation.ReachableUnder`: the states reachable by allowed answers.
* `PFunctor.DynSystem.DynComputation.ImplementsWithin`: implementation within the query budget
  `k`.
* `PFunctor.DynSystem.DynComputation.runWith`: interpret a bounded run from a state through
  a handler `Handler m q`.
* `PFunctor.DynSystem.DynComputation.runWithInput`: interpret a bounded run from an input's
  initial state.

## Main statements

* `PFunctor.DynSystem.DynComputation.unroll_eq_truncate`: unrolling is resumption truncation.
* `PFunctor.DynSystem.DynComputation.resolvesIn_iff_exists_unroll_eq_map_some`: a state resolves
  within `k` exactly when its `k`-query unrolling has no `none` leaf.
* `PFunctor.DynSystem.DynComputation.implementsWithin_iff_implements_and_resolvesIn`: bounded
  implementation is implementation plus resolution within `k` from every initial state.
* `PFunctor.DynSystem.DynComputation.ImplementsWithin.seqComp`: bounded implementations compose
  sequentially. The composite implements the bind of the programs within the sum of the budgets.
* `PFunctor.DynSystem.DynComputation.Implements.runWithInput_eq`: if a machine implements
  `program` and returns within `k` queries along the allowed answers, its `k`-query run through a
  handler that satisfies `Handler.CongrUnder` for those answers is the handled program.
* `PFunctor.DynSystem.DynComputation.runWith_query_succ_stateT`: with positive fuel at a query
  state, run the `StateT σ m` handler on that query. Continue with one less unit of fuel from
  the state determined by the answer and with the updated handler state.
* `PFunctor.DynSystem.DynComputation.resolvesInUnder_wrap`,
  `PFunctor.DynSystem.DynComputation.ReachableUnder.of_wrap`: relabelling along a lens keeps
  resolution and reachability, given a contract that pulls every allowed answer back to an
  allowed answer of the source.
* `PFunctor.DynSystem.DynComputation.resolvesInUnder_call`,
  `PFunctor.DynSystem.DynComputation.eq_inl_or_exists_of_reachableUnder_call`: a single call
  resolves in one query, and reaches only its input and the results at allowed answers.

## Implementation notes

The forward implication of `resolvesIn_iff_exists_unroll_eq_map_some` uses `Classical.choice`.
The proof extracts a residual program from each answer branch and assembles those programs into
one `FreeM` continuation. The recursive execution and resource proofs introduce no choice.
The semantic comparison `unroll_eq_truncate` inherits `Classical.choice` from the M-type and
resumption constructions.
-/

@[expose] public section

universe u v uA uB uA₂ uB₂ uα uβ uγ

namespace PFunctor

namespace DynSystem.DynComputation

/- Lean 4.33 compares assigned metavariable types at implicit transparency;
the unrolling equations below rewrite through `seqComp` there.
`implicit_reducible` (unlike `reducible`) leaves simp validation and instance
resolution untouched, and needs no `allowUnsafeReducibility`. -/
attribute [local implicit_reducible] DynComputation.seqComp

variable {p : PFunctor.{uA, uB}} {α : Type uα} {β : Type uβ}

/-! ## Executable bounded unrolling -/

/-- Unroll a returning computation for at most `k` visible queries. Terminal
readout is free; zero fuel cuts an unresolved query off with `none`. -/
def unroll (M : DynComputation.{u} p α β) : ℕ → M.State → FreeM p (Option β)
  | 0, state => match M.view state with
    | Sum.inl value => FreeM.pure (some value)
    | Sum.inr _ => FreeM.pure none
  | k + 1, state => match M.view state with
    | Sum.inl value => FreeM.pure (some value)
    | Sum.inr ⟨position, next⟩ =>
        FreeM.liftBind position fun direction => M.unroll k (next direction)

theorem unroll_zero (M : DynComputation.{u} p α β) (state : M.State) :
    M.unroll 0 state = match M.view state with
      | Sum.inl value => FreeM.pure (some value)
      | Sum.inr _ => FreeM.pure none := rfl

theorem unroll_succ (M : DynComputation.{u} p α β) (k : ℕ) (state : M.State) :
    M.unroll (k + 1) state = match M.view state with
      | Sum.inl value => FreeM.pure (some value)
      | Sum.inr ⟨position, next⟩ =>
          FreeM.liftBind position fun direction => M.unroll k (next direction) := rfl

@[simp] theorem unroll_return (M : DynComputation.{u} p α β)
    (k : ℕ) (state : M.State) (value : β) (hview : M.view state = Sum.inl value) :
    M.unroll k state = FreeM.pure (some value) := by
  cases k with
  | zero => rw [unroll_zero, hview]
  | succ k => rw [unroll_succ, hview]

theorem unroll_query_zero (M : DynComputation.{u} p α β)
    (state : M.State) (position : p.A) (next : p.B position → M.State)
    (hview : M.view state = Sum.inr ⟨position, next⟩) :
    M.unroll 0 state = FreeM.pure none := by
  rw [unroll_zero, hview]

theorem unroll_query_succ (M : DynComputation.{u} p α β)
    (k : ℕ) (state : M.State) (position : p.A)
    (next : p.B position → M.State)
    (hview : M.view state = Sum.inr ⟨position, next⟩) :
    M.unroll (k + 1) state =
      FreeM.liftBind position fun direction => M.unroll k (next direction) := by
  rw [unroll_succ, hview]

/-- Executable unrolling is exactly canonical truncation of the computation's
coinductive behavior from the same hidden state. -/
theorem unroll_eq_truncate (M : DynComputation.{u} p α β)
    (k : ℕ) (state : M.State) :
    M.unroll k state =
      Resumption.truncate k (M.toDynSystem.behavior state) := by
  induction k generalizing state with
  | zero =>
      rw [unroll_zero, Resumption.truncate_zero, dest_behavior_view]
      cases hview : M.view state with
      | inl value => rfl
      | inr query => rfl
  | succ k ih =>
      rw [unroll_succ, Resumption.truncate_succ, dest_behavior_view]
      cases hview : M.view state with
      | inl value => rfl
      | inr query =>
          rcases query with ⟨position, next⟩
          apply congrArg (FreeM.liftBind position)
          funext direction
          exact ih (next direction)

/-- Fuelled unrolling commutes with interface transport along a lens. -/
theorem unroll_wrap {q : PFunctor.{uA₂, uB₂}} (M : DynComputation.{u} p α β)
    (lens : Lens p q) (k : ℕ) (state : M.State) :
    (M.wrap lens).unroll k state = FreeM.mapLens lens (M.unroll k state) := by
  induction k generalizing state with
  | zero =>
      cases hview : M.view state with
      | inl value =>
          simp_all
      | inr query =>
          obtain ⟨position, next⟩ := query
          rw [M.unroll_query_zero state position next hview,
            (M.wrap lens).unroll_query_zero state (lens.toFunA position)
              (fun direction => next (lens.toFunB position direction)) (by simp [hview])]
          exact (FreeM.mapLens_pure lens none).symm
  | succ k ih =>
      cases hview : M.view state with
      | inl value =>
          simp_all
      | inr query =>
          obtain ⟨position, next⟩ := query
          rw [M.unroll_query_succ k state position next hview,
            (M.wrap lens).unroll_query_succ k state (lens.toFunA position)
              (fun direction => next (lens.toFunB position direction)) (by simp [hview])]
          rw [FreeM.mapLens_liftBind]
          exact congrArg (FreeM.liftBind (lens.toFunA position))
            (funext fun direction => ih (next (lens.toFunB position direction)))

/-- Run a bounded computation from its input-selected initial state. -/
def run (M : DynComputation.{u} p α β) (k : ℕ) (input : α) :
    FreeM p (Option β) :=
  M.unroll k (M.init input)

theorem run_eq_truncate (M : DynComputation.{u} p α β)
    (k : ℕ) (input : α) :
    M.run k input = Resumption.truncate k (M.denote input) :=
  M.unroll_eq_truncate k (M.init input)

@[simp] theorem run_ofFn (f : α → β) (k : ℕ) (input : α) :
    (ofFn (p := p) f).run k input = FreeM.pure (some (f input)) := by
  apply unroll_return
  exact view_init_ofFn f input

/-- Every executable unrolling has total roll bound equal to its fuel. -/
theorem isTotalRollBound_unroll (M : DynComputation.{u} p α β)
    (k : ℕ) (state : M.State) :
    (M.unroll k state).IsTotalRollBound k := by
  rw [unroll_eq_truncate]
  exact Resumption.isTotalRollBound_truncate k (M.toDynSystem.behavior state)

/-! ## Transport of bounded unrolling

Bounded unrolling commutes with each of the three reindexings of a returning
computation: replacing the initialization leaves it untouched, mapping the
returned value maps the optional result, and interface transport along a lens
transports the resulting syntax along the same lens.

The `setInit` and `mapResult` proofs are fuel inductions rather than definitional
equalities, because `unroll` is defined by cases on the computation's one-step
view and so does not reduce until that view is exposed. Interface transport uses
the public `unroll_wrap` law above.
-/

/-- Replacing the initialization map leaves bounded unrolling from a hidden state
unchanged: the two computations share `toMachine`, hence share their views. -/
theorem unroll_setInit {γ : Type uγ} (M : DynComputation.{u} p α β)
    (g : γ → M.State) (k : ℕ) (state : M.State) :
    (M.setInit g).unroll k state = M.unroll k state := by
  rw [(M.setInit g).unroll_eq_truncate, M.unroll_eq_truncate, setInit_behavior]

theorem run_setInit {γ : Type uγ} (M : DynComputation.{u} p α β)
    (g : γ → M.State) (k : ℕ) (input : γ) :
    (M.setInit g).run k input = M.unroll k (g input) :=
  M.unroll_setInit g k (g input)

/-- Mapping returned values maps the optional result of a bounded unrolling. -/
@[simp] theorem unroll_mapResult {γ : Type uγ} (M : DynComputation.{u} p α β)
    (f : β → γ) (k : ℕ) (state : M.State) :
    (M.mapResult f).unroll k state =
      FreeM.map (Option.map f) (M.unroll k state) := by
  induction k generalizing state with
  | zero =>
      cases hview : M.view state with
      | inl value =>
          simp_all
      | inr query =>
          obtain ⟨position, next⟩ := query
          rw [M.unroll_query_zero state position next hview,
            (M.mapResult f).unroll_query_zero state position next (by simp [hview])]
          simpa only [Option.map_none, FreeM.pure_eq_pure] using
            (FreeM.map_pure (P := p) (Option.map f) none).symm
  | succ k ih =>
      cases hview : M.view state with
      | inl value =>
          rw [M.unroll_return (k + 1) state value hview,
            (M.mapResult f).unroll_return (k + 1) state (f value) (by simp [hview])]
          exact (FreeM.map_pure (Option.map f) (some value)).symm
      | inr query =>
          rcases query with ⟨position, next⟩
          rw [M.unroll_query_succ k state position next hview,
            (M.mapResult f).unroll_query_succ k state position next (by simp [hview])]
          simp_all

@[simp] theorem run_mapResult {γ : Type uγ} (M : DynComputation.{u} p α β)
    (f : β → γ) (k : ℕ) (input : α) :
    (M.mapResult f).run k input = FreeM.map (Option.map f) (M.run k input) :=
  M.unroll_mapResult f k (M.init input)

/-- Running after interface transport is the transported original run. -/
@[simp] theorem run_wrap {q : PFunctor.{uA₂, uB₂}} (M : DynComputation.{u} p α β)
    (lens : Lens p q) (k : ℕ) (input : α) :
    (M.wrap lens).run k input = (M.run k input).mapLens lens :=
  M.unroll_wrap lens k (M.init input)

/-! ## Resolution within a uniform query budget -/

/-- Starting from `state` with budget `k`, every reachable query has fuel left.
Each visible query needs one unit of fuel, even if its answer type is empty. -/
def ResolvesIn (M : DynComputation.{u} p α β) : ℕ → M.State → Prop
  | 0, state => match M.view state with
    | Sum.inl _ => True
    | Sum.inr _ => False
  | k + 1, state => match M.view state with
    | Sum.inl _ => True
    | Sum.inr ⟨_, next⟩ => ∀ direction, M.ResolvesIn k (next direction)

theorem resolvesIn_zero (M : DynComputation.{u} p α β) (state : M.State) :
    M.ResolvesIn 0 state ↔ ∃ value, M.view state = Sum.inl value := by
  cases hview : M.view state <;> simp [ResolvesIn, hview]

@[simp] theorem resolvesIn_return (M : DynComputation.{u} p α β)
    (k : ℕ) (state : M.State) (value : β) (hview : M.view state = Sum.inl value) :
    M.ResolvesIn k state := by
  cases k <;> simp [ResolvesIn, hview]

theorem not_resolvesIn_query_zero (M : DynComputation.{u} p α β)
    (state : M.State) (position : p.A) (next : p.B position → M.State)
    (hview : M.view state = Sum.inr ⟨position, next⟩) :
    ¬ M.ResolvesIn 0 state := by
  simp [ResolvesIn, hview]

theorem resolvesIn_query_succ_iff (M : DynComputation.{u} p α β)
    (k : ℕ) (state : M.State) (position : p.A)
    (next : p.B position → M.State)
    (hview : M.view state = Sum.inr ⟨position, next⟩) :
    M.ResolvesIn (k + 1) state ↔
      ∀ direction, M.ResolvesIn k (next direction) := by
  simp [ResolvesIn, hview]

/-- Resolution is monotone in the available query budget. -/
theorem ResolvesIn.mono {M : DynComputation.{u} p α β}
    {j k : ℕ} {state : M.State} (h : M.ResolvesIn j state) (hjk : j ≤ k) :
    M.ResolvesIn k state := by
  induction j generalizing k state with
  | zero =>
      obtain ⟨value, hview⟩ := (M.resolvesIn_zero state).mp h
      exact M.resolvesIn_return k state value hview
  | succ j ih =>
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      cases hview : M.view state with
      | inl value => exact M.resolvesIn_return _ state value hview
      | inr query =>
          rcases query with ⟨position, next⟩
          rw [M.resolvesIn_query_succ_iff j state position next hview] at h
          rw [M.resolvesIn_query_succ_iff k state position next hview]
          exact fun direction => ih (h direction) (by omega)

/-! ## Resolution under an answer relation -/

/-- Every answer branch allowed by `allows` returns within `k` visible queries.

This is the contract-relative analogue of `DynComputation.ResolvesIn`. Disallowed typed answers
remain part of the underlying interface syntax, but they are not quantified over by this bound. -/
def ResolvesInUnder (M : DynComputation.{u} p α β)
    (allows : ∀ position, p.B position → Prop) : ℕ → M.State → Prop
  | 0, state => match M.view state with
    | Sum.inl _ => True
    | Sum.inr _ => False
  | k + 1, state => match M.view state with
    | Sum.inl _ => True
    | Sum.inr ⟨position, next⟩ =>
        ∀ direction, allows position direction → M.ResolvesInUnder allows k (next direction)

/-- At budget zero, relation-restricted resolution is exactly immediate return. -/
theorem resolvesInUnder_zero (M : DynComputation.{u} p α β)
    (allows : ∀ position, p.B position → Prop) (state : M.State) :
    M.ResolvesInUnder allows 0 state ↔ ∃ value, M.view state = Sum.inl value := by
  cases hview : M.view state <;> simp [ResolvesInUnder, hview]

/-- A returning state resolves under every answer relation and every budget. -/
@[simp] theorem resolvesInUnder_return (M : DynComputation.{u} p α β)
    (allows : ∀ position, p.B position → Prop) (k : ℕ) (state : M.State) (value : β)
    (hview : M.view state = Sum.inl value) : M.ResolvesInUnder allows k state := by
  cases k <;> simp [ResolvesInUnder, hview]

/-- A query cannot resolve with zero remaining queries, even under a restrictive relation. -/
theorem not_resolvesInUnder_query_zero (M : DynComputation.{u} p α β)
    (allows : ∀ position, p.B position → Prop) (state : M.State) (position : p.A)
    (next : p.B position → M.State) (hview : M.view state = Sum.inr ⟨position, next⟩) :
    ¬M.ResolvesInUnder allows 0 state := by
  simp [ResolvesInUnder, hview]

/-- Unfold relation-restricted resolution at a querying state. -/
theorem resolvesInUnder_query_succ_iff (M : DynComputation.{u} p α β)
    (allows : ∀ position, p.B position → Prop) (k : ℕ) (state : M.State)
    (position : p.A) (next : p.B position → M.State)
    (hview : M.view state = Sum.inr ⟨position, next⟩) :
    M.ResolvesInUnder allows (k + 1) state ↔
      ∀ direction, allows position direction →
        M.ResolvesInUnder allows k (next direction) := by
  simp [ResolvesInUnder, hview]

/-- Relation-restricted resolution is monotone in the available query budget. -/
theorem ResolvesInUnder.mono {M : DynComputation.{u} p α β}
    {allows : ∀ position, p.B position → Prop} {j k : ℕ} {state : M.State}
    (h : M.ResolvesInUnder allows j state) (hjk : j ≤ k) :
    M.ResolvesInUnder allows k state := by
  induction j generalizing k state with
  | zero =>
      obtain ⟨value, hview⟩ := (M.resolvesInUnder_zero allows state).mp h
      exact M.resolvesInUnder_return allows k state value hview
  | succ j ih =>
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      cases hview : M.view state with
      | inl value => exact M.resolvesInUnder_return allows _ state value hview
      | inr query =>
          rcases query with ⟨position, next⟩
          rw [M.resolvesInUnder_query_succ_iff allows j state position next hview] at h
          rw [M.resolvesInUnder_query_succ_iff allows k state position next hview]
          exact fun direction hAllows ↦ ih (h direction hAllows) (by omega)

/-- Restricting the set of admitted answers preserves relation-restricted resolution. -/
theorem ResolvesInUnder.antitone {M : DynComputation.{u} p α β}
    {allows allows' : ∀ position, p.B position → Prop}
    (hAllows : ∀ position direction, allows' position direction → allows position direction)
    {k : ℕ} {state : M.State} (h : M.ResolvesInUnder allows k state) :
    M.ResolvesInUnder allows' k state := by
  induction k generalizing state with
  | zero => simpa [ResolvesInUnder] using h
  | succ k ih =>
      cases hview : M.view state with
      | inl value => exact M.resolvesInUnder_return allows' _ state value hview
      | inr query =>
          rcases query with ⟨position, next⟩
          rw [M.resolvesInUnder_query_succ_iff allows k state position next hview] at h
          rw [M.resolvesInUnder_query_succ_iff allows' k state position next hview]
          exact fun direction hAllows' ↦
            ih (h direction (hAllows position direction hAllows'))

/-- Allowing every typed answer recovers ordinary branchwise resolution. -/
theorem resolvesInUnder_all_iff (M : DynComputation.{u} p α β)
    (k : ℕ) (state : M.State) :
    M.ResolvesInUnder (fun _ _ ↦ True) k state ↔ M.ResolvesIn k state := by
  induction k generalizing state with
  | zero =>
      cases hview : M.view state <;> rfl
  | succ k ih =>
      cases hview : M.view state with
      | inl value => simp [ResolvesInUnder, ResolvesIn, hview]
      | inr query =>
          rcases query with ⟨position, next⟩
          simp only [ResolvesInUnder, ResolvesIn, hview, true_implies]
          exact forall_congr' fun direction ↦ ih (next direction)

/-- Ordinary branchwise resolution implies resolution under any answer relation: restricting the
allowed answers only weakens the universal quantification. -/
theorem resolvesInUnder_of_resolvesIn (M : DynComputation.{u} p α β)
    (allows : ∀ position, p.B position → Prop) :
    ∀ (k : ℕ) (state : M.State), M.ResolvesIn k state → M.ResolvesInUnder allows k state := by
  intro k
  induction k with
  | zero =>
      intro state h
      rw [resolvesInUnder_zero]
      cases hview : M.view state with
      | inl value => exact ⟨value, rfl⟩
      | inr query => simp [ResolvesIn, hview] at h
  | succ k ih =>
      intro state h
      cases hview : M.view state with
      | inl value => simp [ResolvesInUnder, hview]
      | inr query =>
          rcases query with ⟨position, next⟩
          simp only [ResolvesInUnder, hview]
          intro direction _
          have h' := h
          simp only [ResolvesIn, hview] at h'
          exact ih _ (h' direction)

/-! ## States reachable by allowed answers -/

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

section ReachableUnder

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

/-- A returning state reaches only itself: it exposes no query to answer. -/
theorem ReachableUnder.eq_of_view_eq_inl {source target : M.State} {value : β}
    (h : M.ReachableUnder allows source target) (hview : M.view source = Sum.inl value) :
    target = source := by
  cases h with
  | refl => rfl
  | step hview' => rw [hview] at hview'; cases hview'

end ReachableUnder

/-! ## Resolution and reachability along constructions -/

/-- Replacing only a computation's initialization leaves relation-restricted resolution from an
already selected state unchanged. -/
theorem resolvesInUnder_setInit_iff (M : DynComputation.{u} p α β)
    (allows : ∀ position, p.B position → Prop) {γ : Type uγ} (init : γ → M.State) (k : ℕ)
    (state : M.State) :
    (M.setInit init).ResolvesInUnder allows k state ↔ M.ResolvesInUnder allows k state := by
  induction k generalizing state with
  | zero => simp [resolvesInUnder_zero]
  | succ k ih =>
    rcases hview : M.view state with value | ⟨position, next⟩ <;>
      simp [ResolvesInUnder, hview, ih]

/-- Mapping returned values preserves relation-restricted resolution exactly.

The equivalence holds at each budget `k` separately, so it rewrites in either direction without a
monotonicity step; `resolvesInUnder_setInit_iff` is the analogue for initialization replacement. -/
theorem resolvesInUnder_mapResult_iff {γ : Type uγ} {f : β → γ} (M : DynComputation.{u} p α β)
    (allows : ∀ position, p.B position → Prop) (k : ℕ) (state : M.State) :
    (M.mapResult f).ResolvesInUnder allows k state ↔ M.ResolvesInUnder allows k state := by
  induction k generalizing state <;>
    rcases hview : M.view state with value | ⟨position, next⟩ <;> simp [ResolvesInUnder, *]

/-- Mapping returned values preserves reachability by allowed answers exactly: the queries and
their continuations are unchanged. -/
theorem reachableUnder_mapResult_iff {γ : Type uγ} (f : β → γ) {M : DynComputation.{u} p α β}
    {allows : ∀ position, p.B position → Prop} {source target : M.State} :
    (M.mapResult f).ReachableUnder allows source target ↔
      M.ReachableUnder allows source target := by
  constructor
  · revert source target
    suffices ∀ source target : (M.mapResult f).State,
        (M.mapResult f).ReachableUnder allows source target →
          M.ReachableUnder allows source target from this
    intro source target h
    induction h with
    | refl => exact .refl _
    | @step source _ position next hview direction hallows _ ih =>
        refine .step (next := next) ?_ direction hallows ih
        rw [mapResult_view] at hview
        rcases hsource : M.view source with value | query <;> rw [hsource] at hview
        · cases hview
        · exact congrArg Sum.inr (Sum.inr.inj hview)
  · intro h
    induction h with
    | refl => exact .refl _
    | step hview direction hallows _ ih =>
        exact .step (by rw [mapResult_view, hview]) direction hallows ih

variable {q : PFunctor.{uA₂, uB₂}}

/-- Interface transport carries relation-restricted resolution along a contract: every allowed
answer to a relabelled query pulls back to an allowed answer to the source query. -/
theorem resolvesInUnder_wrap (M : DynComputation.{u} p α β) (lens : Lens p q)
    {allowsP : ∀ position, p.B position → Prop} {allowsQ : ∀ position, q.B position → Prop}
    (contract : ∀ position direction, allowsQ (lens.toFunA position) direction →
      allowsP position (lens.toFunB position direction))
    (k : ℕ) (state : M.State) (h : M.ResolvesInUnder allowsP k state) :
    (M.wrap lens).ResolvesInUnder allowsQ k state := by
  induction k generalizing state with
  | zero =>
      obtain ⟨value, hview⟩ := (M.resolvesInUnder_zero allowsP state).mp h
      exact (M.wrap lens).resolvesInUnder_return allowsQ 0 state value
        (by rw [wrap_view, hview])
  | succ k ih =>
      rcases hview : M.view state with value | ⟨position, next⟩
      · exact (M.wrap lens).resolvesInUnder_return allowsQ _ state value
          (by rw [wrap_view, hview])
      · rw [M.resolvesInUnder_query_succ_iff allowsP k state position next hview] at h
        rw [(M.wrap lens).resolvesInUnder_query_succ_iff allowsQ k state _ _
          (by rw [wrap_view, hview])]
        exact fun direction hallows ↦ ih _ (h _ (contract _ _ hallows))

/-- A state reachable on the relabelled machine by allowed answers is reachable on the source
machine, along the pulled-back answers, which the contract allows. -/
theorem ReachableUnder.of_wrap {M : DynComputation.{u} p α β} {lens : Lens p q}
    {allowsP : ∀ position, p.B position → Prop} {allowsQ : ∀ position, q.B position → Prop}
    (contract : ∀ position direction, allowsQ (lens.toFunA position) direction →
      allowsP position (lens.toFunB position direction))
    {source target : M.State} (h : (M.wrap lens).ReachableUnder allowsQ source target) :
    M.ReachableUnder allowsP source target := by
  revert source target
  suffices ∀ source target : (M.wrap lens).State,
      (M.wrap lens).ReachableUnder allowsQ source target →
        M.ReachableUnder allowsP source target from this
  intro source target h
  induction h with
  | refl => exact .refl _
  | @step source _ position next hview direction hallows _ ih =>
      rw [wrap_view] at hview
      rcases hsource : M.view source with value | ⟨source_position, source_next⟩ <;>
        rw [hsource] at hview
      · cases hview
      · obtain ⟨rfl, hnext⟩ := Sigma.mk.inj (Sum.inr.inj hview)
        cases eq_of_heq hnext
        exact .step hsource _ (contract _ _ hallows) ih

/-- The call machine returns within one round from the state before its call. -/
theorem resolvesInUnder_call (query : α → p.A) (answer : (input : α) → p.B (query input) → β)
    (allows : ∀ position, p.B position → Prop) (input : α) :
    (call query answer).ResolvesInUnder allows 1 (Sum.inl input) := by
  rw [(call query answer).resolvesInUnder_query_succ_iff allows 0 _ _ _
    (view_call_inl query answer input)]
  exact fun direction _ ↦ (call query answer).resolvesInUnder_return allows 0 _ _
    (view_call_inr query answer _)

/-- From the state before its call, the call machine reaches only that state and the results at
the allowed answers. -/
theorem eq_inl_or_exists_of_reachableUnder_call {query : α → p.A}
    {answer : (input : α) → p.B (query input) → β} {allows : ∀ position, p.B position → Prop}
    {input : α} {target : α ⊕ β}
    (h : (call query answer).ReachableUnder allows (Sum.inl input) target) :
    target = Sum.inl input ∨
      ∃ direction, allows (query input) direction ∧ target = Sum.inr (answer input direction) := by
  suffices ∀ source target : (call query answer).State,
      (call query answer).ReachableUnder allows source target → source = Sum.inl input →
        target = Sum.inl input ∨
          ∃ direction, allows (query input) direction ∧
            target = Sum.inr (answer input direction) from this _ _ h rfl
  intro source target h hsource
  cases h with
  | refl => exact .inl hsource
  | step hview direction hallows hreach =>
      subst hsource
      rw [view_call_inl] at hview
      obtain ⟨rfl, hnext⟩ := Sigma.mk.inj (Sum.inr.inj hview)
      cases eq_of_heq hnext
      exact .inr ⟨direction, hallows, hreach.eq_of_view_eq_inl (view_call_inr query answer _)⟩

/-! ## Closed deterministic trajectories -/

/-- Advance a returning computation over the closed interface `y` by one
query. A returned state explicitly stutters: it has no query continuation to
follow, so this total state function leaves it unchanged. -/
def closedStutterStep (M : DynComputation.{u} y.{uA, uB} α β)
    (state : M.State) : M.State :=
  match M.view state with
  | Sum.inl _ => state
  | Sum.inr ⟨_, next⟩ => next PUnit.unit

@[simp] theorem closedStutterStep_return
    (M : DynComputation.{u} y.{uA, uB} α β) (state : M.State)
    (value : β) (hview : M.view state = Sum.inl value) :
    M.closedStutterStep state = state := by
  simp [closedStutterStep, hview]

theorem closedStutterStep_query
    (M : DynComputation.{u} y.{uA, uB} α β) (state : M.State)
    (position : y.{uA, uB}.A) (next : y.{uA, uB}.B position → M.State)
    (hview : M.view state = Sum.inr ⟨position, next⟩) :
    M.closedStutterStep state = next PUnit.unit := by
  simp [closedStutterStep, hview]

/-- The closed deterministic trajectory obtained by iterating
`closedStutterStep`. It follows the unique direction at query states and
remains at the first returned state. -/
def closedStutterIterate (M : DynComputation.{u} y.{uA, uB} α β)
    (state : M.State) (n : ℕ) : M.State :=
  M.closedStutterStep^[n] state

@[simp] theorem closedStutterIterate_zero
    (M : DynComputation.{u} y.{uA, uB} α β) (state : M.State) :
    M.closedStutterIterate state 0 = state := rfl

theorem closedStutterIterate_succ
    (M : DynComputation.{u} y.{uA, uB} α β) (state : M.State) (n : ℕ) :
    M.closedStutterIterate state (n + 1) =
      M.closedStutterIterate (M.closedStutterStep state) n := rfl

/-- A closed deterministic computation resolves within `k` queries exactly
when its stuttering trajectory reaches a returned state among its first `k`
steps. The trajectory stutters only after return; those later witnesses do not
represent additional queries. -/
theorem resolvesIn_iff_exists_le_closedStutterIterate_return
    (M : DynComputation.{u} y.{uA, uB} α β) (k : ℕ) (state : M.State) :
    M.ResolvesIn k state ↔
      ∃ j ≤ k, ∃ value, M.view (M.closedStutterIterate state j) = Sum.inl value := by
  induction k generalizing state with
  | zero =>
      rw [M.resolvesIn_zero state]
      simp only [Nat.le_zero, exists_eq_left, closedStutterIterate_zero]
  | succ k ih =>
      cases hview : M.view state with
      | inl value =>
          constructor
          · intro _
            exact ⟨0, by omega, value, by simpa using hview⟩
          · intro _
            exact M.resolvesIn_return (k + 1) state value hview
      | inr query =>
          rcases query with ⟨position, next⟩
          rw [M.resolvesIn_query_succ_iff k state position next hview]
          constructor
          · intro hnext
            obtain ⟨j, hj, value, hreturn⟩ := (ih (next PUnit.unit)).mp (hnext PUnit.unit)
            exact ⟨j + 1, by omega, value, by
              rw [M.closedStutterIterate_succ state j,
                M.closedStutterStep_query state position next hview]
              exact hreturn⟩
          · rintro ⟨j, hj, value, hreturn⟩ direction
            have hdirection : direction = PUnit.unit := Subsingleton.elim _ _
            subst direction
            apply (ih (next PUnit.unit)).mpr
            cases j with
            | zero => simp [hview] at hreturn
            | succ j =>
                exact ⟨j, by omega, value, by
                  simpa only [closedStutterIterate_succ,
                    M.closedStutterStep_query state position next hview] using hreturn⟩

/-- A closed deterministic computation eventually resolves exactly when its
stuttering trajectory reaches a returned state. -/
theorem exists_resolvesIn_iff_exists_closedStutterIterate_return
    (M : DynComputation.{u} y.{uA, uB} α β) (state : M.State) :
    (∃ k, M.ResolvesIn k state) ↔
      ∃ j value, M.view (M.closedStutterIterate state j) = Sum.inl value := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨j, _, value, hreturn⟩ :=
      (M.resolvesIn_iff_exists_le_closedStutterIterate_return k state).mp hk
    exact ⟨j, value, hreturn⟩
  · rintro ⟨j, value, hreturn⟩
    exact ⟨j, (M.resolvesIn_iff_exists_le_closedStutterIterate_return j state).mpr
      ⟨j, le_rfl, value, hreturn⟩⟩

/-- A `some`-mapped unrolling has no unresolved leaf. This direction is fully
constructive. -/
theorem resolvesIn_of_unroll_eq_map_some {M : DynComputation.{u} p α β} :
    ∀ {k : ℕ} {state : M.State} {program : FreeM p β},
      M.unroll k state = FreeM.map some program → M.ResolvesIn k state
  | 0, state, program, h => by
      cases hview : M.view state with
      | inl value => exact M.resolvesIn_return 0 state value hview
      | inr query =>
          rw [unroll_query_zero M state query.1 query.2 hview] at h
          cases program with
          | pure value => cases h
          | liftBind position next => cases h
  | k + 1, state, program, h => by
      cases hview : M.view state with
      | inl value => exact M.resolvesIn_return (k + 1) state value hview
      | inr query =>
          rcases query with ⟨position, next⟩
          rw [unroll_query_succ M k state position next hview] at h
          cases program with
          | pure value => simp at h
          | liftBind source children =>
              obtain ⟨hposition, hchildren⟩ :=
                (FreeM.liftBind_inj position source
                  (fun direction => M.unroll k (next direction))
                  (fun direction => FreeM.map some (children direction))).mp h
              subst source
              rw [M.resolvesIn_query_succ_iff k state position next hview]
              exact fun direction =>
                resolvesIn_of_unroll_eq_map_some (congrFun hchildren direction)

/-- A resolution proof supplies a bounded-depth value tree whose leaves are all
successful. Classical choice is isolated here to assemble the dependent
family of recursively obtained child trees. -/
theorem unroll_eq_map_some_of_resolvesIn {M : DynComputation.{u} p α β} :
    ∀ {k : ℕ} {state : M.State}, M.ResolvesIn k state →
      ∃ program : FreeM p β, M.unroll k state = FreeM.map some program
  | 0, state, h => by
      obtain ⟨value, hview⟩ := (M.resolvesIn_zero state).mp h
      exact ⟨FreeM.pure value, by rw [unroll_return M 0 state value hview]; rfl⟩
  | k + 1, state, h => by
      cases hview : M.view state with
      | inl value =>
          exact ⟨FreeM.pure value, by simp_all⟩
      | inr query =>
          rcases query with ⟨position, next⟩
          have hnext : ∀ direction, M.ResolvesIn k (next direction) :=
            (M.resolvesIn_query_succ_iff k state position next hview).mp h
          classical
          choose program hprogram using fun direction =>
            unroll_eq_map_some_of_resolvesIn (hnext direction)
          exact ⟨FreeM.liftBind position program, by
            rw [unroll_query_succ M k state position next hview]
            exact congrArg (FreeM.liftBind position) (funext hprogram)⟩

/-- Resolution within `k` is exactly absence of `none` leaves in the
`k`-query unrolling. -/
theorem resolvesIn_iff_exists_unroll_eq_map_some
    {M : DynComputation.{u} p α β} {k : ℕ} {state : M.State} :
    M.ResolvesIn k state ↔
      ∃ program : FreeM p β, M.unroll k state = FreeM.map some program :=
  ⟨unroll_eq_map_some_of_resolvesIn, fun ⟨_, h⟩ =>
    resolvesIn_of_unroll_eq_map_some h⟩

/-- State-level fixed-program characterization of bounded execution. -/
theorem unroll_eq_map_some_iff (M : DynComputation.{u} p α β)
    (k : ℕ) (state : M.State) (program : FreeM p β) :
    M.unroll k state = FreeM.map some program ↔
      M.toDynSystem.behavior state = FreeM.toResumption program ∧
        program.IsTotalRollBound k := by
  rw [M.unroll_eq_truncate]
  exact Resumption.truncate_eq_map_some_iff k
    (M.toDynSystem.behavior state) program

/-- Internal leaf check used to keep the fixed-program resolution API
constructive without exporting a generic leaf predicate. -/
private def NoCutoff (program : FreeM p (Option β)) : Prop :=
  match program with
  | .pure result => (result.isSome : Prop)
  | .liftBind _ next => ∀ direction, NoCutoff (next direction)

private theorem noCutoff_pure (result : Option β) :
    NoCutoff (FreeM.pure (P := p) result) ↔ (result.isSome : Prop) :=
  Iff.rfl

private theorem noCutoff_liftBind (position : p.A)
    (next : p.B position → FreeM p (Option β)) :
    NoCutoff (FreeM.liftBind position next) ↔
      ∀ direction, NoCutoff (next direction) :=
  Iff.rfl

private theorem noCutoff_unroll_iff (M : DynComputation.{u} p α β)
    (k : ℕ) (state : M.State) :
    NoCutoff (M.unroll k state) ↔ M.ResolvesIn k state := by
  induction k generalizing state with
  | zero =>
      cases hview : M.view state with
      | inl value =>
          rw [M.unroll_return 0 state value hview, noCutoff_pure]
          simp [ResolvesIn, hview]
      | inr query =>
          rcases query with ⟨position, next⟩
          rw [M.unroll_query_zero state position next hview, noCutoff_pure]
          simp [ResolvesIn, hview]
  | succ k ih =>
      cases hview : M.view state with
      | inl value =>
          rw [M.unroll_return (k + 1) state value hview, noCutoff_pure]
          simp [ResolvesIn, hview]
      | inr query =>
          rcases query with ⟨position, next⟩
          rw [M.unroll_query_succ k state position next hview,
            noCutoff_liftBind,
            M.resolvesIn_query_succ_iff k state position next hview]
          exact forall_congr' fun direction => ih (next direction)

private theorem noCutoff_truncate_toResumption_iff
    (program : FreeM p β) (k : ℕ) :
    NoCutoff (Resumption.truncate k (FreeM.toResumption program)) ↔
      program.IsTotalRollBound k := by
  induction program using FreeM.induction generalizing k with
  | pure value =>
      rw [FreeM.toResumption_pure, Resumption.truncate_pure, noCutoff_pure]
      simp
  | lift_bind position next ih =>
      cases k with
      | zero =>
          rw [Resumption.truncate_zero, FreeM.dest_toResumption_lift_bind,
            FreeM.isTotalRollBound_lift_bind_iff]
          rw [noCutoff_pure]
          simp
      | succ k =>
          rw [Resumption.truncate_succ, FreeM.dest_toResumption_lift_bind,
            FreeM.isTotalRollBound_lift_bind_iff]
          simp only [noCutoff_liftBind, Nat.zero_lt_succ,
            Nat.add_sub_cancel, true_and]
          exact forall_congr' fun direction => ih direction k

/-- Under supplied well-founded-program semantics, branchwise resolution is
equivalent to the program's total roll bound. The leaf argument selects no
witnesses, though the semantic resumption bridge retains its inherited M-type
axiom footprint. -/
theorem resolvesIn_iff_isTotalRollBound_of_behavior_eq
    (M : DynComputation.{u} p α β) (k : ℕ) (state : M.State)
    (program : FreeM p β)
    (hsem : M.toDynSystem.behavior state = FreeM.toResumption program) :
    M.ResolvesIn k state ↔ program.IsTotalRollBound k := by
  rw [← M.noCutoff_unroll_iff k state, M.unroll_eq_truncate, hsem]
  exact noCutoff_truncate_toResumption_iff program k

/-- Once execution has resolved, additional fuel leaves the exact unrolling
unchanged. This is constructive and does not choose a global value tree. -/
theorem unroll_eq_of_resolvesIn {M : DynComputation.{u} p α β}
    {j k : ℕ} {state : M.State} (h : M.ResolvesIn j state) (hjk : j ≤ k) :
    M.unroll k state = M.unroll j state := by
  induction j generalizing k state with
  | zero =>
      obtain ⟨value, hview⟩ := (M.resolvesIn_zero state).mp h
      rw [M.unroll_return k state value hview,
        M.unroll_return 0 state value hview]
  | succ j ih =>
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      cases hview : M.view state with
      | inl value =>
          rw [M.unroll_return (k + 1) state value hview,
            M.unroll_return (j + 1) state value hview]
      | inr query =>
          rcases query with ⟨position, next⟩
          rw [M.unroll_query_succ k state position next hview,
            M.unroll_query_succ j state position next hview]
          apply congrArg (FreeM.liftBind position)
          funext direction
          apply ih ((M.resolvesIn_query_succ_iff j state position next hview).mp h direction)
          omega

/-! ## Bounded sequential composition -/

/-- After handoff, bounded execution of the composite is exactly bounded
execution of the second computation. -/
theorem unroll_seqComp_inr {γ : Type uγ}
    (M₁ : DynComputation.{u} p α β) (M₂ : DynComputation.{v} p β γ)
    (k : ℕ) (state₂ : M₂.State) :
    (M₁.seqComp M₂).unroll k (Sum.inr state₂) = M₂.unroll k state₂ := by
  induction k generalizing state₂ with
  | zero =>
      cases hview : M₂.view state₂ with
      | inl result => simp_all
      | inr query =>
          rcases query with ⟨position, next⟩
          have hcomposite : (M₁.seqComp M₂).view (Sum.inr state₂) =
              Sum.inr ⟨position, fun direction => Sum.inr (next direction)⟩ := by
            rw [seqComp_view_inr]
            simp only [seqComp_state]
            rw [hview]
            rfl
          rw [(M₁.seqComp M₂).unroll_query_zero _ position _ hcomposite,
            M₂.unroll_query_zero state₂ position next hview]
  | succ k ih =>
      cases hview : M₂.view state₂ with
      | inl result => simp_all
      | inr query =>
          rcases query with ⟨position, next⟩
          have hcomposite : (M₁.seqComp M₂).view (Sum.inr state₂) =
              Sum.inr ⟨position, fun direction => Sum.inr (next direction)⟩ := by
            rw [seqComp_view_inr]
            simp only [seqComp_state]
            rw [hview]
            rfl
          rw [(M₁.seqComp M₂).unroll_query_succ k _ position _ hcomposite,
            M₂.unroll_query_succ k state₂ position next hview]
          simp_all

/-- If the first phase returns at its current state, the composite immediately
executes the second phase with the same fuel; no query or silent step is added. -/
theorem unroll_seqComp_inl_of_return {γ : Type uγ}
    (M₁ : DynComputation.{u} p α β) (M₂ : DynComputation.{v} p β γ)
    (k : ℕ) (state₁ : M₁.State) (value : β)
    (hview : M₁.view state₁ = Sum.inl value) :
    (M₁.seqComp M₂).unroll k (Sum.inl state₁) =
      M₂.unroll k (M₂.init value) := by
  cases hview₂ : M₂.view (M₂.init value) with
  | inl result => simp_all
  | inr query =>
      rcases query with ⟨position, next⟩
      have hcomposite : (M₁.seqComp M₂).view (Sum.inl state₁) =
          Sum.inr ⟨position, fun direction => Sum.inr (next direction)⟩ := by
        rw [seqComp_view_inl, hview]
        simp only [seqComp_state]
        rw [hview₂]
        rfl
      cases k with
      | zero =>
          rw [(M₁.seqComp M₂).unroll_query_zero _ position _ hcomposite,
            M₂.unroll_query_zero _ position next hview₂]
      | succ k =>
          rw [(M₁.seqComp M₂).unroll_query_succ k _ position _ hcomposite,
            M₂.unroll_query_succ k _ position next hview₂]
          apply congrArg (FreeM.liftBind position)
          funext direction
          exact unroll_seqComp_inr M₁ M₂ k (next direction)

/-- A visible first-phase query consumes one composite fuel unit and keeps the
continuation in the first phase. -/
theorem unroll_seqComp_inl_of_query {γ : Type uγ}
    (M₁ : DynComputation.{u} p α β) (M₂ : DynComputation.{v} p β γ)
    (k : ℕ) (state₁ : M₁.State) (position : p.A)
    (next : p.B position → M₁.State)
    (hview : M₁.view state₁ = Sum.inr ⟨position, next⟩) :
    (M₁.seqComp M₂).unroll (k + 1) (Sum.inl state₁) =
      FreeM.liftBind position fun direction =>
        (M₁.seqComp M₂).unroll k (Sum.inl (next direction)) := by
  have hcomposite : (M₁.seqComp M₂).view (Sum.inl state₁) =
      Sum.inr ⟨position, fun direction => Sum.inl (next direction)⟩ := by
    rw [seqComp_view_inl, hview]
    rfl
  exact (M₁.seqComp M₂).unroll_query_succ k _ position _ hcomposite

/-- Resolution in a handed-off state is exactly resolution in the second
computation. -/
theorem resolvesIn_seqComp_inr_iff {γ : Type uγ}
    (M₁ : DynComputation.{u} p α β) (M₂ : DynComputation.{v} p β γ)
    (k : ℕ) (state₂ : M₂.State) :
    (M₁.seqComp M₂).ResolvesIn k (Sum.inr state₂) ↔
      M₂.ResolvesIn k state₂ := by
  rw [← (M₁.seqComp M₂).noCutoff_unroll_iff,
    ← M₂.noCutoff_unroll_iff, unroll_seqComp_inr]

/-- An immediate first-phase return preserves the second phase's exact
resolution predicate at the same fuel. -/
theorem resolvesIn_seqComp_inl_of_return_iff {γ : Type uγ}
    (M₁ : DynComputation.{u} p α β) (M₂ : DynComputation.{v} p β γ)
    (k : ℕ) (state₁ : M₁.State) (value : β)
    (hview : M₁.view state₁ = Sum.inl value) :
    (M₁.seqComp M₂).ResolvesIn k (Sum.inl state₁) ↔
      M₂.ResolvesIn k (M₂.init value) := by
  rw [← (M₁.seqComp M₂).noCutoff_unroll_iff,
    ← M₂.noCutoff_unroll_iff,
    unroll_seqComp_inl_of_return M₁ M₂ k state₁ value hview]

/-- Second-phase resolution remains valid after the composite has handed off. -/
theorem ResolvesIn.seqComp_inr {γ : Type uγ}
    {M₁ : DynComputation.{u} p α β} {M₂ : DynComputation.{v} p β γ}
    {k : ℕ} {state₂ : M₂.State} (h : M₂.ResolvesIn k state₂) :
    (M₁.seqComp M₂).ResolvesIn k (Sum.inr state₂) :=
  (resolvesIn_seqComp_inr_iff M₁ M₂ k state₂).mpr h

/-- Resolution budgets compose additively from a first-phase state. The proof
handles an immediate first-phase return as a same-observation handoff. -/
theorem ResolvesIn.seqComp_inl {γ : Type uγ}
    {M₁ : DynComputation.{u} p α β} {M₂ : DynComputation.{v} p β γ}
    {k₁ k₂ : ℕ} {state₁ : M₁.State} (h₁ : M₁.ResolvesIn k₁ state₁)
    (h₂ : ∀ value, M₂.ResolvesIn k₂ (M₂.init value)) :
    (M₁.seqComp M₂).ResolvesIn (k₁ + k₂) (Sum.inl state₁) := by
  induction k₁ generalizing state₁ with
  | zero =>
      obtain ⟨value, hview⟩ := (M₁.resolvesIn_zero state₁).mp h₁
      simpa using
        (resolvesIn_seqComp_inl_of_return_iff M₁ M₂ k₂ state₁ value hview).mpr
          (h₂ value)
  | succ k₁ ih =>
      cases hview : M₁.view state₁ with
      | inl value =>
          apply (resolvesIn_seqComp_inl_of_return_iff M₁ M₂
            ((k₁ + 1) + k₂) state₁ value hview).mpr
          exact (h₂ value).mono (by omega)
      | inr query =>
          rcases query with ⟨position, next⟩
          have hnext :=
            (M₁.resolvesIn_query_succ_iff k₁ state₁ position next hview).mp h₁
          have hcomposite : (M₁.seqComp M₂).view (Sum.inl state₁) =
              Sum.inr ⟨position, fun direction => Sum.inl (next direction)⟩ := by
            rw [seqComp_view_inl, hview]
            rfl
          rw [show (k₁ + 1) + k₂ = (k₁ + k₂) + 1 by omega,
            (M₁.seqComp M₂).resolvesIn_query_succ_iff
              (k₁ + k₂) _ position _ hcomposite]
          exact fun direction => ih (hnext direction)

/-- Initial-state resolution budgets compose additively. -/
theorem ResolvesIn.seqComp_init {γ : Type uγ}
    {M₁ : DynComputation.{u} p α β} {M₂ : DynComputation.{v} p β γ}
    {k₁ k₂ : ℕ} {input : α} (h₁ : M₁.ResolvesIn k₁ (M₁.init input))
    (h₂ : ∀ value, M₂.ResolvesIn k₂ (M₂.init value)) :
    (M₁.seqComp M₂).ResolvesIn (k₁ + k₂)
      ((M₁.seqComp M₂).init input) := by
  change (M₁.seqComp M₂).ResolvesIn (k₁ + k₂) (Sum.inl (M₁.init input))
  exact h₁.seqComp_inl h₂

/-- Exact additive syntactic execution law under phase-resolution
certificates. The `none` branch is retained in the syntax but is unreachable
under `h₁`. -/
theorem unroll_seqComp_inl_of_resolvesIn {γ : Type uγ}
    (M₁ : DynComputation.{u} p α β) (M₂ : DynComputation.{v} p β γ)
    (k₂ : ℕ) {k₁ : ℕ} {state₁ : M₁.State}
    (h₁ : M₁.ResolvesIn k₁ state₁)
    (h₂ : ∀ value, M₂.ResolvesIn k₂ (M₂.init value)) :
    (M₁.seqComp M₂).unroll (k₁ + k₂) (Sum.inl state₁) =
      FreeM.bind (M₁.unroll k₁ state₁) fun result => match result with
        | none => FreeM.pure none
        | some value => M₂.unroll k₂ (M₂.init value) := by
  induction k₁ generalizing state₁ with
  | zero =>
      obtain ⟨value, hview⟩ := (M₁.resolvesIn_zero state₁).mp h₁
      simp only [Nat.zero_add]
      rw [unroll_seqComp_inl_of_return M₁ M₂ k₂ state₁ value hview,
        M₁.unroll_return 0 state₁ value hview]
      rfl
  | succ k₁ ih =>
      cases hview : M₁.view state₁ with
      | inl value =>
          rw [unroll_seqComp_inl_of_return M₁ M₂ ((k₁ + 1) + k₂)
              state₁ value hview,
            M₁.unroll_return (k₁ + 1) state₁ value hview]
          change M₂.unroll ((k₁ + 1) + k₂) (M₂.init value) =
            M₂.unroll k₂ (M₂.init value)
          exact M₂.unroll_eq_of_resolvesIn (h₂ value) (by omega)
      | inr query =>
          rcases query with ⟨position, next⟩
          have hnext :=
            (M₁.resolvesIn_query_succ_iff k₁ state₁ position next hview).mp h₁
          rw [show (k₁ + 1) + k₂ = (k₁ + k₂) + 1 by omega,
            unroll_seqComp_inl_of_query M₁ M₂ (k₁ + k₂) state₁ position next hview,
            M₁.unroll_query_succ k₁ state₁ position next hview]
          change FreeM.liftBind position _ = FreeM.liftBind position _
          apply congrArg (FreeM.liftBind position)
          funext direction
          exact ih (hnext direction)

/-- Input-level specialization of additive bounded sequential execution. -/
theorem run_seqComp {γ : Type uγ}
    (M₁ : DynComputation.{u} p α β) (M₂ : DynComputation.{v} p β γ)
    (k₁ k₂ : ℕ) (input : α) (h₁ : M₁.ResolvesIn k₁ (M₁.init input))
    (h₂ : ∀ value, M₂.ResolvesIn k₂ (M₂.init value)) :
    (M₁.seqComp M₂).run (k₁ + k₂) input =
      FreeM.bind (M₁.run k₁ input) fun result => match result with
        | none => FreeM.pure none
        | some value => M₂.run k₂ value :=
  unroll_seqComp_inl_of_resolvesIn M₁ M₂ k₂ h₁ h₂

/-! ## Bounded implementation -/

/-- A computation implements `program` within the uniform query budget `k`. -/
def ImplementsWithin (M : DynComputation.{u} p α β)
    (program : α → FreeM p β) (k : ℕ) : Prop :=
  ∀ input, M.run k input = FreeM.map some (program input)

/-- Exact semantic-and-resource characterization of bounded implementation. -/
theorem implementsWithin_iff_implements_and_bound
    (M : DynComputation.{u} p α β) (program : α → FreeM p β) (k : ℕ) :
    M.ImplementsWithin program k ↔
      M.Implements program ∧ ∀ input, (program input).IsTotalRollBound k := by
  constructor
  · intro h
    constructor
    · intro input
      exact ((Resumption.truncate_eq_map_some_iff k
        (M.denote input) (program input)).mp (by
          rw [← M.run_eq_truncate k input]
          exact h input)).1
    · intro input
      exact ((Resumption.truncate_eq_map_some_iff k
        (M.denote input) (program input)).mp (by
          rw [← M.run_eq_truncate k input]
          exact h input)).2
  · rintro ⟨himplements, hbound⟩ input
    rw [M.run_eq_truncate, himplements input]
    exact Resumption.truncate_toResumption_eq_map_some (hbound input)

/-- Bounded implementation is equivalently qualitative implementation plus
branchwise resolution of every initial state. No branch witnesses are selected;
the qualitative semantic equality retains the inherited resumption footprint. -/
theorem implementsWithin_iff_implements_and_resolvesIn
    (M : DynComputation.{u} p α β) (program : α → FreeM p β) (k : ℕ) :
    M.ImplementsWithin program k ↔
      M.Implements program ∧ ∀ input, M.ResolvesIn k (M.init input) := by
  rw [implementsWithin_iff_implements_and_bound]
  apply and_congr_right
  intro himplements
  exact forall_congr' fun input =>
    (M.resolvesIn_iff_isTotalRollBound_of_behavior_eq k (M.init input)
      (program input) (himplements input)).symm

/-- Every bounded implementation supplies its operational resolution
certificate. -/
theorem ImplementsWithin.resolvesIn {M : DynComputation.{u} p α β}
    {program : α → FreeM p β} {k : ℕ} (h : M.ImplementsWithin program k)
    (input : α) : M.ResolvesIn k (M.init input) :=
  ((implementsWithin_iff_implements_and_resolvesIn M program k).mp h).2 input

/-- A bounded implementation remains valid at any larger uniform budget. -/
theorem ImplementsWithin.mono {M : DynComputation.{u} p α β}
    {program : α → FreeM p β} {j k : ℕ} (h : M.ImplementsWithin program j)
    (hjk : j ≤ k) : M.ImplementsWithin program k := by
  rw [implementsWithin_iff_implements_and_bound] at h ⊢
  exact ⟨h.1, fun input => (h.2 input).mono hjk⟩

/-- A synchronized simulation plus a uniform source-program bound proves
bounded implementation. -/
theorem implementsWithin_of_isSimulation (M : DynComputation.{u} p α β)
    (program : α → FreeM p β) (R : M.State → FreeM p β → Prop)
    (simulation : IsSimulation M.toDynSystem (ofFreeM program).toDynSystem R)
    (init_rel : ∀ input, R (M.init input) (program input)) (k : ℕ)
    (hbound : ∀ input, (program input).IsTotalRollBound k) :
    M.ImplementsWithin program k := by
  rw [implementsWithin_iff_implements_and_bound]
  exact ⟨implements_of_isSimulation M program R simulation init_rel, hbound⟩

/-- Bounded implementations compose sequentially with additive budgets. -/
theorem ImplementsWithin.seqComp {γ : Type uγ}
    {M₁ : DynComputation.{u} p α β} {M₂ : DynComputation.{v} p β γ}
    {program₁ : α → FreeM p β} {program₂ : β → FreeM p γ}
    {k₁ k₂ : ℕ} (h₁ : M₁.ImplementsWithin program₁ k₁)
    (h₂ : M₂.ImplementsWithin program₂ k₂) :
    (M₁.seqComp M₂).ImplementsWithin
      (fun input => FreeM.bind (program₁ input) program₂) (k₁ + k₂) := by
  rw [implementsWithin_iff_implements_and_bound] at h₁ h₂ ⊢
  exact ⟨h₁.1.seqComp h₂.1,
    fun input => FreeM.isTotalRollBound_bind (ob := program₂)
      (h₁.2 input) (fun value => h₂.2 value)⟩

/-! ## Monad-parametric bounded runs -/

/-!
`FreeM.liftM` interprets directions and return values in one homogeneous monad
universe. Accordingly this section aligns the interface direction, result, and
handler-value universes; the computation's state and input universes remain
independent. The preceding syntactic and logical API has no such alignment.
-/

section RunWith

variable {q : PFunctor.{uA, uβ}} {m : Type uβ → Type v} [Monad m]

/-- Execute the bounded free program from `state` through `handler` in `m`. A completed
run returns `some` of its value, and a query reached with zero fuel returns `none`. -/
def runWith (M : DynComputation.{u} q α β) (handler : Handler m q)
    (k : ℕ) (state : M.State) : m (Option β) :=
  FreeM.liftM handler (M.unroll k state)

/-- Interpret a bounded execution from the input-selected initial state. -/
def runWithInput (M : DynComputation.{u} q α β) (handler : Handler m q)
    (k : ℕ) (input : α) : m (Option β) :=
  M.runWith handler k (M.init input)

@[simp] theorem runWith_lift (M : DynComputation.{u} q α β)
    (k : ℕ) (state : M.State) :
    M.runWith (Handler.id q) k state = M.unroll k state :=
  FreeM.liftM_lift_eq_self (M.unroll k state)

@[simp] theorem runWithInput_lift (M : DynComputation.{u} q α β)
    (k : ℕ) (input : α) :
    M.runWithInput (Handler.id q) k input = M.run k input :=
  M.runWith_lift k (M.init input)

theorem runWith_return (M : DynComputation.{u} q α β)
    (handler : Handler m q) (k : ℕ) (state : M.State) (value : β)
    (hview : M.view state = Sum.inl value) :
    M.runWith handler k state = pure (some value) := by
  unfold runWith
  simp_all

theorem runWith_query_zero (M : DynComputation.{u} q α β)
    (handler : Handler m q) (state : M.State) (position : q.A)
    (next : q.B position → M.State)
    (hview : M.view state = Sum.inr ⟨position, next⟩) :
    M.runWith handler 0 state = pure none := by
  unfold runWith
  rw [unroll_query_zero M state position next hview]
  rfl

theorem runWith_query_succ (M : DynComputation.{u} q α β)
    (handler : Handler m q) (k : ℕ) (state : M.State)
    (position : q.A) (next : q.B position → M.State)
    (hview : M.view state = Sum.inr ⟨position, next⟩) :
    M.runWith handler (k + 1) state =
      handler position >>= fun direction => M.runWith handler k (next direction) := by
  unfold runWith
  rw [unroll_query_succ M k state position next hview]
  rfl

/-- Once every branch has returned, interpreting with additional fuel gives
the same monadic computation. No monad laws are needed: the syntax is equal
before interpretation. -/
theorem runWith_eq_of_resolvesIn (M : DynComputation.{u} q α β)
    (handler : Handler m q) {j k : ℕ} {state : M.State}
    (h : M.ResolvesIn j state) (hjk : j ≤ k) :
    M.runWith handler k state = M.runWith handler j state := by
  unfold runWith
  rw [M.unroll_eq_of_resolvesIn h hjk]

/-- Reading a bounded implementation through any lawful handler is exactly
the handler interpretation of its well-founded source program, with successful
results wrapped in `some`. -/
theorem ImplementsWithin.runWithInput_eq [LawfulMonad m]
    {M : DynComputation.{u} q α β} {program : α → FreeM q β} {k : ℕ}
    (h : M.ImplementsWithin program k) (handler : Handler m q) (input : α) :
    M.runWithInput handler k input =
      some <$> FreeM.liftM handler (program input) := by
  unfold runWithInput runWith
  have hrun := h input
  change M.unroll k (M.init input) = FreeM.map some (program input) at hrun
  simp_all

/-- Let `state` be a state whose behavior is `program` and that returns within `k` visible
queries along every branch of allowed answers. Let `handler` not distinguish continuations that
agree on the allowed answers. Then the `k`-query run from `state` through `handler` is `program`
handled by `handler`, with its result wrapped in `some`. -/
theorem runWith_eq_map_some_liftM_of_behavior_eq [LawfulMonad m] (M : DynComputation.{u} q α β)
    (handler : Handler m q) {allows : ∀ position, q.B position → Prop}
    (hhandler : handler.CongrUnder allows) {k : ℕ} {state : M.State} {program : FreeM q β}
    (hsem : M.toDynSystem.behavior state = FreeM.toResumption program)
    (hres : M.ResolvesInUnder allows k state) :
    M.runWith handler k state = some <$> program.liftM handler := by
  induction k generalizing state program with
  | zero =>
      cases program with
      | pure value =>
          rw [M.runWith_return handler 0 state value
            (M.view_eq_inl_of_behavior_eq_toResumption_pure hsem)]
          simp
      | liftBind position next =>
          obtain ⟨successor, hview, -⟩ :=
            M.exists_view_eq_inr_of_behavior_eq_toResumption_liftBind hsem
          exact absurd hres (M.not_resolvesInUnder_query_zero allows state position successor hview)
  | succ k ih =>
      cases program with
      | pure value =>
          rw [M.runWith_return handler (k + 1) state value
            (M.view_eq_inl_of_behavior_eq_toResumption_pure hsem)]
          simp
      | liftBind position next =>
          obtain ⟨successor, hview, hnext⟩ :=
            M.exists_view_eq_inr_of_behavior_eq_toResumption_liftBind hsem
          rw [M.resolvesInUnder_query_succ_iff allows k state position successor hview] at hres
          rw [M.runWith_query_succ handler k state position successor hview]
          simp only [FreeM.liftM, map_bind]
          exact hhandler position _ _ fun direction hdirection =>
            ih (hnext direction) (hres direction hdirection)

/-- Let `M` implement `program` and return within `k` visible queries from the initial state of
`input` along every branch of allowed answers. Let `handler` not distinguish continuations that
agree on the allowed answers. Then the `k`-query run from `input` through `handler` is
`program input` handled by `handler`, with its result wrapped in `some`.
`ImplementsWithin.runWithInput_eq` covers the case in which every answer is allowed. -/
theorem Implements.runWithInput_eq [LawfulMonad m] {M : DynComputation.{u} q α β}
    {program : α → FreeM q β} (h : M.Implements program) (handler : Handler m q)
    {allows : ∀ position, q.B position → Prop} (hhandler : handler.CongrUnder allows) {k : ℕ}
    {input : α} (hres : M.ResolvesInUnder allows k (M.init input)) :
    M.runWithInput handler k input = some <$> (program input).liftM handler :=
  M.runWith_eq_map_some_liftM_of_behavior_eq handler hhandler (h input) hres

/-- The free handler exposes bounded implementation without information loss. -/
theorem implementsWithin_iff_runWithInput_lift
    (M : DynComputation.{u} q α β) (program : α → FreeM q β) (k : ℕ) :
    M.ImplementsWithin program k ↔
      ∀ input, M.runWithInput (Handler.id q) k input =
        FreeM.map some (program input) := by
  simp only [ImplementsWithin, runWithInput_lift]

/-- Monad-parametric execution agrees exactly with the second computation
after handoff. -/
theorem runWith_seqComp_inr {δ : Type uβ}
    (M₁ : DynComputation.{u} q α β) (M₂ : DynComputation.{v} q β δ)
    (handler : Handler m q) (k : ℕ) (state₂ : M₂.State) :
    (M₁.seqComp M₂).runWith handler k (Sum.inr state₂) =
      M₂.runWith handler k state₂ := by
  unfold runWith
  rw [unroll_seqComp_inr]

/-- Handler interpretation preserves the exact additive sequential-execution
law under phase-resolution certificates. -/
theorem runWithInput_seqComp [LawfulMonad m] {δ : Type uβ}
    (M₁ : DynComputation.{u} q α β) (M₂ : DynComputation.{v} q β δ)
    (handler : Handler m q) (k₁ k₂ : ℕ) (input : α)
    (h₁ : M₁.ResolvesIn k₁ (M₁.init input))
    (h₂ : ∀ value, M₂.ResolvesIn k₂ (M₂.init value)) :
    (M₁.seqComp M₂).runWithInput handler (k₁ + k₂) input =
      M₁.runWithInput handler k₁ input >>= fun result => match result with
        | none => pure none
        | some value => M₂.runWithInput handler k₂ value := by
  change FreeM.liftM handler ((M₁.seqComp M₂).run (k₁ + k₂) input) =
    FreeM.liftM handler (M₁.run k₁ input) >>= fun result => match result with
      | none => pure none
      | some value => FreeM.liftM handler (M₂.run k₂ value)
  rw [run_seqComp M₁ M₂ k₁ k₂ input h₁ h₂]
  change FreeM.liftM handler
      (M₁.run k₁ input >>= fun result => match result with
        | none => FreeM.pure none
        | some value => M₂.run k₂ value) = _
  rw [FreeM.liftM_bind]
  apply bind_congr
  intro result
  cases result <;> rfl

/-- State-transformer form of the query branch. It executes exactly the query
exposed by `view`; terminal states deliberately have no corresponding `p` step. -/
theorem runWith_query_succ_stateT
    {σ : Type uβ} (M : DynComputation.{u} q α β)
    (handler : Handler (StateT σ m) q) (k : ℕ) (state : M.State)
    (position : q.A) (next : q.B position → M.State)
    (hview : M.view state = Sum.inr ⟨position, next⟩) (handlerState : σ) :
    (M.runWith handler (k + 1) state).run handlerState =
      handler position handlerState >>= fun result =>
        (M.runWith handler k (next result.1)).run result.2 := by
  rw [M.runWith_query_succ handler k state position next hview]
  rfl

end RunWith

end DynSystem.DynComputation

end PFunctor
