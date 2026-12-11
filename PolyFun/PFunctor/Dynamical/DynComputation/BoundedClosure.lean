/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Dynamical.DynComputation.Bounded

/-!
# Allowed runs along constructions

`ResolvesInUnder` and `ReachableUnder` (in `PolyFun/PFunctor/Dynamical/DynComputation/Bounded.lean`)
follow only the answers that an answer relation allows. This file states how they behave along the
constructions of `DynComputation`:

* Replacing the initialization, mapping the results and retaining the input keep the queries and
  their continuations, so resolution and reachability carry over exactly. A state of the
  input-retaining machine also keeps its carried input.
* Relabelling along a lens carries them over, given a contract that pulls every allowed answer back
  to an allowed answer of the source.
* A single call resolves in one query, and reaches only its input and the results at allowed
  answers.
* Take a state map from one machine to another that commutes with the views. A state whose view
  is the view of a source state, mapped along it, resolves as that source state does. It reaches
  only itself and the images of the states that the source state reaches. The injections into
  case analysis on the input, and the injection of the second phase into a sequential
  composition, are such maps.
* Case analysis on the input runs one of the two machines, from the state that it starts in.
* A sequential composition runs the first machine, then the second from a value that the first
  returns at a reachable state. It resolves within the sum of the two budgets, and reaches the
  states of the first machine and those of the second from such a value.

## Main statements

* `PFunctor.DynSystem.DynComputation.resolvesInUnder_setInit_iff`,
  `PFunctor.DynSystem.DynComputation.reachableUnder_setInit_iff`,
  `PFunctor.DynSystem.DynComputation.resolvesInUnder_mapResult_iff`,
  `PFunctor.DynSystem.DynComputation.reachableUnder_mapResult_iff`: replacing the initialization and
  mapping the results keep resolution and reachability.
* `PFunctor.DynSystem.DynComputation.resolvesInUnder_withInput_iff`,
  `PFunctor.DynSystem.DynComputation.reachableUnder_withInput_iff`: retaining the input keeps
  resolution and reachability, and never changes the carried input.
* `PFunctor.DynSystem.DynComputation.ResolvesInUnder.wrap`,
  `PFunctor.DynSystem.DynComputation.ReachableUnder.of_wrap`: relabelling along a lens keeps
  resolution and reachability, given a contract on the allowed answers.
* `PFunctor.DynSystem.DynComputation.resolvesInUnder_call`,
  `PFunctor.DynSystem.DynComputation.eq_inl_or_exists_of_reachableUnder_call`: a single call
  resolves in one query, and reaches only its input and the results at allowed answers.
* `PFunctor.DynSystem.DynComputation.resolvesInUnder_iff_of_view_eq_map`,
  `PFunctor.DynSystem.DynComputation.eq_or_exists_of_reachableUnder_of_view_eq_map`: resolution
  and reachability along a state map that commutes with the views.
* `PFunctor.DynSystem.DynComputation.resolvesInUnder_sumElim_inl_iff`,
  `PFunctor.DynSystem.DynComputation.resolvesInUnder_sumElim_inr_iff`,
  `PFunctor.DynSystem.DynComputation.exists_of_reachableUnder_sumElim_inl`,
  `PFunctor.DynSystem.DynComputation.exists_of_reachableUnder_sumElim_inr`: case analysis on the
  input resolves and reaches as the machine that runs.
* `PFunctor.DynSystem.DynComputation.ResolvesInUnder.seqComp_inl`: a sequential composition
  resolves within the sum of the two budgets.
* `PFunctor.DynSystem.DynComputation.exists_or_exists_of_reachableUnder_seqComp_inl`,
  `PFunctor.DynSystem.DynComputation.exists_of_reachableUnder_seqComp_inr`: the states that a
  sequential composition reaches.
-/

@[expose] public section

universe u v uA uB uA₂ uB₂ uα uβ uγ uδ

namespace PFunctor

namespace DynSystem.DynComputation

/- The resolution lemmas for `seqComp` below rewrite through its views, and Lean compares the
types of assigned metavariables at implicit transparency. `implicit_reducible` unfolds `seqComp`
there and leaves simp and instance resolution alone, as in `DynComputation/Bounded.lean`. -/
attribute [local implicit_reducible] DynComputation.seqComp

variable {p : PFunctor.{uA, uB}} {α : Type uα} {β : Type uβ}

/-! ## Initialization and results -/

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

/-- Replacing only the initialization leaves reachability by allowed answers unchanged. -/
theorem reachableUnder_setInit_iff (M : DynComputation.{u} p α β)
    (allows : ∀ position, p.B position → Prop) {γ : Type uγ} (init : γ → M.State)
    (source target : M.State) :
    (M.setInit init).ReachableUnder allows source target ↔
      M.ReachableUnder allows source target := by
  constructor
  · revert source target
    suffices ∀ source target : (M.setInit init).State,
        (M.setInit init).ReachableUnder allows source target →
          M.ReachableUnder allows source target from this
    intro source target h
    induction h with
    | refl => exact .refl _
    | step hview direction hallows _ ih => exact .step hview direction hallows ih
  · intro h
    induction h with
    | refl => exact .refl _
    | step hview direction hallows _ ih => exact .step hview direction hallows ih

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
theorem reachableUnder_mapResult_iff {γ : Type uγ} {f : β → γ} (M : DynComputation.{u} p α β)
    (allows : ∀ position, p.B position → Prop) (source target : M.State) :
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

/-! ## Retaining the input -/

/-- Retaining the input preserves relation-restricted resolution exactly. -/
theorem resolvesInUnder_withInput_iff (M : DynComputation.{u} p α β)
    (allows : ∀ position, p.B position → Prop) (k : ℕ) (state : M.State × α) :
    M.withInput.ResolvesInUnder allows k state ↔ M.ResolvesInUnder allows k state.1 := by
  induction k generalizing state with
  | zero =>
      rw [resolvesInUnder_zero, resolvesInUnder_zero]
      rcases hview : M.view state.1 with value | ⟨position, next⟩
      · exact iff_of_true ⟨_, view_withInput_of_return M hview⟩ ⟨_, rfl⟩
      · rw [view_withInput_of_query M hview]
        simp
  | succ k ih =>
      rcases hview : M.view state.1 with value | ⟨position, next⟩
      · exact iff_of_true
          (M.withInput.resolvesInUnder_return allows _ state _ (view_withInput_of_return M hview))
          (M.resolvesInUnder_return allows _ _ _ hview)
      · rw [M.withInput.resolvesInUnder_query_succ_iff allows k state position _
            (view_withInput_of_query M hview),
          M.resolvesInUnder_query_succ_iff allows k _ position next hview]
        exact forall_congr' fun direction ↦ imp_congr_right fun _ ↦ ih _

/-- Retaining the input preserves reachability by allowed answers: the first component moves as a
state of `M` does, and the carried input never changes. -/
theorem reachableUnder_withInput_iff (M : DynComputation.{u} p α β)
    (allows : ∀ position, p.B position → Prop) (source target : M.State × α) :
    M.withInput.ReachableUnder allows source target ↔
      M.ReachableUnder allows source.1 target.1 ∧ target.2 = source.2 := by
  constructor
  · revert source target
    suffices ∀ source target : M.withInput.State, M.withInput.ReachableUnder allows source target →
        M.ReachableUnder allows source.1 target.1 ∧ target.2 = source.2 from this
    intro source target h
    induction h with
    | refl => exact ⟨.refl _, rfl⟩
    | step hview direction hallows _ ih =>
        obtain ⟨hM, hnext⟩ := M.view_eq_query_of_withInput_view_eq_query hview
        exact ⟨.step hM direction hallows ih.1, ih.2.trans (hnext direction)⟩
  · obtain ⟨source, input⟩ := source
    obtain ⟨target, input'⟩ := target
    rintro ⟨h, hinput⟩
    dsimp only at h hinput
    subst hinput
    induction h with
    | refl => exact .refl _
    | step hview direction hallows _ ih =>
        exact .step (view_withInput_of_query M (state := (_, input')) hview) direction hallows ih

/-! ## Interface transport -/

section Wrap

variable {q : PFunctor.{uA₂, uB₂}}

/-- Interface transport carries relation-restricted resolution along a contract: every allowed
answer to a relabelled query pulls back to an allowed answer to the source query. -/
theorem ResolvesInUnder.wrap {M : DynComputation.{u} p α β} {lens : Lens p q}
    {allowsP : ∀ position, p.B position → Prop} {allowsQ : ∀ position, q.B position → Prop}
    (contract : ∀ position direction, allowsQ (lens.toFunA position) direction →
      allowsP position (lens.toFunB position direction))
    {k : ℕ} {state : M.State} (h : M.ResolvesInUnder allowsP k state) :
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
        exact fun direction hallows ↦ ih (h _ (contract _ _ hallows))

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

end Wrap

/-! ## A single call -/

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

/-! ## Machines that follow another machine's views -/

section ViewMap

variable {δ : Type uδ} {M : DynComputation.{u} p α β} {N : DynComputation.{v} p δ β}
  {allows : ∀ position, p.B position → Prop}

/-- A state of `N` whose view is that of a state of `M`, mapped along a state map that commutes
with the views, resolves as that state of `M` does. -/
theorem resolvesInUnder_iff_of_view_eq_map (f : M.State → N.State)
    (hf : ∀ state, N.view (f state) = Sum.map id (p.map f) (M.view state)) {k : ℕ} {x : N.State}
    {state : M.State} (hx : N.view x = Sum.map id (p.map f) (M.view state)) :
    N.ResolvesInUnder allows k x ↔ M.ResolvesInUnder allows k state := by
  induction k generalizing x state with
  | zero =>
      rw [resolvesInUnder_zero, resolvesInUnder_zero, hx]
      rcases M.view state with value | ⟨position, next⟩ <;> simp
  | succ k ih =>
      rcases hview : M.view state with value | ⟨position, next⟩
      · rw [hview] at hx
        exact iff_of_true (N.resolvesInUnder_return allows _ x value hx)
          (M.resolvesInUnder_return allows _ state value hview)
      · rw [hview] at hx
        rw [N.resolvesInUnder_query_succ_iff allows k x position
            (fun direction ↦ f (next direction)) hx,
          M.resolvesInUnder_query_succ_iff allows k state position next hview]
        exact forall_congr' fun direction ↦ imp_congr_right fun _ ↦ ih (hf (next direction))

/-- A state of `N` whose view is that of a state of `M`, mapped along a state map that commutes
with the views, reaches only itself and the images of the states that the state of `M` reaches. -/
theorem eq_or_exists_of_reachableUnder_of_view_eq_map (f : M.State → N.State)
    (hf : ∀ state, N.view (f state) = Sum.map id (p.map f) (M.view state)) {x target : N.State}
    {state : M.State} (hx : N.view x = Sum.map id (p.map f) (M.view state))
    (h : N.ReachableUnder allows x target) :
    target = x ∨ ∃ reached, M.ReachableUnder allows state reached ∧ target = f reached := by
  induction h generalizing state with
  | refl => exact .inl rfl
  | @step source _ position next hview direction hallows _ ih =>
      rcases hstate : M.view state with value | ⟨position', next'⟩ <;>
        rw [hstate, hview] at hx
      · cases hx
      · obtain ⟨rfl, hnext⟩ := Sigma.mk.inj (Sum.inr.inj hx)
        cases eq_of_heq hnext
        refine .inr ?_
        rcases ih (hf (next' direction)) with rfl | ⟨reached, hreach, rfl⟩
        · exact ⟨next' direction, .step hstate direction hallows (.refl _), rfl⟩
        · exact ⟨reached, .step hstate direction hallows hreach, rfl⟩

end ViewMap

/-! ## Case analysis on the input -/

section SumElim

variable {γ : Type uγ} {M₁ : DynComputation.{u} p α β} {M₂ : DynComputation.{v} p γ β}
  {allows : ∀ position, p.B position → Prop}

/-- From a left state, case analysis on the input resolves as the first machine does. -/
theorem resolvesInUnder_sumElim_inl_iff (k : ℕ) (state : M₁.State) :
    (M₁.sumElim M₂).ResolvesInUnder allows k (Sum.inl state) ↔
      M₁.ResolvesInUnder allows k state :=
  resolvesInUnder_iff_of_view_eq_map Sum.inl (view_sumElim_inl M₁ M₂) (view_sumElim_inl M₁ M₂ _)

/-- From a right state, case analysis on the input resolves as the second machine does. -/
theorem resolvesInUnder_sumElim_inr_iff (k : ℕ) (state : M₂.State) :
    (M₁.sumElim M₂).ResolvesInUnder allows k (Sum.inr state) ↔
      M₂.ResolvesInUnder allows k state :=
  resolvesInUnder_iff_of_view_eq_map Sum.inr (view_sumElim_inr M₁ M₂) (view_sumElim_inr M₁ M₂ _)

/-- From a left state, case analysis on the input reaches only the left states of the first
machine's reachable states. -/
theorem exists_of_reachableUnder_sumElim_inl {state : M₁.State} {target : M₁.State ⊕ M₂.State}
    (h : (M₁.sumElim M₂).ReachableUnder allows (Sum.inl state) target) :
    ∃ reached, M₁.ReachableUnder allows state reached ∧ target = Sum.inl reached := by
  rcases eq_or_exists_of_reachableUnder_of_view_eq_map Sum.inl (view_sumElim_inl M₁ M₂)
    (view_sumElim_inl M₁ M₂ state) h with rfl | hreached
  · exact ⟨state, .refl _, rfl⟩
  · exact hreached

/-- From a right state, case analysis on the input reaches only the right states of the second
machine's reachable states. -/
theorem exists_of_reachableUnder_sumElim_inr {state : M₂.State} {target : M₁.State ⊕ M₂.State}
    (h : (M₁.sumElim M₂).ReachableUnder allows (Sum.inr state) target) :
    ∃ reached, M₂.ReachableUnder allows state reached ∧ target = Sum.inr reached := by
  rcases eq_or_exists_of_reachableUnder_of_view_eq_map Sum.inr (view_sumElim_inr M₁ M₂)
    (view_sumElim_inr M₁ M₂ state) h with rfl | hreached
  · exact ⟨state, .refl _, rfl⟩
  · exact hreached

end SumElim

/-! ## Sequential composition -/

section SeqComp

variable {γ : Type uγ} {M₁ : DynComputation.{u} p α β} {M₂ : DynComputation.{v} p β γ}
  {allows : ∀ position, p.B position → Prop}

/-- From a right state, a sequential composition resolves as the second machine does. -/
theorem resolvesInUnder_seqComp_inr_iff (k : ℕ) (state : M₂.State) :
    (M₁.seqComp M₂).ResolvesInUnder allows k (Sum.inr state) ↔
      M₂.ResolvesInUnder allows k state :=
  resolvesInUnder_iff_of_view_eq_map Sum.inr (seqComp_view_inr M₁ M₂) (seqComp_view_inr M₁ M₂ _)

/-- At a left state whose first machine has returned `value`, a sequential composition resolves as
the second machine does from its initial state at `value`. -/
theorem resolvesInUnder_seqComp_inl_of_return_iff {k : ℕ} {state : M₁.State} {value : β}
    (hview : M₁.view state = Sum.inl value) :
    (M₁.seqComp M₂).ResolvesInUnder allows k (Sum.inl state) ↔
      M₂.ResolvesInUnder allows k (M₂.init value) :=
  resolvesInUnder_iff_of_view_eq_map (N := M₁.seqComp M₂) Sum.inr (seqComp_view_inr M₁ M₂)
    (seqComp_view_inl_of_return M₁ M₂ hview)

@[deprecated (since := "2026-12-05")]
alias resolvesInUnder_seqComp_inl_of_view_eq_inl := resolvesInUnder_seqComp_inl_of_return_iff

/-- A sequential composition returns within `k₁ + k₂` queries along allowed answers from a left
state, when the first machine returns within `k₁` from that state, and the second returns within
`k₂` from its initial state at every value that the first returns at a reachable state. -/
theorem ResolvesInUnder.seqComp_inl {k₁ k₂ : ℕ} {state : M₁.State}
    (h₁ : M₁.ResolvesInUnder allows k₁ state)
    (h₂ : ∀ reached value, M₁.ReachableUnder allows state reached →
      M₁.view reached = Sum.inl value → M₂.ResolvesInUnder allows k₂ (M₂.init value)) :
    (M₁.seqComp M₂).ResolvesInUnder allows (k₁ + k₂) (Sum.inl state) := by
  induction k₁ generalizing state with
  | zero =>
      obtain ⟨value, hview⟩ := (M₁.resolvesInUnder_zero allows state).mp h₁
      rw [Nat.zero_add, resolvesInUnder_seqComp_inl_of_return_iff hview]
      exact h₂ state value (.refl _) hview
  | succ k₁ ih =>
      rcases hview : M₁.view state with value | ⟨position, next⟩
      · rw [resolvesInUnder_seqComp_inl_of_return_iff hview]
        exact (h₂ state value (.refl _) hview).mono (Nat.le_add_left _ _)
      · rw [M₁.resolvesInUnder_query_succ_iff allows k₁ state position next hview] at h₁
        rw [Nat.add_right_comm, (M₁.seqComp M₂).resolvesInUnder_query_succ_iff allows _
          (Sum.inl state) position (fun direction ↦ Sum.inl (next direction))
          (by rw [seqComp_view_inl, hview]; rfl)]
        exact fun direction hallows ↦ ih (h₁ direction hallows) fun reached value hreach hreturn ↦
          h₂ reached value (.step hview direction hallows hreach) hreturn

/-- From a right state, a sequential composition reaches only the right states of the second
machine's reachable states. -/
theorem exists_of_reachableUnder_seqComp_inr {state : M₂.State} {target : M₁.State ⊕ M₂.State}
    (h : (M₁.seqComp M₂).ReachableUnder allows (Sum.inr state) target) :
    ∃ reached, M₂.ReachableUnder allows state reached ∧ target = Sum.inr reached := by
  rcases eq_or_exists_of_reachableUnder_of_view_eq_map Sum.inr (seqComp_view_inr M₁ M₂)
    (seqComp_view_inr M₁ M₂ state) h with rfl | hreached
  · exact ⟨state, .refl _, rfl⟩
  · exact hreached

/-- From a left state, a sequential composition reaches the left states of the first machine's
reachable states, and the right states of the states that the second machine reaches from its
initial state at a value that the first returns at a reachable state. -/
theorem exists_or_exists_of_reachableUnder_seqComp_inl {state : M₁.State}
    {target : M₁.State ⊕ M₂.State}
    (h : (M₁.seqComp M₂).ReachableUnder allows (Sum.inl state) target) :
    (∃ reached, M₁.ReachableUnder allows state reached ∧ target = Sum.inl reached) ∨
      ∃ reached value reached₂, M₁.ReachableUnder allows state reached ∧
        M₁.view reached = Sum.inl value ∧ M₂.ReachableUnder allows (M₂.init value) reached₂ ∧
          target = Sum.inr reached₂ := by
  suffices ∀ source target : (M₁.seqComp M₂).State,
      (M₁.seqComp M₂).ReachableUnder allows source target → ∀ state, source = Sum.inl state →
        (∃ reached, M₁.ReachableUnder allows state reached ∧ target = Sum.inl reached) ∨
          ∃ reached value reached₂, M₁.ReachableUnder allows state reached ∧
            M₁.view reached = Sum.inl value ∧ M₂.ReachableUnder allows (M₂.init value) reached₂ ∧
              target = Sum.inr reached₂ from this _ _ h state rfl
  intro source target h
  induction h with
  | refl => rintro state rfl; exact .inl ⟨state, .refl _, rfl⟩
  | @step source _ position next hview direction hallows hreach ih =>
      rintro state rfl
      rcases hstate : M₁.view state with value | ⟨position₁, next₁⟩
      · rcases eq_or_exists_of_reachableUnder_of_view_eq_map (N := M₁.seqComp M₂) Sum.inr
          (seqComp_view_inr M₁ M₂) (seqComp_view_inl_of_return M₁ M₂ hstate)
          (.step hview direction hallows hreach) with
          rfl | ⟨reached₂, hreach₂, rfl⟩
        · exact .inl ⟨state, .refl _, rfl⟩
        · exact .inr ⟨state, value, reached₂, .refl _, hstate, hreach₂, rfl⟩
      · rw [seqComp_view_inl, hstate] at hview
        obtain ⟨rfl, hnext⟩ := Sigma.mk.inj (Sum.inr.inj hview)
        cases eq_of_heq hnext
        rcases ih (next₁ direction) rfl with ⟨reached, hreached, rfl⟩ |
          ⟨reached, value, reached₂, hreached, hreturn, hreach₂, rfl⟩
        · exact .inl ⟨reached, .step hstate direction hallows hreached, rfl⟩
        · exact .inr ⟨reached, value, reached₂, .step hstate direction hallows hreached, hreturn,
            hreach₂, rfl⟩

end SeqComp

end DynSystem.DynComputation

end PFunctor
