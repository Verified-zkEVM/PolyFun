/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Dynamical.DynComputation.Bounded
public import PolyFun.PFunctor.Resumption.Charge
public import PolyFun.PFunctor.Free.Cost.Support

/-!
# Charges on dynamical computations

A dynamical computation `M` steps from a state either to a result or to a call with one successor
state per answer. A *charge* `c : p.A → ω` prices each call by its position. The charge bound
`M.IsChargeBound c B state` says that every finite unrolling `M.unroll k state`, a free program,
stays within the budget `B` under `c`. As for free programs, a call is charged when it is made:
a call whose answer type is empty is still charged.

Every model that presents itself as a dynamical computation inherits this notion together with the
`FreeM` laws: free programs (`ofFreeM`), resumptions (`ofResumption`), and interaction trees with
their silent steps as calls.

## Main definitions

* `PFunctor.DynSystem.DynComputation.IsChargeBound`: every finite unrolling stays within budget.
* `PFunctor.DynSystem.DynComputation.cost`: the supremum of finite unrolling costs in a
  complete lattice.
* `PFunctor.DynSystem.DynComputation.ImplementsWithinCharge`: implementation of a program family
  whose programs all stay within one budget. It is bounded implementation with a charge in place
  of a call count.

## Main statements

* `PFunctor.DynSystem.DynComputation.isChargeBound_iff_behavior`: in a preorder, the bound
  agrees with the resumption bound of the behaviour.
* `PFunctor.DynSystem.DynComputation.Implements.isChargeBound_init_iff`: with canonically ordered
  charges, the bound from each initial state agrees with the implemented program's bound
  (`isChargeBound_ofFreeM_iff` for `ofFreeM`).
* `PFunctor.DynSystem.DynComputation.IsChargeBound.wrap`: a bound for the pulled-back charge
  gives a bound for the target charge on the wrapped machine.
* `PFunctor.DynSystem.DynComputation.isChargeBound_mapResult_iff`: mapping the result preserves
  the bound in both directions.
* `PFunctor.DynSystem.DynComputation.implementsWithin_iff_implementsWithinCharge_one`: a query
  budget is equivalent to a natural-number charge budget with unit charges.
* `PFunctor.DynSystem.DynComputation.Implements.resolvesInUnder_init_iff_costUnder_le`: a machine
  implementing a program returns within `k` queries along the allowed answers exactly when the
  program's unit-charge cost over those answers, `FreeM.costUnder`, is at most `k`.
* `PFunctor.DynSystem.DynComputation.Implements.post_of_reachableUnder`: a machine's returns at
  states reachable along allowed answers satisfy every postcondition of all the allowed returns of
  the program it implements.
* `PFunctor.DynSystem.DynComputation.Implements.mem_of_reachableUnder`: the requests a machine
  exposes at states reachable along allowed answers are requests that the program it implements
  makes along those answers.
-/

@[expose] public section

universe u uA uB uA₂ uB₂ uα uβ uγ w

namespace PFunctor.DynSystem.DynComputation

variable {p : PFunctor.{uA, uB}} {α : Type uα} {β : Type uβ} {γ : Type uγ} {ω : Type w}

/-- Every finite unrolling of `M` from `state` stays within budget `B`, with `spent` already
spent. Each call at a position `a` costs `c a` when it is made: a call whose answer type is
empty is still charged (`FreeM.IsChargeBound`). -/
def IsChargeBound [Add ω] [LE ω] [Zero ω] (M : DynComputation.{u} p α β) (c : p.A → ω) (B : ω)
    (state : M.State) (spent : ω := 0) : Prop :=
  ∀ k, (M.unroll k state).IsChargeBound c B spent

/-- The worst-case cost of `M` from `state`: the supremum of the costs of its finite
unrollings. -/
noncomputable def cost [Add ω] [Zero ω] [CompleteLattice ω] (M : DynComputation.{u} p α β)
    (c : p.A → ω) (state : M.State) : ω :=
  ⨆ k, FreeM.cost c (M.unroll k state)

/-- `M` implements `program`, and every program of the family is within the uniform budget `B`
under `c`. The budget does not depend on the input: a size-dependent bound is stated by fixing the
size measure and the budget envelope separately. -/
def ImplementsWithinCharge [Add ω] [LE ω] [Zero ω] (M : DynComputation.{u} p α β)
    (program : α → FreeM p β) (c : p.A → ω) (B : ω) : Prop :=
  M.Implements program ∧ ∀ input, (program input).IsChargeBound c B

variable [Add ω] [Zero ω] [Preorder ω] {c : p.A → ω} {B s : ω}

/-- The bound of a machine is the resumption bound of its behaviour. -/
theorem isChargeBound_iff_behavior (M : DynComputation.{u} p α β) (state : M.State) :
    M.IsChargeBound c B state s ↔
      Resumption.IsChargeBound (M.toDynSystem.behavior state) c B s := by
  simp only [IsChargeBound, Resumption.IsChargeBound, unroll_eq_truncate]

/-- From an initial state, the bound of a machine is the resumption bound of its denotation. -/
theorem isChargeBound_init_iff_denote (M : DynComputation.{u} p α β) (input : α) :
    M.IsChargeBound c B (M.init input) s ↔ (M.denote input).IsChargeBound c B s := by
  simp only [IsChargeBound, Resumption.IsChargeBound, ← run_eq_truncate, run]

/-- A machine implementing a program family is within budget from each initial state exactly
when the program is. -/
theorem Implements.isChargeBound_init_iff [CanonicallyOrderedAdd ω] {M : DynComputation.{u} p α β}
    {program : α → FreeM p β} (hM : M.Implements program) (input : α) :
    M.IsChargeBound c B (M.init input) s ↔ (program input).IsChargeBound c B s := by
  rw [isChargeBound_init_iff_denote, hM input, Resumption.isChargeBound_toResumption_iff]

/-- Bounded implementation is the unit-charge case. -/
theorem implementsWithin_iff_implementsWithinCharge_one (M : DynComputation.{u} p α β)
    (program : α → FreeM p β) (k : ℕ) :
    M.ImplementsWithin program k ↔ M.ImplementsWithinCharge program (fun _ => 1) k := by
  rw [implementsWithin_iff_implements_and_bound]
  simp only [ImplementsWithinCharge, FreeM.isChargeBound_one_iff_isTotalRollBound]

/-- A machine implementing a program family within budget is within budget from every initial
state. -/
theorem ImplementsWithinCharge.isChargeBound [CanonicallyOrderedAdd ω]
    {M : DynComputation.{u} p α β} {program : α → FreeM p β}
    (h : M.ImplementsWithinCharge program c B) (input : α) : M.IsChargeBound c B (M.init input) :=
  (h.1.isChargeBound_init_iff input).2 (h.2 input)

/-- The machine of a free program is within budget exactly when the program is. -/
theorem isChargeBound_ofFreeM_iff [CanonicallyOrderedAdd ω] (program : α → FreeM p β)
    (input : α) :
    (ofFreeM program).IsChargeBound c B ((ofFreeM program).init input) s ↔
      (program input).IsChargeBound c B s :=
  (implements_ofFreeM program).isChargeBound_init_iff input

/-- Relabelling a machine along a lens keeps it within budget for the pulled-back charge. -/
theorem IsChargeBound.wrap {q : PFunctor.{uA₂, uB₂}} {M : DynComputation.{u} p α β}
    (l : Lens p q) {c : q.A → ω} {state : M.State} (h : M.IsChargeBound (c ∘ l.toFunA) B state s) :
    (M.wrap l).IsChargeBound c B state s :=
  fun k => by rw [unroll_wrap]; exact (h k).mapLens l

/-- Mapping the result of a machine does not change its bound. -/
@[simp]
theorem isChargeBound_mapResult_iff {M : DynComputation.{u} p α β} (f : β → γ) {state : M.State} :
    (M.mapResult f).IsChargeBound c B state s ↔ M.IsChargeBound c B state s := by
  simp only [IsChargeBound, unroll_mapResult, FreeM.isChargeBound_map_iff]

/-! ## Allowed rounds from the unit-charge cost -/

/-- A state whose behavior is `program` returns within `k` visible queries along every branch of
allowed answers exactly when the unit-charge cost of `program` over the allowed answers is at
most `k`. That cost counts the calls on the worst allowed branch. A call with no allowed answer
counts once on both sides: the cost charges it, and resolution needs one unit of fuel for it. -/
theorem resolvesInUnder_iff_costUnder_le_of_behavior_eq (M : DynComputation.{u} p α β)
    (allows : ∀ position, p.B position → Prop) (k : ℕ) (state : M.State) (program : FreeM p β)
    (hsem : M.toDynSystem.behavior state = FreeM.toResumption program) :
    M.ResolvesInUnder allows k state ↔
      FreeM.costUnder (fun _ => (1 : ℕ∞)) allows program ≤ k := by
  induction program using FreeM.rec generalizing state k with
  | pure value =>
      simp [M.resolvesInUnder_return allows k state value
        (M.view_eq_inl_of_behavior_eq_toResumption_pure hsem)]
  | liftBind position next ih =>
      obtain ⟨successor, hview, hnext⟩ :=
        M.exists_view_eq_inr_of_behavior_eq_toResumption_liftBind hsem
      rw [FreeM.costUnder_liftBind]
      cases k with
      | zero => simp [M.not_resolvesInUnder_query_zero allows state position successor hview]
      | succ k =>
          rw [M.resolvesInUnder_query_succ_iff allows k state position successor hview,
            Nat.cast_succ, add_comm (1 : ℕ∞), ENat.add_le_add_iff_right ENat.one_ne_top,
            iSup₂_le_iff]
          exact forall₂_congr fun direction _ => ih direction k (successor direction)
            (hnext direction)

/-- Let `M` implement `program`. From the initial state of `input`, `M` returns within `k` visible
queries along every branch of allowed answers exactly when the unit-charge cost of `program input`
over the allowed answers is at most `k`. -/
theorem Implements.resolvesInUnder_init_iff_costUnder_le {M : DynComputation.{u} p α β}
    {program : α → FreeM p β} (h : M.Implements program)
    (allows : ∀ position, p.B position → Prop) (k : ℕ) (input : α) :
    M.ResolvesInUnder allows k (M.init input) ↔
      FreeM.costUnder (fun _ => (1 : ℕ∞)) allows (program input) ≤ k :=
  M.resolvesInUnder_iff_costUnder_le_of_behavior_eq allows k _ _ (h input)

@[deprecated (since := "2026-12-05")]
alias Implements.resolvesInUnder_init_iff :=
  Implements.resolvesInUnder_init_iff_costUnder_le

/-! ## Returns along allowed answers -/

/-- Let `M` implement `program`. A value that `M` returns at a state it reaches from the initial
state of `input` along allowed answers satisfies every postcondition that holds of all the returns
of `program input` along those answers. This turns a statement about a program's returns into one
about the machine's reachable states. -/
theorem Implements.post_of_reachableUnder {M : DynComputation.{u} p α β}
    {program : α → FreeM p β} (h : M.Implements program)
    {allows : ∀ position, p.B position → Prop} {post : β → Prop} {input : α}
    (hpost : FreeM.wpFold (OpSpec.demonicUnder allows) (program input) post)
    {reached : M.State} {value : β} (hreach : M.ReachableUnder allows (M.init input) reached)
    (hview : M.view reached = Sum.inl value) : post value := by
  obtain ⟨residual, hsem, hresidual⟩ := hreach.exists_behavior_eq_toResumption
    (fun residual ↦ FreeM.wpFold (OpSpec.demonicUnder allows) residual post)
    (fun _ _ direction hallows h ↦ h direction hallows) (h input) hpost
  cases residual with
  | pure result =>
      rw [M.view_eq_inl_of_behavior_eq_toResumption_pure hsem] at hview
      cases hview
      exact hresidual
  | liftBind position rest =>
      obtain ⟨_, hquery, -⟩ := M.exists_view_eq_inr_of_behavior_eq_toResumption_liftBind hsem
      rw [hquery] at hview
      cases hview

/-! ## Requests along allowed answers -/

/-- Let `M` implement `program`. A request that `M` exposes at a state it reaches from the initial
state of `input` along allowed answers lies in `t` when every request of `program input` along
those answers does, as `FreeM.CallsIn` of the program restricted to the allowed answers. -/
theorem Implements.mem_of_reachableUnder {M : DynComputation.{u} p α β}
    {program : α → FreeM p β} (h : M.Implements program)
    {allows : ∀ position, p.B position → Prop} {t : Set p.A} {input : α}
    (hcalls : ((program input).restrict allows).CallsIn t)
    {reached : M.State} (hreach : M.ReachableUnder allows (M.init input) reached)
    {position : p.A} {next : p.B position → M.State}
    (hview : M.view reached = Sum.inr ⟨position, next⟩) : position ∈ t := by
  obtain ⟨residual, hsem, hresidual⟩ := hreach.exists_behavior_eq_toResumption
    (fun residual ↦ (residual.restrict allows).CallsIn t)
    (fun _ _ direction hallows h ↦ ((FreeM.callsIn_liftBind_iff _ _).mp h).2 ⟨direction, hallows⟩)
    (h input) hcalls
  cases residual with
  | pure result =>
      rw [M.view_eq_inl_of_behavior_eq_toResumption_pure hsem] at hview
      cases hview
  | liftBind requested rest =>
      obtain ⟨_, hquery, -⟩ := M.exists_view_eq_inr_of_behavior_eq_toResumption_liftBind hsem
      rw [hquery] at hview
      obtain ⟨rfl, -⟩ := Sigma.mk.inj (Sum.inr.inj hview)
      exact ((FreeM.callsIn_liftBind_iff _ _).mp hresidual).1

end PFunctor.DynSystem.DynComputation
