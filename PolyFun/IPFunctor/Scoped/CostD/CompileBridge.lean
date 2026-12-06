/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters, Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.CostD.Erasure
public import PolyFun.IPFunctor.Scoped.CostD.FirstOrderValue
public import PolyFun.PFunctor.Free.Cost.Demonic
public import PolyFun.PFunctor.Free.Cost.Value
public import PolyFun.IPFunctor.Scoped.CostD.Unfold

/-!
# From the evaluator of D to its denotation

The evaluator of D records a tick at every step, and the denotation records none. A polynomial run
implements the denotation, while budgets are stated on the evaluator. This file relates the two
readings where a compilation of D to polynomial runs needs them.

* Answers. The answers that a budget or a postcondition allows are restricted on the calls and
  free on the ticks (`PFunctor.allowsLeft`). A demonic postcondition over the evaluator with these
  answers is one over the evaluator with its ticks erased (`wpFold_demonicUnder_erase`), and one on
  a tick before a program is one on the program (`wpFold_demonicUnder_tick_bind_iff`).
* Values. The embedding of a first-order environment is related to itself by the logical relation
  `VRel` between the two readings (`liftRel_vRel_toEnv`). So, by `Tm.erase_eval_of_firstOrder`,
  the evaluator and the denotation have the same first-order results
  (`Tm.map_toFO_erase_eval`), and a demonic postcondition on first-order
  results holds of one exactly when it holds of the other (`Tm.wpFold_demonicUnder_eval_iff`).
  Every first-order result the denotation can return is one the evaluator can return
  (`Tm.exists_toFO_eq_of_mem_reachableUnder`), so a budget on the evaluation of a term followed by
  a program bounds the program at those results (`Tm.isChargeBoundUnder_toVal_of_bind`).
* Budgets. A budget on a tick before a program pays the tick's amount and leaves the rest to the
  program (`isChargeBoundUnder_tick_bind_iff`), which a budget from nothing spent then bounds from
  nothing spent (`isChargeBoundUnder_of_tick_bind`). A call pays its charge, and the program
  continues at the allowed answers (`isChargeBoundUnder_call_bind_iff`). A budget on `n + 1`
  rounds of a loop bounds the first body, and the remaining `n` rounds from each of its results
  (`isChargeBoundUnder_iterT_succ`). A round costs its step and, at each result of its body, the
  rounds after it (`wpFold_costUnder_iterT_succ`), so a step of price at least one lowers the cost
  left.

## Main statements

* `IPFunctor.CostD.wpFold_demonicUnder_erase`: demonic postconditions survive erasing the ticks.
* `IPFunctor.CostD.Tm.map_toFO_erase_eval`, `IPFunctor.CostD.Tm.wpFold_demonicUnder_eval_iff`,
  `IPFunctor.CostD.Tm.exists_toFO_eq_of_mem_reachableUnder`: the evaluator and the denotation
  agree on first-order results.
* `IPFunctor.CostD.Tm.isChargeBoundUnder_toVal_of_bind`: a budget on an evaluation followed by a
  program bounds the program at the first-order results of the denotation.
* `IPFunctor.CostD.isChargeBoundUnder_tick_bind_iff`,
  `IPFunctor.CostD.isChargeBoundUnder_of_tick_bind`,
  `IPFunctor.CostD.isChargeBoundUnder_call_bind_iff`,
  `IPFunctor.CostD.wpFold_demonicUnder_tick_bind_iff`: budgets and postconditions on ticks and
  calls.
* `IPFunctor.CostD.isChargeBoundUnder_iterT_succ`: a budget on a loop bounds its first round and
  the rest.
* `IPFunctor.CostD.costUnder_tick_bind`, `IPFunctor.CostD.wpFold_costUnder_iterT_succ`: the cost
  of a tick, and of a round of a loop.
-/

public section

universe u

namespace IPFunctor.CostD

open IPFunctor.ScopedSignature PFunctor

/-! ## Allowed answers -/

/-- A demonic postcondition over a ticked program, with the answers of `allowsLeft allows`, is
one over the program with its ticks erased, with the answers of `allows`. -/
theorem wpFold_demonicUnder_erase {P : PFunctor.{u, u}} {ω α : Type u}
    (allows : (x : P.A) → P.B x → Prop) (x : PFunctor.FreeM (Ticked P ω) α) (post : α → Prop) :
    FreeM.wpFold (OpSpec.demonicUnder (allowsLeft allows)) x post ↔
      FreeM.wpFold (OpSpec.demonicUnder allows) (erase x) post :=
  FreeM.wpFold_demonicUnder_allowsLeft eraseHandler (fun _ => rfl)
    (fun _ => ⟨PUnit.unit, rfl, fun _ => rfl⟩) allows x post

/-- A demonic postcondition along the answers of `allowsLeft allows` on a tick before `f` is one
on `f`: the tick has one answer, and every answer of a tick is allowed. -/
theorem wpFold_demonicUnder_tick_bind_iff {P : PFunctor.{u, u}} {ω α : Type u}
    (allows : (x : P.A) → P.B x → Prop) (w : ω) (f : PUnit → PFunctor.FreeM (Ticked P ω) α)
    (post : α → Prop) :
    FreeM.wpFold (OpSpec.demonicUnder (allowsLeft allows)) (tick w >>= f) post ↔
      FreeM.wpFold (OpSpec.demonicUnder (allowsLeft allows)) (f PUnit.unit) post :=
  ⟨fun h => h PUnit.unit trivial, fun h _ _ => h⟩

/-! ## First-order results of the two readings -/

section FirstOrder

variable {B : Ground.{0}} {E : Effect B} {ω : Type}

/-- Embedded first-order values are related to themselves. -/
theorem vRel_toVal : (a : Ty B.G) → (v : FOVal B a) → VRel E ω a (toVal a v) (toVal a v)
  | .base _, _ | .nat, _ => rfl
  | .unit, _ => trivial
  | .prod a b, v => ⟨vRel_toVal a v.1, vRel_toVal b v.2⟩
  | .sum a _, .inl v => .inl (vRel_toVal a v)
  | .sum _ b, .inr v => .inr (vRel_toVal b v)
  | .arr _ _, v => v.elim

/-- The two embeddings of a first-order environment are related. -/
theorem liftRel_vRel_toEnv (Γ : List (Ty B.G)) (η : FOEnv B Γ) :
    Env.LiftRel (VRel E ω) (toEnv Γ η) (toEnv Γ η) := fun a x => by
  rw [toEnv_apply, toEnv_apply]
  exact vRel_toVal a _

namespace Tm

variable (π : Price B ω) {Γ : List (Ty B.G)} {a : Ty B.G}

/-- At a first-order type, the evaluator with its ticks erased and the denotation have the same
first-order results, in the embedding of a first-order environment: the first-order value of
`Tm.erase_eval_of_firstOrder`. -/
theorem map_toFO_erase_eval (t : Tm E Γ a) (h : a.FirstOrder) (η : FOEnv B Γ) :
    toFO a h <$> erase (t.eval π (toEnv Γ η)) = toFO a h <$> t.den (toEnv Γ η) := by
  rw [← t.erase_eval_of_firstOrder π h (liftRel_vRel_toEnv Γ η), Functor.map_map]
  exact congrArg (· <$> _) (funext fun v => (toFO_ofFirstOrder a h v).symm)

/-- A demonic postcondition on the first-order results of the evaluator, with the answers of
`allowsLeft allows`, holds exactly when it holds of the denotation, with the answers of `allows`.
-/
theorem wpFold_demonicUnder_eval_iff (allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop)
    (t : Tm E Γ a) (h : a.FirstOrder) (η : FOEnv B Γ) (post : FOVal B a → Prop) :
    FreeM.wpFold (OpSpec.demonicUnder (allowsLeft allows)) (t.eval π (toEnv Γ η))
        (fun v => post (toFO a h v)) ↔
      FreeM.wpFold (OpSpec.demonicUnder allows) (t.den (toEnv Γ η))
        (fun v => post (toFO a h v)) := by
  rw [wpFold_demonicUnder_erase]
  have heq := congrArg (fun x => FreeM.wpFold (OpSpec.demonicUnder allows) x post)
    (map_toFO_erase_eval π t h η)
  simp only [FreeM.wpFold_map] at heq
  exact Iff.of_eq heq

/-- Every first-order result that the denotation can return along the answers of `allows` is the
first-order value of a result that the evaluator can return along the answers of
`allowsLeft allows`. -/
theorem exists_toFO_eq_of_mem_reachableUnder
    (allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop) (t : Tm E Γ a) (h : a.FirstOrder)
    (η : FOEnv B Γ) {v : FOVal B a}
    (hv : v ∈ (toFO a h <$> t.den (toEnv Γ η)).reachableUnder allows) :
    ∃ w ∈ (t.eval π (toEnv Γ η)).reachableUnder (allowsLeft allows), toFO a h w = v := by
  rw [FreeM.reachableUnder_functorMap] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  have hall := (t.wpFold_demonicUnder_eval_iff π allows h η fun x =>
    ∃ w' ∈ (t.eval π (toEnv Γ η)).reachableUnder (allowsLeft allows), toFO a h w' = x).1
      ((FreeM.leavesSatisfyUnder_iff_forall_reachable _ _ _).2 fun w' hw' => ⟨w', hw', rfl⟩)
  exact (FreeM.leavesSatisfyUnder_iff_forall_reachable _ _ _).1 hall w hw

/-- A budget along the answers of `allowsLeft allows` on the evaluation of `t` followed by `f`
bounds `f` at the embedding of every first-order result that the denotation of `t` can return along
the answers of `allows`, from the amount spent before the sequence. -/
theorem isChargeBoundUnder_toVal_of_bind {κ : Type*} [Add κ] [Zero κ] [Preorder κ]
    [CanonicallyOrderedAdd κ] [AddRightMono κ] {c : (Ticked E.toPFunctor ω).A → κ} {Bd s : κ}
    {allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop} {t : Tm E Γ a}
    {h : a.FirstOrder} {η : FOEnv B Γ} {γ : Type}
    {f : Val B (Ticked E.toPFunctor ω) a → PFunctor.FreeM (Ticked E.toPFunctor ω) γ}
    (hb : FreeM.IsChargeBoundUnder (t.eval π (toEnv Γ η) >>= f) c (allowsLeft allows) Bd s)
    {v : FOVal B a} (hv : v ∈ (toFO a h <$> t.den (toEnv Γ η)).reachableUnder allows) :
    FreeM.IsChargeBoundUnder (f (toVal a v)) c (allowsLeft allows) Bd s := by
  obtain ⟨w, hw, rfl⟩ := t.exists_toFO_eq_of_mem_reachableUnder π allows h η hv
  rw [toVal_toFO]
  exact hb.of_bind_right_of_mem_reachableUnder hw

end Tm

end FirstOrder

/-! ## Budgets on ticks and calls -/

section Budget

variable {P : PFunctor.{u, u}} {ω α : Type u} [Add ω] [Zero ω] [LE ω] {q : P.A → ω}
  {allows : (x : P.A) → P.B x → Prop} {B s : ω}

/-- A budget on a tick of amount `w` before `f` pays `w` and leaves the rest to `f`. -/
theorem isChargeBoundUnder_tick_bind_iff (w : ω) (f : PUnit → PFunctor.FreeM (Ticked P ω) α) :
    FreeM.IsChargeBoundUnder (tick w >>= f) (Sum.elim q id) (allowsLeft allows) B s ↔
      s + w ≤ B ∧ FreeM.IsChargeBoundUnder (f PUnit.unit) (Sum.elim q id) (allowsLeft allows) B
        (s + w) :=
  ⟨fun h => ⟨h.1, h.2 PUnit.unit trivial⟩, fun h => ⟨h.1, fun _ _ => h.2⟩⟩

/-- A budget on a call at `x` before `f` pays the charge `q x` and bounds `f` at every allowed
answer. -/
theorem isChargeBoundUnder_call_bind_iff (x : P.A) (f : P.B x → PFunctor.FreeM (Ticked P ω) α) :
    FreeM.IsChargeBoundUnder (call x >>= f) (Sum.elim q id) (allowsLeft allows) B s ↔
      s + q x ≤ B ∧ ∀ y, allows x y →
        FreeM.IsChargeBoundUnder (f y) (Sum.elim q id) (allowsLeft allows) B (s + q x) :=
  Iff.rfl

end Budget

section BudgetFromZero

variable {ω α : Type u} [AddZeroClass ω] [Preorder ω] [CanonicallyOrderedAdd ω] [AddRightMono ω]
  {b : ω}

/-- A budget from nothing spent on a tick of amount `w` before `f` covers `w` and bounds `f` from
nothing spent. -/
theorem isChargeBoundUnder_of_tick_bind {P : PFunctor.{u, u}} {q : P.A → ω}
    {allows : (x : P.A) → P.B x → Prop} {w : ω} {f : PUnit → PFunctor.FreeM (Ticked P ω) α}
    (h : FreeM.IsChargeBoundUnder (tick w >>= f) (Sum.elim q id) (allowsLeft allows) b) :
    w ≤ b ∧ FreeM.IsChargeBoundUnder (f PUnit.unit) (Sum.elim q id) (allowsLeft allows) b := by
  obtain ⟨hw, hf⟩ := (isChargeBoundUnder_tick_bind_iff w f).1 h
  exact ⟨by simpa using hw, hf.mono_spent zero_le⟩

/-- A budget from nothing spent on `n + 1` rounds of a loop of the evaluator bounds its first body
from nothing spent, and the remaining `n` rounds from every result of that body along the allowed
answers. -/
theorem isChargeBoundUnder_iterT_succ {B : Ground.{u}} {E : Effect B} {π : Price B ω}
    {q : E.toPFunctor.A → ω} {allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop}
    {c : Ty B.G} {f : Val B (Ticked E.toPFunctor ω) (.arr c c)}
    {i : Val B (Ticked E.toPFunctor ω) c} {n : ℕ}
    (h : FreeM.IsChargeBoundUnder (iterT (Runner.timed E ω) π f i (n + 1)) (Sum.elim q id)
      (allowsLeft allows) b) :
    FreeM.IsChargeBoundUnder (f i) (Sum.elim q id) (allowsLeft allows) b ∧
      FreeM.wpFold (OpSpec.demonicUnder (allowsLeft allows)) (f i) fun s =>
        FreeM.IsChargeBoundUnder (iterT (Runner.timed E ω) π f s n) (Sum.elim q id)
          (allowsLeft allows) b := by
  rw [iterT_succ'] at h
  exact ⟨(isChargeBoundUnder_of_tick_bind h.of_bind_left).2,
    (wpFold_demonicUnder_tick_bind_iff allows _ _ _).1 h.wpFold_demonicUnder_bind⟩

end BudgetFromZero

/-! ## The cost of the rounds of a loop -/

section RoundCost

variable {ω : Type u} [AddMonoid ω] [CompleteLattice ω]

/-- A tick of amount `w` before `f` costs `w` plus `f` along the answers of `allowsLeft allows`:
every answer of a tick is allowed. -/
theorem costUnder_tick_bind {P : PFunctor.{u, u}} {α : Type u} (q : P.A → ω)
    (allows : (x : P.A) → P.B x → Prop) (w : ω) (f : PUnit → PFunctor.FreeM (Ticked P ω) α) :
    FreeM.costUnder (Sum.elim q id) (allowsLeft allows) (tick w >>= f) =
      w + FreeM.costUnder (Sum.elim q id) (allowsLeft allows) (f PUnit.unit) := by
  change FreeM.costUnder _ _ (PFunctor.FreeM.liftBind (P := Ticked P ω) (Sum.inr w)
    fun _ => f PUnit.unit) = _
  exact FreeM.costUnder_liftBind_const ⟨PUnit.unit, trivial⟩ _

variable [CanonicallyOrderedAdd ω] [AddLeftMono ω]

/-- A round of a loop of the evaluator costs its step and, at every result of its body along the
allowed answers, the rounds after it. -/
theorem wpFold_costUnder_iterT_succ {B : Ground.{u}} {E : Effect B} (q : E.toPFunctor.A → ω)
    (allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop) (π : Price B ω) {c : Ty B.G}
    (f : Val B (Ticked E.toPFunctor ω) (.arr c c)) (i : Val B (Ticked E.toPFunctor ω) c) (n : ℕ) :
    FreeM.wpFold (OpSpec.demonicUnder (allowsLeft allows)) (f i) fun s =>
      π.step + FreeM.costUnder (Sum.elim q id) (allowsLeft allows)
          (iterT (Runner.timed E ω) π f s n) ≤
        FreeM.costUnder (Sum.elim q id) (allowsLeft allows)
          (iterT (Runner.timed E ω) π f i (n + 1)) := by
  rw [iterT_succ', Runner.timed_step, bind_assoc, costUnder_tick_bind]
  exact FreeM.wpFold_mono (OpSpec.demonicUnder_mono _) _ (fun s hs => add_le_add_right hs _)
    (FreeM.wpFold_demonicUnder_costUnder_le_bind (f i) _)

end RoundCost

end IPFunctor.CostD
