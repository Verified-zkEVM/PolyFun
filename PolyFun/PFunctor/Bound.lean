/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Free.Basic

/-!
# Roll bounds for the free monad of a polynomial functor

A roll is one call of a free program, a `liftBind` node. A roll bound checks a budget at every
roll. `PFunctor.FreeM.IsRollBound x budget canRoll cost` says that at each roll `liftBind a r`
the current budget `b` admits the call (`canRoll a b`), and each continuation `r y` satisfies the
bound at the updated budget `cost a b`. A `pure` leaf accepts any budget. The budget type and
update are arbitrary. `PFunctor.FreeM.IsTotalRollBound x n` counts calls: it spends one unit of
a natural-number budget at each roll.

A lens transports a bound to the relabelled program (`IsRollBound.mapLens`). Each target
answer selects a source continuation. If every source answer can be selected this way,
a bound on the relabelled program also bounds the source (`isRollBound_mapLens_iff`).

Bounds on one program combine into product and family budgets (`IsRollBound.prod`,
`IsRollBound.pi`). Bounds compose under `FreeM.bind` (`isRollBound_bind`, `isTotalRollBound_bind`)
and under the binds of the error-handling transformers `ExceptT ε (FreeM P)` and
`OptionT (FreeM P)`, whose early exits perform no roll (`isTotalRollBound_exceptT_bind`,
`isTotalRollBound_optionT_bind`).

`PFunctor.FreeM.ProgramProgress` requires every reachable query to have an answer. At a query
with an empty answer type, the roll bound still checks admission for the query itself. Only the
condition on its continuations is vacuous.

## Main definitions

- `PFunctor.FreeM.IsRollBound`: every call is admitted by the budget, updated call by call.
- `PFunctor.FreeM.IsTotalRollBound`: at most `n` calls along every branch.
- `PFunctor.FreeM.ProgramProgress`: every reachable call has at least one answer.

## Main statements

- `PFunctor.FreeM.isRollBound_bind`: bounds compose under bind if combining budgets preserves
  admission and commutes with the update.
- `PFunctor.FreeM.isTotalRollBound_bind`: total bounds add under bind.
- `PFunctor.FreeM.IsRollBound.prod`: combine two bounds into a product budget.
- `PFunctor.FreeM.IsRollBound.pi`: combine a family of bounds into a family budget.
- `PFunctor.FreeM.isRollBound_mapLens_iff`: relabelling preserves and reflects the bound with
  the admission test and update pulled back to the source, if the lens reaches every source answer.
- `PFunctor.FreeM.isTotalRollBound_exceptT_bind`: total bounds add under the bind of `ExceptT`.
- `PFunctor.FreeM.isTotalRollBound_optionT_bind`: total bounds add under the bind of `OptionT`.
-/

@[expose] public section

universe v w uA uB uA₂ uB₂

namespace PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} {α β : Type v} {B : Type*}

/-- Every call `a` in the program satisfies `canRoll a b` at its current budget `b`, and
each answer continues with budget `cost a b`. A leaf accepts any budget. A call whose answer
type is empty is still checked by `canRoll`, and the condition on its continuations holds
vacuously. -/
def IsRollBound (oa : FreeM P α) (budget : B)
    (canRoll : P.A → B → Prop) (cost : P.A → B → B) : Prop :=
  FreeM.rec (motive := fun _ => B → Prop)
    (fun _ _ => True)
    (fun a _r ih b => canRoll a b ∧ ∀ y, ih y (cost a b))
    oa budget

@[simp, grind .]
lemma isRollBound_pure (x : α) (b : B)
    (canRoll : P.A → B → Prop) (cost : P.A → B → B) :
    IsRollBound (pure x : FreeM P α) b canRoll cost := trivial

@[simp, grind =]
lemma isRollBound_lift_bind_iff (a : P.A) (r : P.B a → FreeM P α) (b : B)
    (canRoll : P.A → B → Prop) (cost : P.A → B → B) :
    IsRollBound ((FreeM.lift a).bind (α := no_index (P.B a)) r) b canRoll cost ↔
      canRoll a b ∧ ∀ y, IsRollBound (r y) (cost a b) canRoll cost :=
  Iff.rfl

/-- `isRollBound_lift_bind_iff` when results and directions share a universe. -/
@[simp, grind =]
lemma isRollBound_lift_bind_iff' {α : Type uB} (a : P.A) (r : P.B a → FreeM P α) (b : B)
    (canRoll : P.A → B → Prop) (cost : P.A → B → B) :
    IsRollBound (Bind.bind (α := no_index (P.B a)) (FreeM.lift a) r) b canRoll cost ↔
      canRoll a b ∧ ∀ y, IsRollBound (r y) (cost a b) canRoll cost :=
  Iff.rfl

lemma isRollBound_liftBind_iff (a : P.A) (r : P.B a → FreeM P α) (b : B)
    (canRoll : P.A → B → Prop) (cost : P.A → B → B) :
    IsRollBound (FreeM.liftBind a r) b canRoll cost ↔
      canRoll a b ∧ ∀ y, IsRollBound (r y) (cost a b) canRoll cost :=
  Iff.rfl

@[grind =]
lemma isRollBound_lift_iff (a : P.A) (b : B)
    (canRoll : P.A → B → Prop) (cost : P.A → B → B) :
    IsRollBound (FreeM.lift a : FreeM P (P.B a)) b canRoll cost ↔ canRoll a b :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ => trivial⟩⟩

private lemma isRollBound_map_aux (oa : FreeM P α) {γ : Type w} (f : α → γ)
    (canRoll : P.A → B → Prop) (cost : P.A → B → B) :
    ∀ {b : B}, (FreeM.map f oa).IsRollBound b canRoll cost ↔
      oa.IsRollBound b canRoll cost := by
  induction oa with
  | pure x => intro b; exact ⟨fun _ => trivial, fun _ => trivial⟩
  | lift_bind a r ih =>
    intro b
    change (canRoll a b ∧ ∀ y, IsRollBound (FreeM.map f (r y)) (cost a b) canRoll cost) ↔
      (canRoll a b ∧ ∀ y, IsRollBound (r y) (cost a b) canRoll cost)
    exact and_congr_right fun _ => forall_congr' fun y => ih y

@[simp, grind =]
lemma isRollBound_map_iff (oa : FreeM P α) {γ : Type w} (f : α → γ) (b : B)
    (canRoll : P.A → B → Prop) (cost : P.A → B → B) :
    IsRollBound (FreeM.map f oa) b canRoll cost ↔ IsRollBound oa b canRoll cost :=
  isRollBound_map_aux oa f canRoll cost

/-- If `f <$> oa = ob` for any `f`, the roll-bound predicate transfers between
them. The standard shape arises when `oa` and `ob` are two views of the same
underlying computation that agree up to a projection. -/
lemma isRollBound_iff_of_map_eq
    {oa : FreeM P α} {ob : FreeM P β} {f : α → β} {b : B}
    (h : f <$> oa = ob)
    (canRoll : P.A → B → Prop) (cost : P.A → B → B) :
    IsRollBound oa b canRoll cost ↔ IsRollBound ob b canRoll cost := by
  rw [← h]; exact (isRollBound_map_iff oa f b canRoll cost).symm

private lemma isRollBound_congr_aux
    (oa : FreeM P α)
    (canRoll₁ canRoll₂ : P.A → B → Prop) (cost₁ cost₂ : P.A → B → B)
    (hcan : ∀ (a : P.A) (b : B), canRoll₁ a b ↔ canRoll₂ a b)
    (hcost : ∀ (a : P.A) (b : B), cost₁ a b = cost₂ a b) :
    ∀ {b : B}, oa.IsRollBound b canRoll₁ cost₁ ↔ oa.IsRollBound b canRoll₂ cost₂ := by
  induction oa using FreeM.induction <;> intro b <;> grind

lemma isRollBound_congr
    {oa : FreeM P α} {b : B}
    {canRoll₁ canRoll₂ : P.A → B → Prop} {cost₁ cost₂ : P.A → B → B}
    (hcan : ∀ (a : P.A) (b : B), canRoll₁ a b ↔ canRoll₂ a b)
    (hcost : ∀ (a : P.A) (b : B), cost₁ a b = cost₂ a b) :
    oa.IsRollBound b canRoll₁ cost₁ ↔ oa.IsRollBound b canRoll₂ cost₂ :=
  isRollBound_congr_aux oa canRoll₁ canRoll₂ cost₁ cost₂ hcan hcost

/-- Project an `IsRollBound` along a budget projection `proj : B → B'`.

If the source bound at budget `b` admits every roll, the projected bound at `proj b` also
admits every roll, provided that:
* `h_can`: whenever the source admits a step (`canRoll a b'`), the projection admits it
  (`canRoll' a (proj b')`);
* `h_cost`: the projection commutes with the cost step on an admitted step
  (`proj (cost a b') = cost' a (proj b')`). -/
lemma IsRollBound.proj
    {B' : Type*} (proj : B → B')
    {oa : FreeM P α} {b : B}
    {canRoll : P.A → B → Prop} {cost : P.A → B → B}
    {canRoll' : P.A → B' → Prop} {cost' : P.A → B' → B'}
    (h_can : ∀ (a : P.A) (b' : B), canRoll a b' → canRoll' a (proj b'))
    (h_cost : ∀ (a : P.A) (b' : B), canRoll a b' → proj (cost a b') = cost' a (proj b'))
    (h : IsRollBound oa b canRoll cost) :
    IsRollBound oa (proj b) canRoll' cost' := by
  induction oa using FreeM.induction generalizing b with
  | pure x => simp
  | lift_bind a r ih =>
      rw [isRollBound_lift_bind_iff] at h ⊢
      refine ⟨h_can a b h.1, fun y => ?_⟩
      have hy : IsRollBound (r y) (proj (cost a b)) canRoll' cost' :=
        ih y (h.2 y)
      rwa [h_cost a b h.1] at hy

/-- Enlarge a budget along any relation respected by validity and cost updates. -/
lemma IsRollBound.mono_of_rel (R : B → B → Prop) {oa : FreeM P α} {b b' : B}
    {canRoll : P.A → B → Prop} {cost : P.A → B → B}
    (h_can : ∀ a b b', R b b' → canRoll a b → canRoll a b')
    (h_cost : ∀ a b b', R b b' → canRoll a b → R (cost a b) (cost a b'))
    (h : IsRollBound oa b canRoll cost) (hb : R b b') :
    IsRollBound oa b' canRoll cost := by
  induction oa using FreeM.induction generalizing b b' with
  | pure _ => trivial
  | lift_bind a r ih =>
      exact ⟨h_can a b b' hb h.1, fun y => ih y (h.2 y) (h_cost a b b' hb h.1)⟩

/-- Two bounds on one program combine into a bound with a product budget: a roll is admitted
when both components admit it, and each component is charged by its own cost. -/
lemma IsRollBound.prod {B' : Type*} {oa : FreeM P α} {b : B} {b' : B'}
    {canRoll : P.A → B → Prop} {cost : P.A → B → B}
    {canRoll' : P.A → B' → Prop} {cost' : P.A → B' → B'}
    (h : IsRollBound oa b canRoll cost) (h' : IsRollBound oa b' canRoll' cost') :
    IsRollBound oa (b, b') (fun a p => canRoll a p.1 ∧ canRoll' a p.2)
      (fun a p => (cost a p.1, cost' a p.2)) := by
  induction oa using FreeM.induction generalizing b b' with
  | pure _ => trivial
  | lift_bind a r ih => exact ⟨⟨h.1, h'.1⟩, fun y => ih y (h.2 y) (h'.2 y)⟩

/-- A family of bounds on one program combines into a bound with a budget for each member: a
roll is admitted when every member admits it, and each budget is charged by its own cost. -/
lemma IsRollBound.pi {ι : Type*} {Bι : ι → Type*} {oa : FreeM P α} {b : ∀ i, Bι i}
    {canRoll : ∀ i, P.A → Bι i → Prop} {cost : ∀ i, P.A → Bι i → Bι i}
    (h : ∀ i, IsRollBound oa (b i) (canRoll i) (cost i)) :
    IsRollBound oa b (fun a p => ∀ i, canRoll i a (p i)) (fun a p i => cost i a (p i)) := by
  induction oa using FreeM.induction generalizing b with
  | pure _ => trivial
  | lift_bind a r ih => exact ⟨fun i => (h i).1, fun y => ih y fun i => (h i).2 y⟩

/-- Roll bounds compose under `FreeM.bind`, for any budget type `B` with an operation
`combine`. If `oa` satisfies the bound at `b₁` and every continuation `ob x` satisfies it at
`b₂`, then `FreeM.bind oa ob` satisfies it at `combine b₁ b₂`, provided that:
* `h_can`: combining a budget that admits a roll with any budget, on either side, still admits
  the roll;
* `h_cost`: on a budget that admits the roll, `cost` commutes with `combine` on the left and on
  the right.

Both conditions quantify over all budgets, because the budgets change along the run. -/
lemma isRollBound_bind {γ : Type w} {oa : FreeM P α} {ob : α → FreeM P γ}
    {canRoll : P.A → B → Prop} {cost : P.A → B → B}
    (combine : B → B → B) {b₁ b₂ : B}
    (h_can : ∀ a b₁' b₂' b, canRoll a b → canRoll a (combine b₁' b) ∧
      canRoll a (combine b b₂'))
    (h_cost : ∀ a b₁' b₂' b, canRoll a b →
      combine b₁' (cost a b) = cost a (combine b₁' b) ∧
      cost a (combine b b₂') = combine (cost a b) b₂')
    (h₁ : IsRollBound oa b₁ canRoll cost)
    (h₂ : ∀ x, IsRollBound (ob x) b₂ canRoll cost) :
    IsRollBound (FreeM.bind oa ob) (combine b₁ b₂) canRoll cost := by
  induction oa using FreeM.induction generalizing b₁ with
  | pure x =>
      change IsRollBound (ob x) (combine b₁ b₂) canRoll cost
      exact IsRollBound.proj (combine b₁)
        (fun a b hcan => (h_can a b₁ b₂ b hcan).1)
        (fun a b hcan => (h_cost a b₁ b₂ b hcan).1)
        (h₂ x)
  | lift_bind a r ih =>
      rw [isRollBound_lift_bind_iff] at h₁
      rw [FreeM.liftBind_bind, isRollBound_lift_bind_iff]
      refine ⟨(h_can a b₁ b₂ b₁ h₁.1).2, fun y => ?_⟩
      have hrec := ih y (h₁.2 y)
      rw [(h_cost a b₁ b₂ b₁ h₁.1).2]
      exact hrec

/-- Roll bounds compose under `<*>`: if `og` satisfies the bound at `b₁` and `oa` satisfies it
at `b₂`, then `og <*> oa` satisfies it at `combine b₁ b₂`, under the side conditions of
`isRollBound_bind`. -/
lemma isRollBound_seq {og : FreeM P (α → β)} {oa : FreeM P α}
    {canRoll : P.A → B → Prop} {cost : P.A → B → B}
    (combine : B → B → B) {b₁ b₂ : B}
    (h_can : ∀ a b₁' b₂' b, canRoll a b → canRoll a (combine b₁' b) ∧
      canRoll a (combine b b₂'))
    (h_cost : ∀ a b₁' b₂' b, canRoll a b →
      combine b₁' (cost a b) = cost a (combine b₁' b) ∧
      cost a (combine b b₂') = combine (cost a b) b₂')
    (h₁ : IsRollBound og b₁ canRoll cost)
    (h₂ : IsRollBound oa b₂ canRoll cost) :
    IsRollBound (og <*> oa) (combine b₁ b₂) canRoll cost := by
  rw [seq_eq_bind_map]
  exact isRollBound_bind combine h_can h_cost h₁
    (fun g => (isRollBound_map_iff oa g b₂ canRoll cost).mpr h₂)

/-! ### Total roll bounds -/

/-- A total roll bound: `oa` encounters at most `n` `FreeM.liftBind` constructors
along every branch. Each roll consumes one unit of a natural-number budget,
independently of its position. A call whose answer type is empty also consumes a unit. -/
def IsTotalRollBound (oa : FreeM P α) (n : ℕ) : Prop :=
  IsRollBound oa n (fun _ b => 0 < b) (fun _ b => b - 1)

/-- The total-bound specialization exposes the underlying generalized
`IsRollBound` definitionally. -/
theorem isTotalRollBound_iff_isRollBound (oa : FreeM P α) (n : ℕ) :
    IsTotalRollBound oa n ↔
      IsRollBound oa n (fun _ b => 0 < b) (fun _ b => b - 1) :=
  Iff.rfl

@[simp, grind .]
lemma isTotalRollBound_pure (x : α) (n : ℕ) :
    IsTotalRollBound (pure x : FreeM P α) n := trivial

@[simp, grind =]
lemma isTotalRollBound_lift_bind_iff (a : P.A) (r : P.B a → FreeM P α) (n : ℕ) :
    IsTotalRollBound ((FreeM.lift a).bind (α := no_index (P.B a)) r) n ↔
      0 < n ∧ ∀ y, IsTotalRollBound (r y) (n - 1) :=
  Iff.rfl

/-- `isTotalRollBound_lift_bind_iff` when results and directions share a universe. -/
@[simp, grind =]
lemma isTotalRollBound_lift_bind_iff' {α : Type uB} (a : P.A) (r : P.B a → FreeM P α) (n : ℕ) :
    IsTotalRollBound (Bind.bind (α := no_index (P.B a)) (FreeM.lift a) r) n ↔
      0 < n ∧ ∀ y, IsTotalRollBound (r y) (n - 1) :=
  Iff.rfl

lemma isTotalRollBound_liftBind_iff (a : P.A) (r : P.B a → FreeM P α) (n : ℕ) :
    IsTotalRollBound (FreeM.liftBind a r) n ↔
      0 < n ∧ ∀ y, IsTotalRollBound (r y) (n - 1) :=
  Iff.rfl

/-- A total roll bound remains valid when its budget is increased. -/
lemma IsTotalRollBound.mono {oa : FreeM P α} {n₁ n₂ : ℕ}
    (h : IsTotalRollBound oa n₁) (hle : n₁ ≤ n₂) :
    IsTotalRollBound oa n₂ := by
  induction oa using FreeM.induction generalizing n₁ n₂ with
  | pure _ => simp
  | lift_bind a r ih =>
      rw [isTotalRollBound_lift_bind_iff] at h ⊢
      exact ⟨Nat.lt_of_lt_of_le h.1 hle,
        fun y => ih y (h.2 y) (Nat.sub_le_sub_right hle 1)⟩

/-- Total roll bounds add under monadic sequencing. The statement uses `FreeM.bind`, whose
result may live in another universe. When the universes agree, `FreeM.bind` is definitionally
the bind of the `Monad` instance. -/
lemma isTotalRollBound_bind {γ : Type w} {oa : FreeM P α}
    {ob : α → FreeM P γ} {n₁ n₂ : ℕ} (h₁ : IsTotalRollBound oa n₁)
    (h₂ : ∀ x, IsTotalRollBound (ob x) n₂) :
    IsTotalRollBound (FreeM.bind oa ob) (n₁ + n₂) := by
  refine isRollBound_bind (fun a b => a + b) ?_ ?_ h₁ h₂ <;> grind

/-- Total roll bounds add under applicative sequencing. -/
lemma isTotalRollBound_seq {og : FreeM P (α → β)} {oa : FreeM P α}
    {n₁ n₂ : ℕ} (h₁ : IsTotalRollBound og n₁)
    (h₂ : IsTotalRollBound oa n₂) :
    IsTotalRollBound (og <*> oa) (n₁ + n₂) := by
  refine isRollBound_seq (fun a b => a + b) ?_ ?_ h₁ h₂ <;> grind

/-- A lens carries a roll bound whose admission test and update are read through `l.toFunA` to
the relabelled program. -/
lemma IsRollBound.mapLens {Q : PFunctor.{uA₂, uB₂}} (l : Lens P Q) {oa : FreeM P α} {b : B}
    {canRoll : Q.A → B → Prop} {cost : Q.A → B → B}
    (h : oa.IsRollBound b (fun a => canRoll (l.toFunA a)) (fun a => cost (l.toFunA a))) :
    (oa.mapLens l).IsRollBound b canRoll cost := by
  induction oa using FreeM.rec generalizing b with
  | pure x => trivial
  | liftBind a r ih =>
      rw [isRollBound_liftBind_iff] at h
      rw [FreeM.mapLens_liftBind, isRollBound_liftBind_iff]
      exact ⟨h.1, fun d => ih _ (h.2 _)⟩

/-- If each source answer at `a` is the image of a target answer under `l.toFunB a`, the
relabelled program checks every source continuation. Its bound is then equivalent to the
source bound with admission and update pulled back along `l.toFunA`. -/
theorem isRollBound_mapLens_iff {Q : PFunctor.{uA₂, uB₂}} (l : Lens P Q)
    (hl : ∀ a, Function.Surjective (l.toFunB a)) {oa : FreeM P α} {b : B}
    {canRoll : Q.A → B → Prop} {cost : Q.A → B → B} :
    (oa.mapLens l).IsRollBound b canRoll cost ↔
      oa.IsRollBound b (fun a => canRoll (l.toFunA a)) (fun a => cost (l.toFunA a)) := by
  induction oa using FreeM.rec generalizing b with
  | pure x => exact Iff.rfl
  | liftBind a r ih =>
      rw [FreeM.mapLens_liftBind, isRollBound_liftBind_iff, isRollBound_liftBind_iff]
      refine and_congr_right fun _ => ⟨fun h y => ?_, fun h d => (ih _).2 (h _)⟩
      obtain ⟨d, rfl⟩ := hl a y
      exact (ih _).1 (h d)

/-- A total roll bound also holds after relabelling. Each target call takes one source step,
and its answer selects a source branch. A lens can omit branches, so the relabelled program
can satisfy a smaller bound. -/
lemma isTotalRollBound_mapLens {Q : PFunctor.{uA₂, uB₂}} (l : Lens P Q)
    (oa : FreeM P α) {n : ℕ} (h : oa.IsTotalRollBound n) :
    (oa.mapLens l).IsTotalRollBound n :=
  IsRollBound.mapLens l h

/-! ### Error-handling transformers

A computation in `ExceptT ε (FreeM P)` or `OptionT (FreeM P)` is the free program `x.run` with
an early exit. The exit is a `pure` leaf and performs no roll, so roll bounds compose under the
transformer's bind exactly as under `FreeM.bind`: a bound for the first computation, combined
with a uniform bound for every continuation. -/

section Transformers

variable {ε : Type v}

/-- Roll bounds compose through an `ExceptT` bind, under the side conditions of
`isRollBound_bind`. An error exits with no further rolls. -/
lemma isRollBound_exceptT_bind {x : ExceptT ε (FreeM P) α} {f : α → ExceptT ε (FreeM P) β}
    {canRoll : P.A → B → Prop} {cost : P.A → B → B}
    (combine : B → B → B) {b₁ b₂ : B}
    (h_can : ∀ a b₁' b₂' b, canRoll a b → canRoll a (combine b₁' b) ∧
      canRoll a (combine b b₂'))
    (h_cost : ∀ a b₁' b₂' b, canRoll a b →
      combine b₁' (cost a b) = cost a (combine b₁' b) ∧
      cost a (combine b b₂') = combine (cost a b) b₂')
    (hx : x.run.IsRollBound b₁ canRoll cost)
    (hf : ∀ value, (f value).run.IsRollBound b₂ canRoll cost) :
    (x >>= f).run.IsRollBound (combine b₁ b₂) canRoll cost := by
  rw [ExceptT.run_bind]
  refine isRollBound_bind combine h_can h_cost hx fun result => ?_
  cases result with
  | error _ => exact isRollBound_pure _ _ _ _
  | ok value => exact hf value

/-- Roll bounds compose through an `OptionT` bind, under the side conditions of
`isRollBound_bind`. A failure exits with no further rolls. -/
lemma isRollBound_optionT_bind {x : OptionT (FreeM P) α} {f : α → OptionT (FreeM P) β}
    {canRoll : P.A → B → Prop} {cost : P.A → B → B}
    (combine : B → B → B) {b₁ b₂ : B}
    (h_can : ∀ a b₁' b₂' b, canRoll a b → canRoll a (combine b₁' b) ∧
      canRoll a (combine b b₂'))
    (h_cost : ∀ a b₁' b₂' b, canRoll a b →
      combine b₁' (cost a b) = cost a (combine b₁' b) ∧
      cost a (combine b b₂') = combine (cost a b) b₂')
    (hx : x.run.IsRollBound b₁ canRoll cost)
    (hf : ∀ value, (f value).run.IsRollBound b₂ canRoll cost) :
    (x >>= f).run.IsRollBound (combine b₁ b₂) canRoll cost := by
  change IsRollBound (FreeM.bind x.run fun result => match result with
    | some value => (f value).run
    | none => pure none) (combine b₁ b₂) canRoll cost
  refine isRollBound_bind combine h_can h_cost hx fun result => ?_
  cases result with
  | none => exact isRollBound_pure _ _ _ _
  | some value => exact hf value

/-- Total roll bounds add under an `ExceptT` bind: an error exits with no further rolls. -/
lemma isTotalRollBound_exceptT_bind {x : ExceptT ε (FreeM P) α}
    {f : α → ExceptT ε (FreeM P) β} {n₁ n₂ : ℕ} (hx : x.run.IsTotalRollBound n₁)
    (hf : ∀ value, (f value).run.IsTotalRollBound n₂) :
    (x >>= f).run.IsTotalRollBound (n₁ + n₂) := by
  refine isRollBound_exceptT_bind (fun a b => a + b) ?_ ?_ hx hf <;> grind

/-- Total roll bounds add under an `OptionT` bind: a failure exits with no further rolls. -/
lemma isTotalRollBound_optionT_bind {x : OptionT (FreeM P) α}
    {f : α → OptionT (FreeM P) β} {n₁ n₂ : ℕ} (hx : x.run.IsTotalRollBound n₁)
    (hf : ∀ value, (f value).run.IsTotalRollBound n₂) :
    (x >>= f).run.IsTotalRollBound (n₁ + n₂) := by
  refine isRollBound_optionT_bind (fun a b => a + b) ?_ ?_ hx hf <;> grind

/-- Returning a value in `ExceptT` performs no roll. -/
lemma isTotalRollBound_exceptT_pure (value : α) (n : ℕ) :
    (pure value : ExceptT ε (FreeM P) α).run.IsTotalRollBound n := trivial

/-- Throwing an error in `ExceptT` performs no roll. -/
lemma isTotalRollBound_exceptT_throw (error : ε) (n : ℕ) :
    (throw error : ExceptT ε (FreeM P) α).run.IsTotalRollBound n := trivial

/-- Lifting a free program into `ExceptT` keeps exactly its rolls. -/
lemma isTotalRollBound_exceptT_lift_iff (x : FreeM P α) (n : ℕ) :
    (ExceptT.lift x : ExceptT ε (FreeM P) α).run.IsTotalRollBound n ↔ x.IsTotalRollBound n :=
  isRollBound_map_iff x Except.ok n _ _

/-- Returning a value in `OptionT` performs no roll. -/
lemma isTotalRollBound_optionT_pure (value : α) (n : ℕ) :
    (pure value : OptionT (FreeM P) α).run.IsTotalRollBound n := trivial

/-- Failing in `OptionT` performs no roll. -/
lemma isTotalRollBound_optionT_failure (n : ℕ) :
    (failure : OptionT (FreeM P) α).run.IsTotalRollBound n := trivial

/-- Lifting a free program into `OptionT` keeps exactly its rolls. -/
lemma isTotalRollBound_optionT_lift_iff (x : FreeM P α) (n : ℕ) :
    (OptionT.lift x : OptionT (FreeM P) α).run.IsTotalRollBound n ↔ x.IsTotalRollBound n := by
  rw [OptionT.run_lift, LawfulMonad.bind_pure_comp]
  exact isRollBound_map_iff x some n _ _

end Transformers

/-! ### Program progress -/

/-- Every reachable query has at least one typed answer, recursively along every answer
branch. A query with no answers fails this condition even if the budget admits the call. -/
def ProgramProgress : FreeM P α → Prop
  | .pure _ => True
  | .liftBind a r => Nonempty (P.B a) ∧ ∀ y, ProgramProgress (r y)

@[simp, grind .]
lemma programProgress_pure (x : α) : ProgramProgress (pure x : FreeM P α) :=
  trivial

@[simp, grind =]
lemma programProgress_lift_bind_iff (a : P.A) (r : P.B a → FreeM P α) :
    ProgramProgress ((FreeM.lift a).bind (α := no_index (P.B a)) r) ↔
      Nonempty (P.B a) ∧ ∀ y, ProgramProgress (r y) :=
  Iff.rfl

lemma programProgress_liftBind_iff (a : P.A) (r : P.B a → FreeM P α) :
    ProgramProgress (FreeM.liftBind a r) ↔ Nonempty (P.B a) ∧ ∀ y, ProgramProgress (r y) :=
  Iff.rfl

/-- Over an interface whose every call has an answer, every program makes progress. -/
theorem programProgress_of_nonempty [∀ a, Nonempty (P.B a)] (x : FreeM P α) :
    x.ProgramProgress := by
  induction x using FreeM.rec with
  | pure a => exact programProgress_pure a
  | liftBind a r ih => exact (programProgress_liftBind_iff a r).2 ⟨inferInstance, ih⟩

/-- Mapping returned values preserves the reachable query tree and hence
program progress. -/
lemma ProgramProgress.map {oa : FreeM P α} (h : oa.ProgramProgress) (f : α → β) :
    (FreeM.map f oa).ProgramProgress := by
  induction oa with
  | pure x => trivial
  | lift_bind a r ih => exact ⟨h.1, fun y ↦ ih y (h.2 y)⟩

end PFunctor.FreeM
