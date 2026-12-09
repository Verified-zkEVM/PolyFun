/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters, Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.CostD.TimeAdm
import PolyFun.IPFunctor.Scoped.CostD.CompileBridge
import PolyFun.IPFunctor.Scoped.CostD.Unfold

/-!
# Time admissibility at grades in the size of the input

`TimeRealizer`, defined in `PolyFun/IPFunctor/Scoped/CostD/TimeAdm.lean`, bounds the cost of an
arrow by one number for all inputs. A grade here is a size-relative grade (`SizeGrade`): a time,
which bounds the cost, and a size, which bounds the size of every result, both monotone functions
of the size of the input. A realizer at a grade (`GradedRealizer sz π q allows g f`) is a term of
the first-order fragment in a context of one variable, as for `TimeRealizer`. Its evaluation at an
input `x` costs at most `g.time (sz a x)`, its denotation, read back as data, is `f`, and each
result of `f x` along the answers `allows` admits has size at most `g.size (sz a x)`.
`GradedTimeAdm` asks for one.

The size of data is a parameter `sz : (a : FOTy B.G) → a.den B.den → ℕ`, since a ground type of D
has no length until an encoding is chosen. The laws of `pure` and of sequencing hold for every
sizing. The law of the coproduct needs a sizing in which injecting a value into a sum keeps its
size or adds one, the size of a tag (`IsSumSize`). The largest leaf of data is such a sizing
(`LeafRepr.isSumSize_leafMaxData`), and so is the length of an encoding that adds a tag bit to each
value of a sum.

## The grades form a monoid

The grades form an additive monoid that is not commutative (`SizeGrade.instAddMonoid`). The sum is
diagrammatic: `g₁ + g₂` is the grade of an arrow at `g₁` followed by an arrow at `g₂`. Its time is
the time of `g₁` plus the time of `g₂` at the size of what `g₁` returns, and its size is the size
of `g₂` at that size: `(g₁ + g₂).time n = g₁.time n + g₂.time (g₁.size n)` and
`(g₁ + g₂).size n = g₂.size (g₁.size n)`. Its unit `0` has time `0` and size the identity. The
sizes compose as functions, and they act on the times by precomposition. The grades are ordered
pointwise, and the sum is monotone in both arguments (`add_le_add`), since the times and sizes are
monotone.

The step of a `letE` is the grade `SizeGrade.step k`: time `k` and size the identity.

## The laws

With a bound `π.step ≤ k` on the step price:

* `GradedRealizer.pure`: `pure` at the grade `0`, realized by the variable.
* `GradedRealizer.bind`: Kleisli composition at `g₁ + step k + g₂`, whose time is
  `g₁.time n + k + g₂.time (g₁.size n)` and whose size is `g₂.size (g₁.size n)`. The proof bounds
  the cost of the second realizer at the size of each result of the first, and so uses that
  `g₂.time` is monotone; the size uses that `g₂.size` is monotone.
* `GradedRealizer.mapSum`: the coproduct at `SizeGrade.case k g₁ g₂`, with time
  `max (g₁.time n) (g₂.time n) + k` and size `max (g₁.size n) (g₂.size n) + 1`, for a sizing with
  `IsSumSize`. Each side is read at the size of the injected input, which is at least the size of
  its payload, so the proof uses that all four functions are monotone.
* `GradedRealizer.relax`: a realizer at a grade is one at every larger grade.

With free steps, `k = 0` and `step 0 = 0`, so the composite is at `g₁ + g₂`. The arrows admissible
at each grade then contain the identities at the grade `0`, and Kleisli composition adds their
grades in the order the arrows run. So they form a category graded by the monoid of grades.

A step price above zero breaks the unit. `pure` followed by an arrow at `g` is at `step k + g`,
which is larger than `g`. No grade `e` is a unit for the composite `g₁ + step k + g₂`, since
`e + step k ≠ 0` (`SizeGrade.add_step_ne_zero`). The arrows admissible at each grade are still
closed under Kleisli composition, at the associative sum `g₁ + step k + g₂`, but that composite has
no unit.

Composing the times without the sizes, at `g₁.time n + k + g₂.time n`, is not a law: the second
arrow runs on the result of the first, which may be larger than the input. The regression in
`PolyFunTest/IPFunctor/Scoped/CostD/GradedTimeAdm.lean` gives a composite whose cost exceeds that
bound at every non-empty input and equals the grade of `GradedRealizer.bind`.

A realizer at a grade whose time is bounded by `n` is one at time `n`
(`GradedRealizer.toTimeRealizer`). The reverse needs a bound on the sizes of the results, which a
`TimeRealizer` does not record.

## Main definitions

* `IPFunctor.CostD.SizeGrade`: a time and a size, monotone functions of the size of the input,
  with the monoid of grades and its pointwise order.
* `IPFunctor.CostD.SizeGrade.step`, `IPFunctor.CostD.SizeGrade.case`: the grades of a step and of
  a `case`.
* `IPFunctor.CostD.IsSumSize`: sizings in which an injection into a sum adds at most one.
* `IPFunctor.CostD.GradedRealizer`, `IPFunctor.CostD.GradedTimeAdm`: realizers and admissibility
  at a grade.

## Main statements

* `IPFunctor.CostD.GradedRealizer.pure`, `IPFunctor.CostD.GradedRealizer.bind`,
  `IPFunctor.CostD.GradedRealizer.mapSum`, `IPFunctor.CostD.gradedTimeAdm_pure`,
  `IPFunctor.CostD.gradedTimeAdm_bind`, `IPFunctor.CostD.gradedTimeAdm_mapSum`: the graded laws.
* `IPFunctor.CostD.SizeGrade.add_step_ne_zero`: a step of positive price leaves the composite of
  grades without a unit.
* `IPFunctor.CostD.LeafRepr.isSumSize_leafMaxData`: the largest leaf of data is a sizing for the
  coproduct.

## Provenance

`SizeGrade`, its zero, its sum and its order are taken from CatCrypt-core
(https://github.com/spitters/CatCrypt-core), `CatCryptCore/Crypto/CostDoubleSize.lean` at commit
`6055c8d3c9d950c2af7c9abadcd62f062d5e8a01`, Copyright (c) 2026 CatCrypt Contributors, released
under the MIT license; the notice is reproduced in `LICENSES/CatCrypt-MIT.txt`. CatCrypt-core
orders the grades by a preorder; the partial order here has the same `≤`. There the grades grade a
category of sized types with step counts; here they grade the realizers of D.

The realizers extend those of CatCrypt-core's time admissibility, ported in
`PolyFun/IPFunctor/Scoped/CostD/TimeAdm.lean`, which keeps a constant bound because its cost does
not track the sizes of results. A realizer here carries a bound on those sizes
(`GradedRealizer.size_le`), which is what the time of a composite reads.
-/

public section

universe v

namespace IPFunctor.CostD

open IPFunctor.ScopedSignature PFunctor

/-! ## Grades -/

/-- A size-relative grade: a bound on the time and a bound on the size of the output, both
monotone functions of the size of the input. -/
@[ext]
structure SizeGrade where
  /-- The time bound at an input size. -/
  time : ℕ → ℕ
  /-- The bound on the output size at an input size. -/
  size : ℕ → ℕ
  /-- The time bound is monotone. -/
  time_mono : Monotone time
  /-- The size bound is monotone. -/
  size_mono : Monotone size

namespace SizeGrade

/-- The grade of `pure`: no time, and a result of the size of the input. -/
instance instZero : Zero SizeGrade := ⟨⟨fun _ => 0, _root_.id, monotone_const, monotone_id⟩⟩

/-- Sequencing: the second time bound is read at the output size of the first. -/
instance instAdd : Add SizeGrade :=
  ⟨fun a b => ⟨fun n => a.time n + b.time (a.size n), fun n => b.size (a.size n),
    fun _ _ h => Nat.add_le_add (a.time_mono h) (b.time_mono (a.size_mono h)),
    fun _ _ h => b.size_mono (a.size_mono h)⟩⟩

@[simp] theorem zero_time (n : ℕ) : (0 : SizeGrade).time n = 0 :=
  rfl

@[simp] theorem zero_size (n : ℕ) : (0 : SizeGrade).size n = n :=
  rfl

@[simp] theorem add_time (g₁ g₂ : SizeGrade) (n : ℕ) :
    (g₁ + g₂).time n = g₁.time n + g₂.time (g₁.size n) :=
  rfl

@[simp] theorem add_size (g₁ g₂ : SizeGrade) (n : ℕ) :
    (g₁ + g₂).size n = g₂.size (g₁.size n) :=
  rfl

/-- The size-relative grades under sequencing, a monoid that is not commutative. -/
instance instAddMonoid : AddMonoid SizeGrade where
  add_assoc _ _ _ := by
    ext n
    · exact Nat.add_assoc _ _ _
    · rfl
  zero_add _ := by
    ext n
    · exact Nat.zero_add _
    · rfl
  add_zero _ := by
    ext n
    · rfl
    · rfl
  nsmul := nsmulRec

/-- The pointwise order, in the time and in the size. -/
instance instPartialOrder : PartialOrder SizeGrade where
  le a b := (∀ n, a.time n ≤ b.time n) ∧ ∀ n, a.size n ≤ b.size n
  le_refl _ := ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  le_trans _ _ _ h h' := ⟨fun n => (h.1 n).trans (h'.1 n), fun n => (h.2 n).trans (h'.2 n)⟩
  le_antisymm _ _ h h' := SizeGrade.ext (funext fun n => le_antisymm (h.1 n) (h'.1 n))
    (funext fun n => le_antisymm (h.2 n) (h'.2 n))

theorem le_def {g g' : SizeGrade} :
    g ≤ g' ↔ (∀ n, g.time n ≤ g'.time n) ∧ ∀ n, g.size n ≤ g'.size n :=
  Iff.rfl

instance instAddLeftMono : AddLeftMono SizeGrade :=
  ⟨fun g _ _ h => le_def.2 ⟨fun n => Nat.add_le_add_left ((le_def.1 h).1 (g.size n)) _,
    fun n => (le_def.1 h).2 (g.size n)⟩⟩

instance instAddRightMono : AddRightMono SizeGrade :=
  ⟨fun g _ _ h => le_def.2 ⟨fun n => Nat.add_le_add ((le_def.1 h).1 n)
    (g.time_mono ((le_def.1 h).2 n)), fun n => g.size_mono ((le_def.1 h).2 n)⟩⟩

/-- The grade of a step of price at most `k`: time `k`, and a result of the size of the input. -/
@[expose] def step (k : ℕ) : SizeGrade :=
  ⟨fun _ => k, _root_.id, monotone_const, monotone_id⟩

@[simp] theorem step_time (k n : ℕ) : (step k).time n = k :=
  rfl

@[simp] theorem step_size (k n : ℕ) : (step k).size n = n :=
  rfl

@[simp] theorem step_zero : step 0 = 0 :=
  rfl

/-- A step of positive price has no inverse on the left: the time of `e + step k` is at least `k`.
So no grade is a unit for the composite `g₁ + step k + g₂`, which at `g₁ = e` and `g₂ = 0` would
need `e + step k = 0`. -/
theorem add_step_ne_zero {k : ℕ} (hk : k ≠ 0) (e : SizeGrade) : e + step k ≠ 0 := fun h => by
  have := congrArg (fun g : SizeGrade => g.time 0) h
  simp only [add_time, step_time, zero_time] at this
  omega

/-- The grade of a `case` on a sum, with a step of price at most `k`, of two arrows at `g₁` and
`g₂`: the larger time plus `k`, and the larger size plus one, the size of a tag. -/
@[expose] def case (k : ℕ) (g₁ g₂ : SizeGrade) : SizeGrade :=
  ⟨fun n => max (g₁.time n) (g₂.time n) + k, fun n => max (g₁.size n) (g₂.size n) + 1,
    fun _ _ h => Nat.add_le_add_right (max_le_max (g₁.time_mono h) (g₂.time_mono h)) _,
    fun _ _ h => Nat.add_le_add_right (max_le_max (g₁.size_mono h) (g₂.size_mono h)) _⟩

@[simp] theorem case_time (k : ℕ) (g₁ g₂ : SizeGrade) (n : ℕ) :
    (case k g₁ g₂).time n = max (g₁.time n) (g₂.time n) + k :=
  rfl

@[simp] theorem case_size (k : ℕ) (g₁ g₂ : SizeGrade) (n : ℕ) :
    (case k g₁ g₂).size n = max (g₁.size n) (g₂.size n) + 1 :=
  rfl

end SizeGrade

/-! ## Sizes of data -/

variable {B : Ground.{0}} {E : Effect B}

/-- A sizing of the data of first-order arities in which injecting a value into a sum keeps its size
or adds one, the size of a tag. -/
structure IsSumSize (sz : (a : FOTy B.G) → a.den B.den → ℕ) : Prop where
  /-- A left payload is no larger than its injection. -/
  le_inl : ∀ (a b : FOTy B.G) (x : a.den B.den), sz a x ≤ sz (.sum a b) (Sum.inl x)
  /-- A left injection is at most one larger than its payload. -/
  inl_le : ∀ (a b : FOTy B.G) (x : a.den B.den), sz (.sum a b) (Sum.inl x) ≤ sz a x + 1
  /-- A right payload is no larger than its injection. -/
  le_inr : ∀ (a b : FOTy B.G) (y : b.den B.den), sz b y ≤ sz (.sum a b) (Sum.inr y)
  /-- A right injection is at most one larger than its payload. -/
  inr_le : ∀ (a b : FOTy B.G) (y : b.den B.den), sz (.sum a b) (Sum.inr y) ≤ sz b y + 1

/-- The largest leaf of data, under the representations of a step class, is a sizing for the
coproduct: the largest leaf of an injected value is that of its payload. -/
theorem LeafRepr.isSumSize_leafMaxData {C : StepClass.{0, v}} [C.HasSize] (ρ : LeafRepr C B) :
    IsSumSize ρ.leafMaxData where
  le_inl _ _ _ := le_rfl
  inl_le _ _ _ := Nat.le_succ _
  le_inr _ _ _ := le_rfl
  inr_le _ _ _ := Nat.le_succ _

/-! ## The evaluator and the denotation on data -/

section Data

variable (π : Price B ℕ∞) {Γ : List (Ty B.G)} {b : FOTy B.G}

/-- The values of the evaluator with its ticks erased and of the denotation have the same data, in
related environments. -/
private theorem map_toData_erase_eval (t : Tm E Γ b.toTy)
    {η : Env (Val B (Ticked E.toPFunctor ℕ∞)) Γ} {ζ : Env (Val B E.toPFunctor) Γ}
    (hη : Env.LiftRel (VRel E ℕ∞) η ζ) :
    Val.toData b <$> erase (t.eval π η) = Val.toData b <$> t.den ζ := by
  have h := ((Tm.eval_erase_rel π t hη).mono fun _ _ h => vRel_toTy_iff.mp h).bind
    (S := fun v d => Val.toData b v = d) (f := Pure.pure)
    (g := fun w => Pure.pure (Val.toData b w)) fun _ _ h => .pure h
  rw [freeRel_graph_iff, PFunctor.FreeM.bind_pure] at h
  exact h.trans (PFunctor.FreeM.bind_pure_comp _ _)

/-- A demonic postcondition on the data of the results of the evaluator, along the answers of
`allowsLeft allows`, is one on the denotation read back as data, along the answers of `allows`. -/
private theorem wpFold_eval_toData_iff (allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop)
    (t : Tm E Γ b.toTy) {η : Env (Val B (Ticked E.toPFunctor ℕ∞)) Γ}
    {ζ : Env (Val B E.toPFunctor) Γ} (hη : Env.LiftRel (VRel E ℕ∞) η ζ)
    (post : b.den B.den → Prop) :
    FreeM.wpFold (OpSpec.demonicUnder (allowsLeft allows)) (t.eval π η)
        (fun v => post (Val.toData b v)) ↔
      FreeM.wpFold (OpSpec.demonicUnder allows) (Val.toData b <$> t.den ζ) post := by
  rw [wpFold_demonicUnder_erase, ← map_toData_erase_eval π t hη, FreeM.wpFold_map]

/-- The environments of one input for the evaluator and the denotation are related. -/
private theorem liftRel_inputEnv {a : FOTy B.G} (x : a.den B.den) :
    Env.LiftRel (VRel E ℕ∞) (inputEnv x) (inputEnv x) :=
  (Env.liftRel_empty _).cons (vRel_ofData a x)

end Data

/-! ## Realizers at a grade -/

/-- A realizer of the arrow `f` at the grade `g`, for the sizing `sz`: a term of the first-order
fragment in a context of one variable. Its evaluation at an input `x` costs at most
`g.time (sz a x)` over the answers `allows` admits, with the prices `π` and the call charges `q`.
Its denotation, read back as data, is `f`. Each result of `f x` along the answers `allows` admits
has size at most `g.size (sz a x)`. -/
structure GradedRealizer (sz : (a : FOTy B.G) → a.den B.den → ℕ) (π : Price B ℕ∞)
    (q : E.toPFunctor.A → ℕ∞) (allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop)
    {a b : FOTy B.G} (g : SizeGrade)
    (f : a.den B.den → PFunctor.FreeM E.toPFunctor (b.den B.den)) where
  /-- The term, in the context of one variable. -/
  body : Tm E [a.toTy] b.toTy
  /-- The term is in the first-order fragment. -/
  firstOrder : body.FirstOrder
  /-- The evaluation at `x` costs at most the time of the grade at the size of `x`. -/
  cost_le : ∀ x,
    FreeM.costUnder (Sum.elim q id) (allowsLeft allows) (body.eval π (inputEnv x)) ≤
      g.time (sz a x)
  /-- The denotation, read back as data, is `f`. -/
  den_eq : ∀ x, Val.toData b <$> body.den (inputEnv x) = f x
  /-- Every result of `f x` along the allowed answers has size at most the size of the grade at
  the size of `x`. -/
  size_le : ∀ x, ∀ y ∈ (f x).reachableUnder allows, sz b y ≤ g.size (sz a x)

/-- Admissibility at the grade `g`: a term of the first-order fragment realizes `f` at `g`. -/
@[expose] def GradedTimeAdm (sz : (a : FOTy B.G) → a.den B.den → ℕ) (π : Price B ℕ∞)
    (q : E.toPFunctor.A → ℕ∞) (allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop)
    {a b : FOTy B.G} (g : SizeGrade)
    (f : a.den B.den → PFunctor.FreeM E.toPFunctor (b.den B.den)) : Prop :=
  Nonempty (GradedRealizer sz π q allows g f)

namespace GradedRealizer

variable {sz : (a : FOTy B.G) → a.den B.den → ℕ} {π : Price B ℕ∞} {q : E.toPFunctor.A → ℕ∞}
  {allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop} {a b c d : FOTy B.G}
  {g g' g₁ g₂ : SizeGrade}

/-- A realizer at a grade is one at every larger grade. -/
def relax {f : a.den B.den → PFunctor.FreeM E.toPFunctor (b.den B.den)}
    (r : GradedRealizer sz π q allows g f) (h : g ≤ g') : GradedRealizer sz π q allows g' f :=
  { r with
    cost_le := fun x => (r.cost_le x).trans (Nat.cast_le.2 ((SizeGrade.le_def.1 h).1 _))
    size_le := fun x y hy => (r.size_le x y hy).trans ((SizeGrade.le_def.1 h).2 _) }

/-- A realizer at a grade whose time is at most `n` at every size is a realizer at time `n`. -/
def toTimeRealizer {f : a.den B.den → PFunctor.FreeM E.toPFunctor (b.den B.den)}
    (r : GradedRealizer sz π q allows g f) {n : ℕ} (h : ∀ m, g.time m ≤ n) :
    TimeRealizer π q allows n f where
  body := r.body
  firstOrder := r.firstOrder
  cost_le x := (r.cost_le x).trans (Nat.cast_le.2 (h _))
  den_eq := r.den_eq

variable (sz π q allows) in
/-- The realizer `x` of `pure`, at the grade `0`. -/
@[expose] def pure (a : FOTy B.G) :
    GradedRealizer sz π q allows (a := a) (b := a) 0
      fun x => (Pure.pure x : PFunctor.FreeM _ _) where
  body := Tm.var .zero
  firstOrder := .var _
  cost_le _ := by simp
  den_eq x := by simp [Tm.den_var, inputEnv]
  size_le x y hy := by
    rw [FreeM.reachableUnder_pure, Set.mem_singleton_iff] at hy
    rw [hy, SizeGrade.zero_size]

/-- The realizer `letE f₁ (f₂ x)` of the Kleisli composite, at the grade `g₁ + step k + g₂`, for a
bound `k` on the step price: the time of `f₁`, the step of the `letE`, and the time of `f₂` at the
size of the result of `f₁`. -/
@[expose] def bind {f₁ : a.den B.den → PFunctor.FreeM E.toPFunctor (b.den B.den)}
    {f₂ : b.den B.den → PFunctor.FreeM E.toPFunctor (c.den B.den)}
    (r₁ : GradedRealizer sz π q allows g₁ f₁) (r₂ : GradedRealizer sz π q allows g₂ f₂) {k : ℕ}
    (hk : π.step ≤ k) :
    GradedRealizer sz π q allows (g₁ + SizeGrade.step k + g₂) fun x => f₁ x >>= f₂ where
  body := Tm.letE r₁.body (r₂.body.rename fun _ x => x.appendLeft [a.toTy])
  firstOrder := .letE (FOTy.firstOrder_toTy b) r₁.firstOrder (r₂.firstOrder.rename _)
  cost_le x := by
    rw [Tm.eval_letE]
    have hI : FreeM.wpFold (OpSpec.demonicUnder (allowsLeft allows)) (r₁.body.eval π (inputEnv x))
        fun v => sz b (Val.toData b v) ≤ g₁.size (sz a x) := by
      refine (wpFold_eval_toData_iff π allows r₁.body (liftRel_inputEnv x)
        fun y => sz b y ≤ g₁.size (sz a x)).2 ?_
      rw [r₁.den_eq]
      exact (FreeM.leavesSatisfyUnder_iff_forall_reachable _ _ _).2 (r₁.size_le x)
    refine (FreeM.costUnder_bind_le_of_wpFold hI).trans ?_
    change _ ≤ ((g₁.time (sz a x) + k + g₂.time (g₁.size (sz a x)) : ℕ) : ℕ∞)
    push_cast
    rw [add_assoc]
    refine add_le_add (r₁.cost_le x) (iSup₂_le fun v hv => ?_)
    rw [costUnder_tick_bind, Tm.eval_rename, rename_appendLeft_cons_eq_inputEnv]
    exact add_le_add (by exact_mod_cast hk)
      ((r₂.cost_le _).trans (Nat.cast_le.2 (g₂.time_mono hv)))
  den_eq x := by
    rw [Tm.den_letE, ← r₁.den_eq x, map_bind, bind_map_left]
    refine congrArg (r₁.body.den (inputEnv x) >>= ·) (funext fun v => ?_)
    rw [Tm.den_rename, rename_appendLeft_cons_eq_inputEnv, r₂.den_eq]
  size_le x z hz := by
    rw [FreeM.reachableUnder_bind, Set.mem_iUnion₂] at hz
    obtain ⟨y, hy, hz⟩ := hz
    exact (r₂.size_le y z hz).trans (g₂.size_mono (r₁.size_le x y hy))

/-- The realizer `case x (inl (f₁ x)) (inr (f₂ x))` of the coproduct, at the grade
`SizeGrade.case k g₁ g₂`, for a bound `k` on the step price and a sizing in which an injection
into a sum adds at most one. -/
@[expose] def mapSum (hsz : IsSumSize sz)
    {f₁ : a.den B.den → PFunctor.FreeM E.toPFunctor (b.den B.den)}
    {f₂ : c.den B.den → PFunctor.FreeM E.toPFunctor (d.den B.den)}
    (r₁ : GradedRealizer sz π q allows g₁ f₁) (r₂ : GradedRealizer sz π q allows g₂ f₂) {k : ℕ}
    (hk : π.step ≤ k) :
    GradedRealizer sz π q allows (a := .sum a c) (b := .sum b d) (SizeGrade.case k g₁ g₂)
      (Sum.elim (fun x => Sum.inl <$> f₁ x) fun y => Sum.inr <$> f₂ y) where
  body := Tm.case (Tm.var .zero) (Tm.inl (r₁.body.rename fun _ x => x.appendLeft _))
    (Tm.inr (r₂.body.rename fun _ x => x.appendLeft _))
  firstOrder := .case (FOTy.firstOrder_toTy a) (FOTy.firstOrder_toTy c) (.var _)
    (.inl (FOTy.firstOrder_toTy d) (r₁.firstOrder.rename _))
    (.inr (FOTy.firstOrder_toTy b) (r₂.firstOrder.rename _))
  cost_le x := by
    rw [Tm.eval_case, Tm.eval_var, pure_bind, costUnder_tick_bind, SizeGrade.case_time,
      Nat.cast_add, add_comm _ (k : ℕ∞)]
    refine add_le_add (by exact_mod_cast hk) ?_
    rcases x with y | y
    · change FreeM.costUnder _ _ (Tm.eval π (Tm.inl _) (Env.cons (Val.ofData a y) _)) ≤ _
      rw [Tm.eval_inl]
      refine (FreeM.costUnder_bind_le_of_wpFold
        (FreeM.wpFold_demonicUnder_of_forall _ (post := fun _ => True) (fun _ => trivial) _)).trans
        ?_
      rw [Tm.eval_rename, rename_appendLeft_cons_eq_inputEnv, Val.toData_ofData]
      refine (add_le_add (r₁.cost_le y) (iSup₂_le (a := 0) fun _ _ => by simp)).trans
        ?_
      rw [add_zero, Nat.cast_le]
      exact (g₁.time_mono (hsz.le_inl a c y)).trans (le_max_left _ _)
    · change FreeM.costUnder _ _ (Tm.eval π (Tm.inr _) (Env.cons (Val.ofData c y) _)) ≤ _
      rw [Tm.eval_inr]
      refine (FreeM.costUnder_bind_le_of_wpFold
        (FreeM.wpFold_demonicUnder_of_forall _ (post := fun _ => True) (fun _ => trivial) _)).trans
        ?_
      rw [Tm.eval_rename, rename_appendLeft_cons_eq_inputEnv, Val.toData_ofData]
      refine (add_le_add (r₂.cost_le y) (iSup₂_le (a := 0) fun _ _ => by simp)).trans
        ?_
      rw [add_zero, Nat.cast_le]
      exact (g₂.time_mono (hsz.le_inr a c y)).trans (le_max_right _ _)
  den_eq x := by
    rw [Tm.den_case, Tm.den_var, pure_bind]
    rcases x with y | y
    · change Val.toData (.sum b d) <$> Tm.den (Tm.inl _) (Env.cons (Val.ofData a y) _) =
        Sum.inl <$> f₁ y
      rw [Tm.den_inl, Tm.den_rename, rename_appendLeft_cons_eq_inputEnv, Val.toData_ofData,
        ← r₁.den_eq y, map_bind, Functor.map_map]
      exact (bind_pure_comp _ _).trans rfl
    · change Val.toData (.sum b d) <$> Tm.den (Tm.inr _) (Env.cons (Val.ofData c y) _) =
        Sum.inr <$> f₂ y
      rw [Tm.den_inr, Tm.den_rename, rename_appendLeft_cons_eq_inputEnv, Val.toData_ofData,
        ← r₂.den_eq y, map_bind, Functor.map_map]
      exact (bind_pure_comp _ _).trans rfl
  size_le x z hz := by
    rcases x with y | y
    · change z ∈ (Sum.inl <$> f₁ y).reachableUnder allows at hz
      rw [FreeM.reachableUnder_functorMap] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact (hsz.inl_le b d w).trans (Nat.add_le_add_right ((r₁.size_le y w hw).trans
        ((g₁.size_mono (hsz.le_inl a c y)).trans (le_max_left _ _))) 1)
    · change z ∈ (Sum.inr <$> f₂ y).reachableUnder allows at hz
      rw [FreeM.reachableUnder_functorMap] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact (hsz.inr_le b d w).trans (Nat.add_le_add_right ((r₂.size_le y w hw).trans
        ((g₂.size_mono (hsz.le_inr a c y)).trans (le_max_right _ _))) 1)

end GradedRealizer

/-! ## Admissibility at a grade -/

section Laws

variable {sz : (a : FOTy B.G) → a.den B.den → ℕ} {π : Price B ℕ∞} {q : E.toPFunctor.A → ℕ∞}
  {allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop} {a b c d : FOTy B.G}
  {g g' g₁ g₂ : SizeGrade} {k : ℕ}
  {f₁ : a.den B.den → PFunctor.FreeM E.toPFunctor (b.den B.den)}

theorem GradedTimeAdm.mono (h : GradedTimeAdm sz π q allows g f₁) (hg : g ≤ g') :
    GradedTimeAdm sz π q allows g' f₁ :=
  h.elim fun r => ⟨r.relax hg⟩

variable (sz π q allows) in
theorem gradedTimeAdm_pure (a : FOTy B.G) :
    GradedTimeAdm sz π q allows (a := a) 0 fun x => (pure x : PFunctor.FreeM _ _) :=
  ⟨GradedRealizer.pure sz π q allows a⟩

theorem gradedTimeAdm_bind {f₂ : b.den B.den → PFunctor.FreeM E.toPFunctor (c.den B.den)}
    (h₁ : GradedTimeAdm sz π q allows g₁ f₁) (h₂ : GradedTimeAdm sz π q allows g₂ f₂)
    (hk : π.step ≤ k) :
    GradedTimeAdm sz π q allows (g₁ + SizeGrade.step k + g₂) fun x => f₁ x >>= f₂ :=
  h₁.elim fun r₁ => h₂.elim fun r₂ => ⟨r₁.bind r₂ hk⟩

theorem gradedTimeAdm_mapSum (hsz : IsSumSize sz)
    {f₂ : c.den B.den → PFunctor.FreeM E.toPFunctor (d.den B.den)}
    (h₁ : GradedTimeAdm sz π q allows g₁ f₁) (h₂ : GradedTimeAdm sz π q allows g₂ f₂)
    (hk : π.step ≤ k) :
    GradedTimeAdm sz π q allows (a := .sum a c) (b := .sum b d) (SizeGrade.case k g₁ g₂)
      (Sum.elim (fun x => Sum.inl <$> f₁ x) fun y => Sum.inr <$> f₂ y) :=
  h₁.elim fun r₁ => h₂.elim fun r₂ => ⟨r₁.mapSum hsz r₂ hk⟩

end Laws

end IPFunctor.CostD
