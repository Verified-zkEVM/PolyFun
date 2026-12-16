/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters, Devon Tuma
-/

module

public import PolyFun.IPFunctor.Scoped.CostD.FirstOrderValue
public import PolyFun.IPFunctor.Scoped.CostD.Uses
public import PolyFun.IPFunctor.Scoped.Size
import PolyFun.IPFunctor.Scoped.CostD.CompileBridge
import PolyFun.IPFunctor.Scoped.CostD.Unfold
import Mathlib.Algebra.BigOperators.Fin

/-!
# Time admissibility over D

A Kleisli arrow `f : a.den B.den → FreeM E.toPFunctor (b.den B.den)` between the data of two
first-order arities is admissible at time `n` (`TimeAdm π q allows n f`) when a term of D realizes
it (`TimeRealizer`): a term of the first-order fragment in the context `[a.toTy]` whose evaluation
costs at most `n` at every input, and whose denotation, read back as data, is `f`. The cost is
taken over the answers that `allows` admits, with a step and each primitive priced by `π` and each
call charged `q`. `SizedTimeAdm π q allows n s f` asks moreover that the term have at most `s`
nodes (`Term.nodeCount`).

The bound `n` is one number for all inputs, not a function of the size of the input. A bound in the
input size would require, for a sequence, a bound on the size of what the first arrow returns, which
the cost of D does not track. In CatCrypt-core, whose prices grow with the bit lengths of the
arguments of a primitive, an arrow admissible at a constant time therefore reads only a bounded part
of a large input at an unbounded type. Here the prices are a parameter, so what a constant time
bounds depends on them: prices that cover the length of each primitive's result, as the compilation
to machines asks, bound the length of every result of a primitive, but not of the input.

## Relation to CatCrypt-core's time admissibility

CatCrypt-core's realizer is a closed term `t : Tm [] (.arr a b)` that evaluates without effects to
a closure, at a cost `evalCost + 1 + callCost ≤ n` that counts evaluating `t`, the β-step of the
application and the call. Its `TimeRealizer.ofBody` builds one from a body of cost at most `B` as
`λx. body`, at time `B + 1`. Here the realizer is the body itself. The closure `λx. body` evaluates
at no cost, and applying it costs one step and the body (`TimeRealizer.costUnder_applyLam_le`), so a
realizer at time `n` gives one of CatCrypt-core's form at time `π.step + n`. The body is in the
first-order fragment (`Tm.FirstOrder`: no application, and an abstraction only as the body of an
`iter`), the fragment that the compilation to machines covers
(`Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le`). A realizer of CatCrypt-core may be any
closed term, including higher-order ones.

The port of D brings four more differences. Prices are a parameter `π`, where CatCrypt-core charges
one unit per β-step and branch and a primitive `Prim.cost` of its argument, logarithmic in the bit
lengths on `ℕ`. A call is charged `q`, where CatCrypt-core charges one unit per effect node. The
cost is taken over the answers `allows` admits, so that it can be read over the answers a handler
can give; `allows := fun _ _ => True` is CatCrypt-core's worst case over all answers. The meaning is
the denotation `Tm.den`, a free program over the interface of the calls that a handler runs later,
where CatCrypt-core's is a computation with the oracle answered. And the size `Term.nodeCount`
counts a literal as one node, where CatCrypt-core charges it by its length in bits: a ground type of
D here has no length until an encoding is chosen.

## The graded laws

The laws of CatCrypt-core's time admissibility hold in graded form, with a bound `π.step ≤ k` on the
step price in place of its unit steps:

* `timeAdm_pure`: `pure` at time `0` and size `1`, realized by the variable. CatCrypt-core's
  realizer `λx. x` takes time `1`, the β-step of the application.
* `timeAdm_bind`: Kleisli composition at the sum of the times plus `k`, the step of the `letE` that
  binds the first result, and at the sum of the sizes plus `1` (CatCrypt-core: `n + m + 3`).
* `timeAdm_mapSum`: the coproduct at the maximum of the times plus `k`, the step of the `case`, and
  at the sum of the sizes plus `4` (CatCrypt-core: `max n m + 2`).

Time adds under sequencing and takes the maximum under branching, while size adds under both, so,
as in CatCrypt-core, the two grades stay separate. `TimeAdm.mono` and `SizedTimeAdm.mono` weaken
the grades.

CatCrypt-core's polynomial-time families, one term per value of a parameter, are not ported. A
fixed term of the fragment whose cost is polynomial in its input, possibly reading a parameter as
its counter, is the subject of `Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le`.

## Main definitions

* `IPFunctor.CostD.inputEnv`: the environment of one input of a first-order arity.
* `IPFunctor.CostD.TimeRealizer`: a term of the first-order fragment realizing an arrow at a time.
* `IPFunctor.CostD.TimeAdm`, `IPFunctor.CostD.SizedTimeAdm`: admissibility at a time, and at a time
  and a number of nodes.

## Main statements

* `IPFunctor.CostD.TimeRealizer.costUnder_applyLam_le`: applying the closure `λx. body` costs at
  most one step more than the body.
* `IPFunctor.CostD.timeAdm_pure`, `IPFunctor.CostD.timeAdm_bind`, `IPFunctor.CostD.timeAdm_mapSum`,
  `IPFunctor.CostD.sizedTimeAdm_pure`, `IPFunctor.CostD.sizedTimeAdm_bind`,
  `IPFunctor.CostD.sizedTimeAdm_mapSum`: the graded laws.

## Provenance

The definitions and the laws are ported from CatCrypt-core
(https://github.com/spitters/CatCrypt-core), `CatCryptCore/Complexity/D/TimeAdm.lean` and
`CatCryptCore/Complexity/D/Size.lean` at commit `d8ceafb2b9f7593ff891377bf8a2441a75fe4612`,
Copyright (c) 2026 CatCrypt Contributors, released under the MIT license; the notice is reproduced
in `LICENSES/CatCrypt-MIT.txt`.
-/

public section

namespace IPFunctor.CostD

open IPFunctor.ScopedSignature PFunctor

variable {B : Ground.{0}} {E : Effect B}

/-- The environment of a term with one input of a first-order arity. -/
@[expose] def inputEnv {Q : PFunctor.{0, 0}} {a : FOTy B.G} (x : a.den B.den) :
    Env (Val B Q) [a.toTy] :=
  Env.cons (Val.ofData a x) Env.empty

/-- Keeping the variable of a one-variable context under a binder in front of it, and reading the
bound value there, gives the environment of the data of that value. -/
theorem rename_appendLeft_cons_eq_inputEnv {Q : PFunctor.{0, 0}} {b : FOTy B.G} {Γ : List (Ty B.G)}
    (v : Val B Q b.toTy) (η : Env (Val B Q) Γ) :
    Env.rename (fun _ x => x.appendLeft Γ) (Env.cons v η) = inputEnv (Val.toData b v) := by
  funext c x
  cases x with
  | zero => exact (Val.ofData_toData b v).symm
  | succ x => cases x

/-- A sequence costs at most its first part and a bound on every continuation. -/
private theorem costUnder_bind_le {P : PFunctor.{0, 0}} {α β : Type} {c : P.A → ℕ∞}
    {allows : (x : P.A) → P.B x → Prop} (x : PFunctor.FreeM P α) (k : α → PFunctor.FreeM P β)
    (w : ℕ∞) (h : ∀ v, FreeM.costUnder c allows (k v) ≤ w) :
    FreeM.costUnder c allows (x >>= k) ≤ FreeM.costUnder c allows x + w :=
  (FreeM.costUnder_bind_le_of_wpFold
    (FreeM.wpFold_demonicUnder_of_forall allows (post := fun _ => True) (fun _ => trivial) x)).trans
    (add_le_add le_rfl (iSup₂_le fun v _ => h v))

/-! ## Realizers -/

/-- A realizer of the arrow `f` at time `n`: a term of the first-order fragment in a context of one
variable, whose evaluation costs at most `n` at every input over the answers `allows` admits, with
the prices `π` and the call charges `q`, and whose denotation, read back as data, is `f`. -/
structure TimeRealizer (π : Price B ℕ∞) (q : E.toPFunctor.A → ℕ∞)
    (allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop) {a b : FOTy B.G} (n : ℕ)
    (f : a.den B.den → PFunctor.FreeM E.toPFunctor (b.den B.den)) where
  /-- The term, in the context of one variable. -/
  body : Tm E [a.toTy] b.toTy
  /-- The term is in the first-order fragment. -/
  firstOrder : body.FirstOrder
  /-- The evaluation costs at most `n` at every input. -/
  cost_le : ∀ x,
    FreeM.costUnder (Sum.elim q id) (allowsLeft allows) (body.eval π (inputEnv x)) ≤ n
  /-- The denotation, read back as data, is `f`. -/
  den_eq : ∀ x, Val.toData b <$> body.den (inputEnv x) = f x

/-- Admissibility at time `n`: a term of the first-order fragment realizes `f` at time `n`. -/
@[expose] def TimeAdm (π : Price B ℕ∞) (q : E.toPFunctor.A → ℕ∞)
    (allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop) {a b : FOTy B.G} (n : ℕ)
    (f : a.den B.den → PFunctor.FreeM E.toPFunctor (b.den B.den)) : Prop :=
  Nonempty (TimeRealizer π q allows n f)

/-- Admissibility at time `n` and size `s`: a realizer at time `n` whose term has at most `s`
nodes. -/
@[expose] def SizedTimeAdm (π : Price B ℕ∞) (q : E.toPFunctor.A → ℕ∞)
    (allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop) {a b : FOTy B.G} (n s : ℕ)
    (f : a.den B.den → PFunctor.FreeM E.toPFunctor (b.den B.den)) : Prop :=
  ∃ r : TimeRealizer π q allows n f, r.body.nodeCount ≤ s

namespace TimeRealizer

variable {π : Price B ℕ∞} {q : E.toPFunctor.A → ℕ∞}
  {allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop} {a b c d : FOTy B.G} {n m : ℕ}

/-- A realizer at time `n` is one at every larger time. -/
def relax {f : a.den B.den → PFunctor.FreeM E.toPFunctor (b.den B.den)}
    (r : TimeRealizer π q allows n f) (h : n ≤ m) : TimeRealizer π q allows m f :=
  { r with cost_le := fun x => (r.cost_le x).trans (by exact_mod_cast h) }

/-- Applying the closure of `λx. body` to an input costs at most one step more than the body: the
closure evaluates at no cost, and the application takes one step. This is the cost that
CatCrypt-core's realizers bound, here at most `π.step + n`. -/
theorem costUnder_applyLam_le {f : a.den B.den → PFunctor.FreeM E.toPFunctor (b.den B.den)}
    (r : TimeRealizer π q allows n f) (x : a.den B.den) :
    FreeM.costUnder (Sum.elim q id) (allowsLeft allows)
      ((Tm.lam r.body).eval π Env.empty >>= fun g =>
        tick π.step >>= fun _ => g (Val.ofData a x)) ≤ π.step + n := by
  rw [Tm.eval_lam, pure_bind, costUnder_tick_bind]
  exact add_le_add le_rfl (r.cost_le x)

/-! ## The graded laws -/

variable (π q allows) in
/-- The realizer `x` of `pure`, at time `0`. -/
@[expose] def pure (a : FOTy B.G) :
    TimeRealizer π q allows (a := a) (b := a) 0 fun x => (Pure.pure x : PFunctor.FreeM _ _) where
  body := Tm.var .zero
  firstOrder := .var _
  cost_le _ := by simp
  den_eq x := by simp [Tm.den_var, inputEnv]

/-- The realizer `letE f (g x)` of the Kleisli composite, at the sum of the times plus a bound `k`
on the step price: the step of the `letE` that binds the result of `f`. -/
@[expose] def bind {f : a.den B.den → PFunctor.FreeM E.toPFunctor (b.den B.den)}
    {g : b.den B.den → PFunctor.FreeM E.toPFunctor (c.den B.den)}
    (rf : TimeRealizer π q allows n f) (rg : TimeRealizer π q allows m g) {k : ℕ}
    (hk : π.step ≤ k) : TimeRealizer π q allows (n + k + m) fun x => f x >>= g where
  body := Tm.letE rf.body (rg.body.rename fun _ x => x.appendLeft [a.toTy])
  firstOrder := .letE (FOTy.firstOrder_toTy b) rf.firstOrder (rg.firstOrder.rename _)
  cost_le x := by
    rw [Tm.eval_letE]
    refine (costUnder_bind_le _ _ ((k + m : ℕ) : ℕ∞) fun v => ?_).trans ?_
    · rw [costUnder_tick_bind, Tm.eval_rename, rename_appendLeft_cons_eq_inputEnv]
      push_cast
      exact add_le_add hk (rg.cost_le _)
    · push_cast
      rw [add_assoc]
      exact add_le_add (rf.cost_le x) le_rfl
  den_eq x := by
    rw [Tm.den_letE, ← rf.den_eq x, map_bind, bind_map_left]
    refine congrArg (rf.body.den (inputEnv x) >>= ·) (funext fun v => ?_)
    rw [Tm.den_rename, rename_appendLeft_cons_eq_inputEnv, rg.den_eq]

/-- The realizer `case x (inl (f x)) (inr (g x))` of the coproduct, at the maximum of the times
plus a bound `k` on the step price: the step of the `case`. -/
@[expose] def mapSum {f : a.den B.den → PFunctor.FreeM E.toPFunctor (b.den B.den)}
    {g : c.den B.den → PFunctor.FreeM E.toPFunctor (d.den B.den)}
    (rf : TimeRealizer π q allows n f) (rg : TimeRealizer π q allows m g) {k : ℕ}
    (hk : π.step ≤ k) :
    TimeRealizer π q allows (a := .sum a c) (b := .sum b d) (max n m + k)
      (Sum.elim (fun x => Sum.inl <$> f x) fun y => Sum.inr <$> g y) where
  body := Tm.case (Tm.var .zero) (Tm.inl (rf.body.rename fun _ x => x.appendLeft _))
    (Tm.inr (rg.body.rename fun _ x => x.appendLeft _))
  firstOrder := .case (FOTy.firstOrder_toTy a) (FOTy.firstOrder_toTy c) (.var _)
    (.inl (FOTy.firstOrder_toTy d) (rf.firstOrder.rename _))
    (.inr (FOTy.firstOrder_toTy b) (rg.firstOrder.rename _))
  cost_le x := by
    rw [Tm.eval_case, Tm.eval_var, pure_bind, costUnder_tick_bind]
    push_cast
    rw [add_comm ((max n m : ℕ) : ℕ∞)]
    refine add_le_add hk ?_
    rcases x with y | y
    · change FreeM.costUnder _ _ (Tm.eval π (Tm.inl _) (Env.cons (Val.ofData a y) _)) ≤ _
      rw [Tm.eval_inl]
      refine (costUnder_bind_le _ _ 0 fun _ => by simp).trans ?_
      rw [add_zero, Tm.eval_rename, rename_appendLeft_cons_eq_inputEnv, Val.toData_ofData]
      exact (rf.cost_le y).trans (by exact_mod_cast le_max_left n m)
    · change FreeM.costUnder _ _ (Tm.eval π (Tm.inr _) (Env.cons (Val.ofData c y) _)) ≤ _
      rw [Tm.eval_inr]
      refine (costUnder_bind_le _ _ 0 fun _ => by simp).trans ?_
      rw [add_zero, Tm.eval_rename, rename_appendLeft_cons_eq_inputEnv, Val.toData_ofData]
      exact (rg.cost_le y).trans (by exact_mod_cast le_max_right n m)
  den_eq x := by
    rw [Tm.den_case, Tm.den_var, pure_bind]
    rcases x with y | y
    · change Val.toData (.sum b d) <$> Tm.den (Tm.inl _) (Env.cons (Val.ofData a y) _) =
        Sum.inl <$> f y
      rw [Tm.den_inl, Tm.den_rename, rename_appendLeft_cons_eq_inputEnv, Val.toData_ofData,
        ← rf.den_eq y, map_bind, Functor.map_map]
      exact (bind_pure_comp _ _).trans rfl
    · change Val.toData (.sum b d) <$> Tm.den (Tm.inr _) (Env.cons (Val.ofData c y) _) =
        Sum.inr <$> g y
      rw [Tm.den_inr, Tm.den_rename, rename_appendLeft_cons_eq_inputEnv, Val.toData_ofData,
        ← rg.den_eq y, map_bind, Functor.map_map]
      exact (bind_pure_comp _ _).trans rfl

/-- The realizer of `pure` has one node. -/
theorem nodeCount_pure : (TimeRealizer.pure π q allows a).body.nodeCount = 1 :=
  rfl

/-- The realizer of a composite has the nodes of both realizers and the `letE`. -/
theorem nodeCount_bind {f : a.den B.den → PFunctor.FreeM E.toPFunctor (b.den B.den)}
    {g : b.den B.den → PFunctor.FreeM E.toPFunctor (c.den B.den)}
    (rf : TimeRealizer π q allows n f) (rg : TimeRealizer π q allows m g) {k : ℕ}
    (hk : π.step ≤ k) :
    (rf.bind rg hk).body.nodeCount = rf.body.nodeCount + rg.body.nodeCount + 1 := by
  change 1 + Finset.sum (Finset.univ : Finset (Fin 2)) _ = _
  rw [Fin.sum_univ_two]
  exact (congrArg (fun t => 1 + (Term.nodeCount rf.body + t))
    (Term.nodeCount_rename (σ := signature E) _ rg.body)).trans (by omega)

/-- The realizer of a coproduct has the nodes of both realizers, the variable, the two injections
and the `case`. -/
theorem nodeCount_mapSum {f : a.den B.den → PFunctor.FreeM E.toPFunctor (b.den B.den)}
    {g : c.den B.den → PFunctor.FreeM E.toPFunctor (d.den B.den)}
    (rf : TimeRealizer π q allows n f) (rg : TimeRealizer π q allows m g) {k : ℕ}
    (hk : π.step ≤ k) :
    (rf.mapSum rg hk).body.nodeCount = rf.body.nodeCount + rg.body.nodeCount + 4 := by
  change 1 + Finset.sum (Finset.univ : Finset (Fin 3)) _ = _
  rw [Fin.sum_univ_three]
  change 1 + (1 + (1 + Finset.sum (Finset.univ : Finset (Fin 1))
      fun _ => Term.nodeCount (rf.body.rename _)) +
    (1 + Finset.sum (Finset.univ : Finset (Fin 1)) fun _ => Term.nodeCount (rg.body.rename _))) = _
  simp only [Finset.univ_unique, Finset.sum_singleton, Term.nodeCount_rename]
  omega

end TimeRealizer

/-! ## Admissibility -/

section Laws

variable {π : Price B ℕ∞} {q : E.toPFunctor.A → ℕ∞}
  {allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop} {a b c d : FOTy B.G} {n m s t k : ℕ}
  {f : a.den B.den → PFunctor.FreeM E.toPFunctor (b.den B.den)}

theorem TimeAdm.mono (h : TimeAdm π q allows n f) (hnm : n ≤ m) : TimeAdm π q allows m f :=
  h.elim fun r => ⟨r.relax hnm⟩

theorem SizedTimeAdm.timeAdm (h : SizedTimeAdm π q allows n s f) : TimeAdm π q allows n f :=
  h.elim fun r _ => ⟨r⟩

theorem SizedTimeAdm.mono (h : SizedTimeAdm π q allows n s f) (hnm : n ≤ m) (hst : s ≤ t) :
    SizedTimeAdm π q allows m t f :=
  h.elim fun r hr => ⟨r.relax hnm, hr.trans hst⟩

variable (π q allows) in
theorem timeAdm_pure (a : FOTy B.G) :
    TimeAdm π q allows (a := a) 0 fun x => (pure x : PFunctor.FreeM _ _) :=
  ⟨TimeRealizer.pure π q allows a⟩

variable (π q allows) in
theorem sizedTimeAdm_pure (a : FOTy B.G) :
    SizedTimeAdm π q allows (a := a) 0 1 fun x => (pure x : PFunctor.FreeM _ _) :=
  ⟨TimeRealizer.pure π q allows a, le_rfl⟩

theorem timeAdm_bind {g : b.den B.den → PFunctor.FreeM E.toPFunctor (c.den B.den)}
    (hf : TimeAdm π q allows n f) (hg : TimeAdm π q allows m g) (hk : π.step ≤ k) :
    TimeAdm π q allows (n + k + m) fun x => f x >>= g :=
  hf.elim fun rf => hg.elim fun rg => ⟨rf.bind rg hk⟩

theorem sizedTimeAdm_bind {g : b.den B.den → PFunctor.FreeM E.toPFunctor (c.den B.den)}
    (hf : SizedTimeAdm π q allows n s f) (hg : SizedTimeAdm π q allows m t g) (hk : π.step ≤ k) :
    SizedTimeAdm π q allows (n + k + m) (s + t + 1) fun x => f x >>= g := by
  obtain ⟨rf, hrf⟩ := hf
  obtain ⟨rg, hrg⟩ := hg
  exact ⟨rf.bind rg hk, by rw [TimeRealizer.nodeCount_bind]; omega⟩

theorem timeAdm_mapSum {g : c.den B.den → PFunctor.FreeM E.toPFunctor (d.den B.den)}
    (hf : TimeAdm π q allows n f) (hg : TimeAdm π q allows m g) (hk : π.step ≤ k) :
    TimeAdm π q allows (a := .sum a c) (b := .sum b d) (max n m + k)
      (Sum.elim (fun x => Sum.inl <$> f x) fun y => Sum.inr <$> g y) :=
  hf.elim fun rf => hg.elim fun rg => ⟨rf.mapSum rg hk⟩

theorem sizedTimeAdm_mapSum {g : c.den B.den → PFunctor.FreeM E.toPFunctor (d.den B.den)}
    (hf : SizedTimeAdm π q allows n s f) (hg : SizedTimeAdm π q allows m t g) (hk : π.step ≤ k) :
    SizedTimeAdm π q allows (a := .sum a c) (b := .sum b d) (max n m + k) (s + t + 4)
      (Sum.elim (fun x => Sum.inl <$> f x) fun y => Sum.inr <$> g y) := by
  obtain ⟨rf, hrf⟩ := hf
  obtain ⟨rg, hrg⟩ := hg
  exact ⟨rf.mapSum rg hk, by rw [TimeRealizer.nodeCount_mapSum]; omega⟩

end Laws

end IPFunctor.CostD
