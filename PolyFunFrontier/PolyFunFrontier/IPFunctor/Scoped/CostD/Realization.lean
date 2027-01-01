/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Probabilistic.Adaptive
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
-- frontier: CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

public import PolyFun.IPFunctor.Scoped.CostD.FirstOrderValue
public import PolyFun.IPFunctor.Scoped.CostD.TimeAdm
public import PolyFun.IPFunctor.Scoped.CostD.GradedTimeAdm
public import PolyFun.IPFunctor.Scoped.CostD.Uses
import PolyFun.IPFunctor.Scoped.CostD.Compile
import PolyFun.IPFunctor.Scoped.CostD.Restrict
public import PolyFun.PFunctor.Handler
public import CslibFrontier.Computability.Probabilistic.Adaptive
public import PolyFunFrontier.Realizability.MultiTape.Loop
import PolyFunFrontier.Realizability.Adequacy.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# From a cost bound of D to strict probabilistic polynomial time

`isPPTOn_den_of_costUnder_le` states that a fixed first-order term of the cost language D, run
through a handler that is strict PPT at each operation the term calls, is strict PPT on
cslib-frontier's machines when its primitives are computable in deterministic polynomial time
(`hprim`), its cost over the answers the handler can give, the ticks plus the call charges `q`, is
polynomial (`hcost`), each count is at most the length of its encoding or a step costs at least one
(`hrounds`), the prices cover the length of each primitive's result (`hprimOut`), and the call
charges cover the length of each answer the handler can give (`hcallOut`), up to constants.

Primitives and calls take and return the data of first-order arities. Their encodings come from the
encodings `enc` of the ground codes: a pair by `encProd`, a value of a sum by `encSum` and the unit
by `encUnit` (`encData`). The first two are the product and sum of `StepClass.multiTapePolyTime`,
and `encUnit` is the unit of the leaf representation, so `encData` is the structural representation
of data that `Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le` takes (`LeafRepr.data`), and a
leaf is at most as long as the encoding of the data that holds it. The hypotheses on the lengths of
encoded results and answers therefore give those of
`Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le` on their largest leaves.

The term takes a counter (`.nat`) and one ground input. The counter's encoding is a parameter that
meets `StepClass.IsNatRep`, such as unary (`StepClass.isNatRep_encUnary`) or binary
(`StepClass.isNatRep_encNat`) numbers. In unary, a count is at most its length, which bounds the
rounds of a loop; otherwise the cost bound does, since each round costs its step. The cost bound
also bounds the sizes of the values. In binary, only the step price bounds the rounds. Every call
has an answer the handler can give, since the support of a distribution is not empty, so a loop over
the counter that the term reaches costs at least the count, which grows exponentially in the length
of its binary encoding, while `.nat` has no eliminator but `iter`. So a term with a polynomial cost
bound reaches no loop over its counter, and its result does not depend on the counter. This is an
argument about the statement, not a theorem of this file.

## Main definitions

* `IPFunctor.CostD.encData`: the encoding of the data of a first-order arity from the encodings of
  the ground codes.
* `IPFunctor.CostD.encSize`: the size of data as the length of its encoding.

## Main statements

* `IPFunctor.CostD.isPPTOn_den_of_costUnder_le`: a fixed first-order term of D whose cost over the
  handler's answers is polynomial is strict PPT after handling, under the hypotheses above.
* `IPFunctor.CostD.TimeRealizer.isPPTOn`, `IPFunctor.CostD.TimeAdm.isPPTOn`: an arrow admissible
  at a constant time is strict PPT after handling, under the same hypotheses.
* `IPFunctor.CostD.GradedRealizer.isPPTOn`, `IPFunctor.CostD.GradedTimeAdm.isPPTOn`: an arrow
  admissible at a grade whose time is polynomial in the length of the encoded input is strict PPT
  after handling, under the same hypotheses.
* `IPFunctor.CostD.isSumSize_encSize`: encoded lengths are a sizing for the coproduct law of
  graded realizers.
* `Complexity.SizeGrade.polynomiallyBounded_add_time`,
  `Complexity.SizeGrade.polynomiallyBounded_add_size`: composites of polynomial grades are
  polynomial.

## Implementation notes

The proof applies `Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le` at
`StepClass.multiTapePolyTime` and reads the run through `IsPolyRealizableWithSilentOn.isPPTOn`. The
effect signature may have infinitely many operations, but the term calls finitely many
(`Tm.queries_finite`), so it is a term over those operations (`Tm.restrict`). These operations are
the kinds of request of an interface with finitely many kinds. The certificates of the handler at
each of them give the handler certificate and the maps that calls use (`SigmaAccess.of_isPPTOn`),
and through `SigmaAccess.exists_answer_silent` the answer map of a call at the silent encoding. The
restricted term costs what the term costs, with the charges and the allowed answers read through the
inclusion of its operations (`Tm.costUnder_eval_restrict`), and applies only the term's primitives
(`Tm.prims_restrict_subset`). Its denotation, relabelled along the inclusion, is the term's
(`Tm.den_restrict`). The handler pulled back along the inclusion handles it as the handler handles
the term (`Handler.liftM_mapLens`).

`PolyFunFrontierTest/CostDCompile.lean` tests the hypotheses: loops that meet all of them, at unary
counts with and without a step price and at binary counts, and a doubling loop that meets all but
the price hypothesis and is not strict PPT. `PolyFunFrontierTest/CostDArith.lean` meets them at
binary counts for binary arithmetic from `num × num`, applied to the two numbers of an input pair,
to a pair of two computed numbers, and under a `case` on a test for zero into `unit + unit`, and at
unary counts for a loop of Fibonacci steps, with primitives priced by multiples of the binary
lengths of their arguments.

## Arrows admissible at a constant time

`TimeRealizer.isPPTOn` reads an arrow between ground codes realized at a constant time `n`
(`TimeRealizer`) as a term with a counter that it ignores: the realizer's term weakened to the
context `[.nat, .base gIn]`. With unary counters and the constant bound `n`, which is polynomial,
`isPPTOn_den_of_costUnder_le` makes the handled arrow strict PPT. It needs that theorem's
hypotheses on the primitives the realizer applies and the operations it calls, and the realizer's
cost must be taken over answers that include those the handler can give. The proof uses the grade
only as a polynomial bound, and is shared with the graded form below.
`PolyFunFrontierTest/CostDTimeAdm.lean` tests an arrow that applies a primitive.

Under the price hypothesis `hprimOut` and the call hypothesis `hcallOut`, a constant time `n` also
bounds the length of every result of a primitive the realizer applies and of every answer it reads,
by `n` plus a constant. So the result of such an arrow is its input, or has length at most a
constant that depends on the realizer. This is an observation about the hypotheses, not a theorem
here.

CatCrypt-core's polynomial-time families, which are not ported, choose a term for each value of a
parameter, at a time and a size polynomial in it. A family of realizers of that form, each meeting
the hypotheses, gives by `TimeRealizer.isPPTOn` one strict PPT machine for each member, at the
member's own constant time: the family is non-uniform. It is uniform, one `IsPPTOn` machine that
reads the parameter, when one term reads the parameter as its counter, which is the form of
`isPPTOn_den_of_costUnder_le`. No theorem here relates such families to `IsPPTOn`, because the
members of a family need not come from one term. The loops `iter k (λ s. s) x`, one for each literal
`k`, are realizers at the times `k` with no single time for all of them
(`PolyFunTest.CostDTimeAdm.not_exists_grade_loopLit`), while the one loop `iter n (λ s. s) x` over
its counter is strict PPT with unary counters
(`PolyFunFrontierTest.CostDTimeAdm.loopCounter_isPPTOn`).

## Arrows admissible at a grade in the size of the input

`GradedRealizer.isPPTOn` treats a realizer at a grade (`GradedRealizer`, defined in
`PolyFun/IPFunctor/Scoped/CostD/GradedTimeAdm.lean`) the same way, for the sizing `encSize enc`,
the length of the encoding `encData enc`. Let the time of the grade be polynomially bounded
(`Cslib.PolynomiallyBounded g.time`). Then the bound `g.time` at the length of the encoded input is
polynomial in the length of the encoded pair of a counter and the input. So
`isPPTOn_den_of_costUnder_le` makes the handled arrow strict PPT under the same hypotheses. The size
of the grade does not enter: it is what the law of sequencing reads to grade a composite. The time
`g₁.time n + k + g₂.time (g₁.size n)` of the composite `g₁ + step k + g₂` is polynomially bounded
when `g₁.time`, `g₁.size` and `g₂.time` are (`SizeGrade.polynomiallyBounded_add_time`, applied to
`g₁ + step k` and `g₂`, with `SizeGrade.polynomiallyBounded_add_size` for the size of
`g₁ + step k`). `encSize enc` is a sizing for the coproduct law (`isSumSize_encSize`),
since `encSum` adds one tag bit.

A grade in the size of the input removes the constant bound on results. Under `hprimOut` and
`hcallOut`, the time of the grade still bounds the length of what each primitive and call returns,
up to a constant, but that time grows with the input, so the results may grow too.
`PolyFunFrontierTest/CostDGradedTimeAdm.lean` certifies doubling a word, whose results are twice as
long as its inputs and so not bounded by any constant, and the composite of two doublings at the
grade of the law of sequencing.

One graded realizer is one term, and `GradedRealizer.isPPTOn` gives one machine for all its inputs.
A family of arrows whose parameter is part of the input, read by that one term, is therefore
uniform. A family that chooses a term for each value of a parameter, as CatCrypt-core's
polynomial-time families do, stays non-uniform at grades in the size of the input: each member
that meets the hypotheses has its own machine. No theorem here relates such families to `IsPPTOn`.
-/

public section

namespace IPFunctor.CostD

open Complexity IPFunctor.ScopedSignature PFunctor Turing.MultiTapeTM
open Cslib.Probability (IsPPTOn)

variable {B : Ground.{0}} {E : Effect B}

/-! ## Encodings of first-order data -/

/-- The encoding of the data of a first-order arity, from the encodings `enc` of the ground codes:
a pair by `encProd`, a value of a sum by `encSum`, and the unit by `encUnit`. -/
@[expose] def encData (enc : ∀ g, B.den g ↪ List Bool) : (a : FOTy B.G) → a.den B.den ↪ List Bool
  | .base g => enc g
  | .unit => encUnit
  | .prod a b => encProd (encData enc a) (encData enc b)
  | .sum a b => encSum (encData enc a) (encData enc b)

/-- `encData` is the structural representation of data (`LeafRepr.data`) in
`StepClass.multiTapePolyTime`, whose products and sums are `encProd` and `encSum`, at the leaf
representation whose unit is `encUnit`. -/
private theorem data_eq_encData (enc : ∀ g, B.den g ↪ List Bool) (encCount : ℕ ↪ List Bool) :
    (a : FOTy B.G) →
      (⟨enc, encCount, encUnit⟩ : LeafRepr StepClass.multiTapePolyTime.{0} B).data a = encData enc a
  | .base _ | .unit => rfl
  | .prod a b =>
    congrArg₂ encProd (data_eq_encData enc encCount a) (data_eq_encData enc encCount b)
  | .sum a b =>
    congrArg₂ encSum (data_eq_encData enc encCount a) (data_eq_encData enc encCount b)

/-- Every leaf of encoded data is at most as long as the encoding. -/
private theorem leafMaxData_le_length (enc : ∀ g, B.den g ↪ List Bool)
    (encCount : ℕ ↪ List Bool) : (a : FOTy B.G) → (d : a.den B.den) →
      (⟨enc, encCount, encUnit⟩ : LeafRepr StepClass.multiTapePolyTime.{0} B).leafMaxData a d ≤
        (encData enc a d).length
  | .base _, _ => le_rfl
  | .unit, _ => Nat.zero_le _
  | .prod a b, d => by
    have ha := leafMaxData_le_length enc encCount a d.1
    have hb := leafMaxData_le_length enc encCount b d.2
    change max _ _ ≤ (encProd (encData enc a) (encData enc b) d).length
    rw [length_encProd]
    omega
  | .sum a _, .inl d => by
    have ha := leafMaxData_le_length enc encCount a d
    change _ ≤ (encSum _ _ (Sum.inl d)).length
    rw [length_encSum]
    exact ha.trans (Nat.le_succ _)
  | .sum _ b, .inr d => by
    have hb := leafMaxData_le_length enc encCount b d
    change _ ≤ (encSum _ _ (Sum.inr d)).length
    rw [length_encSum]
    exact hb.trans (Nat.le_succ _)

/-! ## The statement -/

open DynSystem.DynComputation StepClass in
/-- **Realization of D's cost bound.** A fixed first-order term of D, whose primitives are
computable in deterministic polynomial time and whose handler is strict PPT, whose counts are at
most the lengths of their encodings or whose step costs at least one, whose prices cover the length
of each primitive's result and whose call charges cover the length of each answer, up to a constant
for each primitive and each operation, and whose cost on the answers the handler can give, the ticks
plus the call charges `q`, is polynomial in its input, is strict PPT after handling. The data of an
arity is encoded by `encData enc`, and the counter by `encCount`, any representation of counts for
loops. The primitives are certified and priced, and the handler is certified and the charges cover
its answers, only at the primitives the term applies and the operations it calls, each operation on
the encodings of its arities; only those finitely many operations are encoded as positions.

At binary counts only the step price meets `hrounds`, and then, by an argument in the module
docstring, the term's result does not depend on its counter. -/
theorem isPPTOn_den_of_costUnder_le
    (enc : ∀ g, B.den g ↪ List Bool) {encCount : ℕ ↪ List Bool}
    (hcount : IsNatRep (C := multiTapePolyTime) encCount)
    (H : Handler Cslib.ProbComp E.toPFunctor)
    {gIn gOut : B.G} (t : Tm E [.nat, .base gIn] (.base gOut)) (ht : t.FirstOrder)
    (hH : ∀ e ∈ t.queries,
      IsPPTOn (encData enc (E.dom e)) (encData enc (E.cod e)) fun x => H ⟨e, x⟩)
    (hprim : ∀ {a b : FOTy B.G} (p : B.Prim a b), ⟨a, b, p⟩ ∈ t.prims →
      ComputableInPolyTime (B.apply p) (encData enc a) (encData enc b))
    (π : Price B ℕ∞) (q : E.toPFunctor.A → ℕ∞)
    (hrounds : 1 ≤ π.step ∨ ∀ n : ℕ, n ≤ (encCount n).length)
    (hprimOut : ∀ {a b : FOTy B.G} (p : B.Prim a b), ⟨a, b, p⟩ ∈ t.prims →
      ∃ c : ℕ, ∀ x : a.den B.den, ((encData enc b (B.apply p x)).length : ℕ∞) ≤ π.prim p x + c)
    (hcallOut : ∀ e ∈ t.queries, ∃ c : ℕ,
      ∀ (x : (E.dom e).den B.den) (y : (E.cod e).den B.den),
        y ∈ (Cslib.ProbComp.eval (H ⟨e, x⟩)).support →
          ((encData enc (E.cod e) y).length : ℕ∞) ≤ q ⟨e, x⟩ + c)
    {bound : ℕ × B.den gIn → ℕ}
    (hpoly : PolyBounded (fun p => (encProd encCount (enc gIn) p).length) bound)
    (hcost : ∀ p : ℕ × B.den gIn,
      FreeM.costUnder (Sum.elim q id)
        (allowsLeft fun x y => y ∈ (Cslib.ProbComp.eval (H x)).support)
        (t.eval π (counterEnv p.1 p.2)) ≤ (bound p : ℕ∞)) :
    IsPPTOn (encProd encCount (enc gIn)) (enc gOut)
      fun p => (t.den (counterEnv p.1 p.2)).liftM H := by
  classical
  have : Finite t.queries := t.queries_finite.to_subtype
  -- The operations the term calls are the kinds of request; each is answered as `H` answers it.
  let procedure (k : t.queries) :
      Handler Cslib.ProbComp (monomial ((E.dom k.val).den B.den) ((E.cod k.val).den B.den)) :=
    ⟨fun x => H ⟨k.val, x⟩⟩
  have access := SigmaAccess.of_isPPTOn (encFinite t.queries)
    (encPayload := fun k => encData enc (E.dom k.val))
    (encAnswer := fun k => encData enc (E.cod k.val)) (procedure := procedure)
    fun k => hH k.val k.property
  let pos := encSigma (encFinite t.queries) fun k => encData enc (E.dom k.val)
  let bd : Boundary multiTapePolyTime (E.restrict t.queries).toPFunctor (ℕ × B.den gIn)
      (B.den gOut) :=
    ⟨encProd encCount (enc gIn), enc gOut, pos, encSigmaIdx pos fun k => encData enc (E.cod k.val)⟩
  have hdata := data_eq_encData enc encCount
  -- The restricted term costs what the term costs, over the answers `H` can give.
  have hcost' : ∀ p : ℕ × B.den gIn,
      FreeM.costUnder (Sum.elim (q ∘ (E.inclLens t.queries).toFunA) id)
        (allowsLeft fun x d => d ∈ (Cslib.ProbComp.eval (Handler.sigma procedure x)).support)
        ((t.restrict subset_rfl).eval π (counterEnv p.1 p.2)) ≤ (bound p : ℕ∞) := fun p =>
    (Tm.costUnder_eval_restrict π t subset_rfl q
      (fun x y => y ∈ (Cslib.ProbComp.eval (H x)).support)
      (liftRel_lRel_toEnv _ [.nat, .base gIn] (p.1, p.2, PUnit.unit))).trans_le (hcost p)
  have hrun := Tm.isPolyRealizableWithSilentOn_den_of_costUnder_le multiTapePolyTime.{0}
    (E := E.restrict t.queries)
    ⟨enc, encCount, encUnit⟩ ⟨encSilentPos bd.pos, encSilentIdx bd.idx⟩ hcount
    (fun _ _ value => ComputableInPolyTime.const value)
    (fun _ _ => Lens.isAdmissible_id_multiTapePolyTime _
      (computableInPolyTime_fst_silent access.position))
    (fun k => by
      rw [hdata]
      exact (ComputableInPolyTime.sumInl _ encUnit).comp (access.request k))
    (fun k => by
      simp only [hdata]
      exact access.exists_answer_silent k) π _ _ hrounds
    (fun e => (hcallOut e.val e.property).imp fun _ hc x d hd =>
      (Nat.cast_le.2 (leafMaxData_le_length enc encCount _ d)).trans (hc x d hd))
    (t.restrict subset_rfl) (ht.restrict subset_rfl)
    (fun p hp => by
      rw [hdata, hdata]
      exact hprim p (Tm.prims_restrict_subset t subset_rfl hp))
    (fun p hp => (hprimOut p (Tm.prims_restrict_subset t subset_rfl hp)).imp fun _ hc x =>
      (Nat.cast_le.2 (leafMaxData_le_length enc encCount _ _)).trans (hc x))
    hpoly.exists_le hcost'
  -- `H` pulled back along the inclusion is the handler of the kinds.
  have hcomap : H.comapLens (E.inclLens t.queries) = Handler.sigma procedure := by
    ext x
    exact id_map _
  refine (IsPolyRealizableWithSilentOn.isPPTOn (bd := bd) _ access.isPPTOn hrun).congr
    fun p => ?_
  rw [← Tm.den_restrict t subset_rfl (η' := counterEnv p.1 p.2) (ζ := counterEnv p.1 p.2)
    (liftRel_lRel_toEnv (E.inclLens t.queries) [.nat, .base gIn] (p.1, p.2, PUnit.unit)),
    Handler.liftM_mapLens, hcomap]

/-! ## Arrows realized by a term of one input -/

open StepClass in
/-- A term of the first-order fragment in the context of one ground input, whose cost over the
answers the handler can give is at most `u` of its input, with `u` polynomial in the length of the
encoded input, is strict PPT once handled, under the hypotheses of `isPPTOn_den_of_costUnder_le` at
the primitives it applies and the operations it calls. The proof weakens the term behind a counter
that it does not read, applies `isPPTOn_den_of_costUnder_le` with unary counters and the bound
`u` at the input, and runs the result on the pair `(0, x)`. -/
private theorem isPPTOn_den_inputEnv (enc : ∀ g, B.den g ↪ List Bool)
    (H : Handler Cslib.ProbComp E.toPFunctor) {gIn gOut : B.G} (π : Price B ℕ∞)
    (q : E.toPFunctor.A → ℕ∞) (t : Tm E [.base gIn] (.base gOut)) (ht : t.FirstOrder)
    (hH : ∀ e ∈ t.queries,
      IsPPTOn (encData enc (E.dom e)) (encData enc (E.cod e)) fun x => H ⟨e, x⟩)
    (hprim : ∀ {a b : FOTy B.G} (p : B.Prim a b), ⟨a, b, p⟩ ∈ t.prims →
      ComputableInPolyTime (B.apply p) (encData enc a) (encData enc b))
    (hprimOut : ∀ {a b : FOTy B.G} (p : B.Prim a b), ⟨a, b, p⟩ ∈ t.prims →
      ∃ c : ℕ, ∀ x : a.den B.den, ((encData enc b (B.apply p x)).length : ℕ∞) ≤ π.prim p x + c)
    (hcallOut : ∀ e ∈ t.queries, ∃ c : ℕ,
      ∀ (x : (E.dom e).den B.den) (y : (E.cod e).den B.den),
        y ∈ (Cslib.ProbComp.eval (H ⟨e, x⟩)).support →
          ((encData enc (E.cod e) y).length : ℕ∞) ≤ q ⟨e, x⟩ + c)
    {u : B.den gIn → ℕ} (hu : PolyBounded (fun x => (enc gIn x).length) u)
    (hcost : ∀ x : B.den gIn,
      FreeM.costUnder (Sum.elim q id)
        (allowsLeft fun x y => y ∈ (Cslib.ProbComp.eval (H x)).support)
        (t.eval π (inputEnv (a := .base gIn) x)) ≤ (u x : ℕ∞)) :
    IsPPTOn (enc gIn) (enc gOut) fun x => (t.den (inputEnv (a := .base gIn) x)).liftM H := by
  -- The term behind a counter, which it does not read.
  let t' : Tm E [.nat, .base gIn] (.base gOut) := t.rename fun _ => ScopedVar.succ
  have henv : ∀ {Q : PFunctor.{0, 0}} (k : ℕ) (x : B.den gIn),
      Env.rename (fun _ => ScopedVar.succ) (counterEnv (Q := Q) k x) =
        inputEnv (a := .base gIn) x := by
    intro Q k x
    funext c v
    cases v with
    | zero => rfl
    | succ v => cases v
  have hq : t'.queries = t.queries := by simp only [t', Tm.queries, Term.heads_rename]
  have hp : t'.prims = t.prims := by simp only [t', Tm.prims, Term.heads_rename]
  have hppt := isPPTOn_den_of_costUnder_le enc isNatRep_encUnary H t' (ht.rename _)
    (hq ▸ hH) (fun p h => hprim p (hp ▸ h)) π q (.inr fun k => (size_encUnary k).ge)
    (fun p h => hprimOut p (hp ▸ h)) (hq ▸ hcallOut) (bound := fun p => u p.2)
    (hu.comp (PolyBounded.self.mono fun p => length_le_encProd_right _ _ p)) fun p => by
      rw [Tm.eval_rename, henv]
      exact hcost p.2
  refine (hppt.preprocess ((ComputableInPolyTime.const 0).prod ComputableInPolyTime.id')).congr
    fun x => congrArg Cslib.ProbComp.eval (congrArg (PFunctor.FreeM.liftM ⇑H) ?_)
  rw [Tm.den_rename, henv]

/-! ## Arrows admissible at a constant time -/

/-- **A constant time grade is strict PPT.** An arrow between ground codes realized at a constant
time `n`, over answers that include those the handler can give, is strict PPT once handled. The
hypotheses on the primitives, the handler, the prices and the call charges are those of
`isPPTOn_den_of_costUnder_le`, at the primitives the realizer applies and the operations it calls.
The proof weakens the realizer's term to the context `[.nat, .base gIn]`, applies
`isPPTOn_den_of_costUnder_le` with unary counters and the constant bound `n`, and runs the result on
the pair `(0, x)`. -/
theorem TimeRealizer.isPPTOn (enc : ∀ g, B.den g ↪ List Bool)
    (H : Handler Cslib.ProbComp E.toPFunctor) {gIn gOut : B.G} {π : Price B ℕ∞}
    {q : E.toPFunctor.A → ℕ∞} {allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop} {n : ℕ}
    {f : B.den gIn → PFunctor.FreeM E.toPFunctor (B.den gOut)}
    (r : TimeRealizer (a := .base gIn) (b := .base gOut) π q allows n f)
    (hallows : ∀ x y, y ∈ (Cslib.ProbComp.eval (H x)).support → allows x y)
    (hH : ∀ e ∈ r.body.queries,
      IsPPTOn (encData enc (E.dom e)) (encData enc (E.cod e)) fun x => H ⟨e, x⟩)
    (hprim : ∀ {a b : FOTy B.G} (p : B.Prim a b), ⟨a, b, p⟩ ∈ r.body.prims →
      ComputableInPolyTime (B.apply p) (encData enc a) (encData enc b))
    (hprimOut : ∀ {a b : FOTy B.G} (p : B.Prim a b), ⟨a, b, p⟩ ∈ r.body.prims →
      ∃ c : ℕ, ∀ x : a.den B.den, ((encData enc b (B.apply p x)).length : ℕ∞) ≤ π.prim p x + c)
    (hcallOut : ∀ e ∈ r.body.queries, ∃ c : ℕ,
      ∀ (x : (E.dom e).den B.den) (y : (E.cod e).den B.den),
        y ∈ (Cslib.ProbComp.eval (H ⟨e, x⟩)).support →
          ((encData enc (E.cod e) y).length : ℕ∞) ≤ q ⟨e, x⟩ + c) :
    IsPPTOn (enc gIn) (enc gOut) fun x => (f x).liftM H :=
  (isPPTOn_den_inputEnv enc H π q r.body r.firstOrder hH hprim hprimOut hcallOut
    (u := fun _ => n) (PolyBounded.const n) fun x =>
      (FreeM.costUnder_mono_allows (by rintro (x | w) y h; exacts [hallows x y h, trivial])
        _).trans (r.cost_le x)).congr
    fun x => congrArg Cslib.ProbComp.eval (congrArg (PFunctor.FreeM.liftM ⇑H)
      ((id_map _).symm.trans (r.den_eq x)))

/-- **A constant time grade is strict PPT**, at every primitive and every operation: the form of
`TimeRealizer.isPPTOn` for `TimeAdm`, whose realizer is not named. -/
theorem TimeAdm.isPPTOn (enc : ∀ g, B.den g ↪ List Bool)
    (H : Handler Cslib.ProbComp E.toPFunctor) {gIn gOut : B.G} {π : Price B ℕ∞}
    {q : E.toPFunctor.A → ℕ∞} {allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop} {n : ℕ}
    {f : B.den gIn → PFunctor.FreeM E.toPFunctor (B.den gOut)}
    (h : TimeAdm (a := .base gIn) (b := .base gOut) π q allows n f)
    (hallows : ∀ x y, y ∈ (Cslib.ProbComp.eval (H x)).support → allows x y)
    (hH : ∀ e, IsPPTOn (encData enc (E.dom e)) (encData enc (E.cod e)) fun x => H ⟨e, x⟩)
    (hprim : ∀ {a b : FOTy B.G} (p : B.Prim a b),
      ComputableInPolyTime (B.apply p) (encData enc a) (encData enc b))
    (hprimOut : ∀ {a b : FOTy B.G} (p : B.Prim a b),
      ∃ c : ℕ, ∀ x : a.den B.den, ((encData enc b (B.apply p x)).length : ℕ∞) ≤ π.prim p x + c)
    (hcallOut : ∀ e, ∃ c : ℕ,
      ∀ (x : (E.dom e).den B.den) (y : (E.cod e).den B.den),
        y ∈ (Cslib.ProbComp.eval (H ⟨e, x⟩)).support →
          ((encData enc (E.cod e) y).length : ℕ∞) ≤ q ⟨e, x⟩ + c) :
    IsPPTOn (enc gIn) (enc gOut) fun x => (f x).liftM H :=
  h.elim fun r => r.isPPTOn enc H hallows (fun e _ => hH e) (fun p _ => hprim p)
    (fun p _ => hprimOut p) fun e _ => hcallOut e

/-! ## Arrows admissible at a grade in the size of the input -/

/-- The size of the data of a first-order arity: the length of its encoding by `encData enc`. -/
@[expose] def encSize (enc : ∀ g, B.den g ↪ List Bool) (a : FOTy B.G) (d : a.den B.den) : ℕ :=
  (encData enc a d).length

/-- Encoded lengths are a sizing for the coproduct: `encSum` adds one tag bit to its payload. -/
theorem isSumSize_encSize (enc : ∀ g, B.den g ↪ List Bool) : IsSumSize (encSize enc) where
  le_inl a b x := by simp [encSize, encData]
  inl_le a b x := by simp [encSize, encData]
  le_inr a b y := by simp [encSize, encData]
  inr_le a b y := by simp [encSize, encData]

/-- The time of a composite grade is polynomially bounded when the times of both grades and the
size of the first are: it is the first time plus the second time at the first size. -/
theorem _root_.Complexity.SizeGrade.polynomiallyBounded_add_time {g₁ g₂ : SizeGrade ℕ}
    (ht₁ : Cslib.PolynomiallyBounded g₁.time) (hs₁ : Cslib.PolynomiallyBounded g₁.size)
    (ht₂ : Cslib.PolynomiallyBounded g₂.time) : Cslib.PolynomiallyBounded (g₁ + g₂).time :=
  ht₁.add (ht₂.comp hs₁)

/-- The size of a composite grade is polynomially bounded when both sizes are. -/
theorem _root_.Complexity.SizeGrade.polynomiallyBounded_add_size {g₁ g₂ : SizeGrade ℕ}
    (hs₁ : Cslib.PolynomiallyBounded g₁.size) (hs₂ : Cslib.PolynomiallyBounded g₂.size) :
    Cslib.PolynomiallyBounded (g₁ + g₂).size :=
  hs₂.comp hs₁

/-- **A polynomial grade is strict PPT.** An arrow between ground codes realized at a grade whose
time is polynomially bounded, for the sizing by encoded length `encSize enc` and over answers that
include those the handler can give, is strict PPT once handled. The hypotheses on the primitives,
the handler, the prices and the call charges are those of `isPPTOn_den_of_costUnder_le`, at the
primitives the realizer applies and the operations it calls. The proof applies
`isPPTOn_den_of_costUnder_le` to the realizer's term behind a counter, with unary counters and the
bound `g.time` at the length of the encoded input. Only the time of the grade enters; its size is
what the laws of `GradedRealizer` use to grade a composite. -/
theorem GradedRealizer.isPPTOn (enc : ∀ g, B.den g ↪ List Bool)
    (H : Handler Cslib.ProbComp E.toPFunctor) {gIn gOut : B.G} {π : Price B ℕ∞}
    {q : E.toPFunctor.A → ℕ∞} {allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop}
    {g : SizeGrade ℕ} {f : B.den gIn → PFunctor.FreeM E.toPFunctor (B.den gOut)}
    (r : GradedRealizer (encSize enc) (a := .base gIn) (b := .base gOut) π q allows g f)
    (htime : Cslib.PolynomiallyBounded g.time)
    (hallows : ∀ x y, y ∈ (Cslib.ProbComp.eval (H x)).support → allows x y)
    (hH : ∀ e ∈ r.body.queries,
      IsPPTOn (encData enc (E.dom e)) (encData enc (E.cod e)) fun x => H ⟨e, x⟩)
    (hprim : ∀ {a b : FOTy B.G} (p : B.Prim a b), ⟨a, b, p⟩ ∈ r.body.prims →
      ComputableInPolyTime (B.apply p) (encData enc a) (encData enc b))
    (hprimOut : ∀ {a b : FOTy B.G} (p : B.Prim a b), ⟨a, b, p⟩ ∈ r.body.prims →
      ∃ c : ℕ, ∀ x : a.den B.den, ((encData enc b (B.apply p x)).length : ℕ∞) ≤ π.prim p x + c)
    (hcallOut : ∀ e ∈ r.body.queries, ∃ c : ℕ,
      ∀ (x : (E.dom e).den B.den) (y : (E.cod e).den B.den),
        y ∈ (Cslib.ProbComp.eval (H ⟨e, x⟩)).support →
          ((encData enc (E.cod e) y).length : ℕ∞) ≤ q ⟨e, x⟩ + c) :
    IsPPTOn (enc gIn) (enc gOut) fun x => (f x).liftM H :=
  (isPPTOn_den_inputEnv enc H π q r.body r.firstOrder hH hprim hprimOut hcallOut
    (u := fun x => g.time (enc gIn x).length) (PolyBounded.of_polynomiallyBounded _ htime)
    fun x => (FreeM.costUnder_mono_allows (by rintro (x | w) y h; exacts [hallows x y h, trivial])
      _).trans (r.cost_le x)).congr
    fun x => congrArg Cslib.ProbComp.eval (congrArg (PFunctor.FreeM.liftM ⇑H)
      ((id_map _).symm.trans (r.den_eq x)))

/-- **A polynomial grade is strict PPT**, at every primitive and every operation: the form of
`GradedRealizer.isPPTOn` for `GradedTimeAdm`, whose realizer is not named. -/
theorem GradedTimeAdm.isPPTOn (enc : ∀ g, B.den g ↪ List Bool)
    (H : Handler Cslib.ProbComp E.toPFunctor) {gIn gOut : B.G} {π : Price B ℕ∞}
    {q : E.toPFunctor.A → ℕ∞} {allows : (x : E.toPFunctor.A) → E.toPFunctor.B x → Prop}
    {g : SizeGrade ℕ} {f : B.den gIn → PFunctor.FreeM E.toPFunctor (B.den gOut)}
    (h : GradedTimeAdm (encSize enc) (a := .base gIn) (b := .base gOut) π q allows g f)
    (htime : Cslib.PolynomiallyBounded g.time)
    (hallows : ∀ x y, y ∈ (Cslib.ProbComp.eval (H x)).support → allows x y)
    (hH : ∀ e, IsPPTOn (encData enc (E.dom e)) (encData enc (E.cod e)) fun x => H ⟨e, x⟩)
    (hprim : ∀ {a b : FOTy B.G} (p : B.Prim a b),
      ComputableInPolyTime (B.apply p) (encData enc a) (encData enc b))
    (hprimOut : ∀ {a b : FOTy B.G} (p : B.Prim a b),
      ∃ c : ℕ, ∀ x : a.den B.den, ((encData enc b (B.apply p x)).length : ℕ∞) ≤ π.prim p x + c)
    (hcallOut : ∀ e, ∃ c : ℕ,
      ∀ (x : (E.dom e).den B.den) (y : (E.cod e).den B.den),
        y ∈ (Cslib.ProbComp.eval (H ⟨e, x⟩)).support →
          ((encData enc (E.cod e) y).length : ℕ∞) ≤ q ⟨e, x⟩ + c) :
    IsPPTOn (enc gIn) (enc gOut) fun x => (f x).liftM H :=
  h.elim fun r => r.isPPTOn enc H htime hallows (fun e _ => hH e) (fun p _ => hprim p)
    (fun p _ => hprimOut p) fun e _ => hcallOut e

end IPFunctor.CostD
