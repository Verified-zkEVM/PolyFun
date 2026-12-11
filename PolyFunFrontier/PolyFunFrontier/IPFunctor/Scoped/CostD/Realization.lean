/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- frontier: CslibFrontier.Computability.Probabilistic.Adaptive
-- frontier: CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite

public import PolyFun.IPFunctor.Scoped.CostD.FirstOrderValue
public import PolyFun.IPFunctor.Scoped.CostD.Uses
import PolyFun.IPFunctor.Scoped.CostD.Compile
import PolyFun.IPFunctor.Scoped.CostD.Restrict
public import PolyFun.PFunctor.Handler
public import CslibFrontier.Computability.Probabilistic.Adaptive
public import PolyFunFrontier.Realizability.MultiTape.Loop
import PolyFunFrontier.Realizability.Adequacy.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite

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
encodings `enc` of the ground codes: a pair by `encPair`, a value of a sum by `encSum` and the unit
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

## Main statements

* `IPFunctor.CostD.isPPTOn_den_of_costUnder_le`: a fixed first-order term of D whose cost over the
  handler's answers is polynomial is strict PPT after handling, under the hypotheses above.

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
-/

public section

namespace IPFunctor.CostD

open IPFunctor.ScopedSignature PFunctor Turing.MultiTapeTM
open Cslib.Probability (IsPPTOn)

variable {B : Ground.{0}} {E : Effect B}

/-! ## Encodings of first-order data -/

/-- The encoding of the data of a first-order arity, from the encodings `enc` of the ground codes:
a pair by `encPair`, a value of a sum by `encSum`, and the unit by `encUnit`. -/
@[expose] def encData (enc : ∀ g, B.den g ↪ List Bool) : (a : FOTy B.G) → a.den B.den ↪ List Bool
  | .base g => enc g
  | .unit => encUnit
  | .prod a b => encPair (encData enc a) (encData enc b)
  | .sum a b => encSum (encData enc a) (encData enc b)

/-- `encData` is the structural representation of data (`LeafRepr.data`) in
`StepClass.multiTapePolyTime`, whose products and sums are `encPair` and `encSum`, at the leaf
representation whose unit is `encUnit`. -/
private theorem data_eq_encData (enc : ∀ g, B.den g ↪ List Bool) (encCount : ℕ ↪ List Bool) :
    (a : FOTy B.G) →
      (⟨enc, encCount, encUnit⟩ : LeafRepr StepClass.multiTapePolyTime.{0} B).data a = encData enc a
  | .base _ | .unit => rfl
  | .prod a b =>
    congrArg₂ encPair (data_eq_encData enc encCount a) (data_eq_encData enc encCount b)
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
    change max _ _ ≤ (encPair (encData enc a) (encData enc b) d).length
    rw [length_encPair]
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
    (hpoly : PolyBounded (fun p => (encPair encCount (enc gIn) p).length) bound)
    (hcost : ∀ p : ℕ × B.den gIn,
      FreeM.costUnder (Sum.elim q id)
        (allowsLeft fun x y => y ∈ (Cslib.ProbComp.eval (H x)).support)
        (t.eval π (counterEnv p.1 p.2)) ≤ (bound p : ℕ∞)) :
    IsPPTOn (encPair encCount (enc gIn)) (enc gOut)
      fun p => (t.den (counterEnv p.1 p.2)).liftM H := by
  classical
  have : Finite t.queries := t.queries_finite.to_subtype
  -- The operations the term calls are the kinds of request; each is answered as `H` answers it.
  let procedure (k : t.queries) :
      Handler Cslib.ProbComp (monomial ((E.dom k.1).den B.den) ((E.cod k.1).den B.den)) :=
    ⟨fun x => H ⟨k.1, x⟩⟩
  have access := SigmaAccess.of_isPPTOn (encFinite t.queries)
    (encPayload := fun k => encData enc (E.dom k.1))
    (encAnswer := fun k => encData enc (E.cod k.1)) (procedure := procedure) fun k => hH k.1 k.2
  let pos := encSigma (encFinite t.queries) fun k => encData enc (E.dom k.1)
  let bd : Boundary multiTapePolyTime (E.restrict t.queries).toPFunctor (ℕ × B.den gIn)
      (B.den gOut) :=
    ⟨encPair encCount (enc gIn), enc gOut, pos, encSigmaIdx pos fun k => encData enc (E.cod k.1)⟩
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
    (fun e => (hcallOut e.1 e.2).imp fun _ hc x d hd =>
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

end IPFunctor.CostD
