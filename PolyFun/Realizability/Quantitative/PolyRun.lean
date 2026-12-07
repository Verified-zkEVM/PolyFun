/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.Quantitative.Carry
public import PolyFun.Realizability.Quantitative.Resource
public import PolyFun.Complexity.SecondOrderPolynomial.NatPolynomial
import ToCslib.Algebra.PolynomialGrowth

/-!
# Polynomial runs from quantitative run bounds

A quantitative run bound `QuantitativeRealization.RunsWithinUnder` bounds the work, the queries,
the traffic and the peak sizes of every conforming prefix of a run. A `PolyRun` reads two of these
components, at sizes that agree with the backend's: its rounds are the query component, and its
space bound is the peak state size. The step maps of a realization are admissible, so the
qualitative class bounds the time of each round, and `PolyRun` reads neither the work, nor the
traffic, nor the readout sizes of the bound.

`RunsWithinUnder.toPolyRun` builds the polynomial run when the query and peak-state components are
polynomial in the encoded input size. In a `PolynomialRunBound` they are second-order polynomials,
evaluated at the response lengths of a contract model. They are polynomial in the input size once
ordinary polynomials bound the model's length functions (`PolynomialRunBound.toPolyRun`).

## Main definitions

* `PFunctor.DynSystem.DynComputation.QuantitativeRealization.RunsWithinUnder.toPolyRun`: the
  polynomial run of a run bound with polynomial queries and peak state size.
* `PFunctor.DynSystem.DynComputation.PolynomialRunBound.toPolyRun`: the polynomial run of a
  polynomial run bound, at a model whose response lengths are polynomially bounded.

## Main statements

* `PFunctor.DynSystem.DynComputation.QuantitativeRealization.exists_conforms_of_reachableUnder`: a
  state reachable by allowed answers ends a conforming trace.
-/

public section

universe u v w x

namespace PFunctor.DynSystem.DynComputation

/-- A second-order polynomial in the encoded size is polynomially bounded once ordinary
polynomials bound its length functions. -/
private theorem isPolyBounded_eval {C : StepClass.{u, v}} [C.HasSize]
    {Q : QuantitativeStepClass.{u, v, w} C}
    (hsize : ∀ {A : Type u} (a : C.Str A) (x : A), StepClass.HasSize.size a x = Q.size a x)
    {A : Type u} (a : C.Str A) {ι : Type x} (q : _root_.Complexity.SecondOrderPolynomial ι)
    (length : ι → ℕ → ℕ) (bounds : ι → Polynomial ℕ)
    (hlength : ∀ i m, length i m ≤ (bounds i).eval m) :
    StepClass.IsPolyBounded a fun value => q.eval length (Q.size a value) := by
  obtain ⟨c, k, hck⟩ := (q.toNatPolynomial bounds).exists_eval_le_mul_add_one_pow
  exact ⟨c, k, fun value => (q.eval_le_toNatPolynomial bounds length hlength _).trans
    (by rw [hsize]; exact hck _)⟩

variable {p : PFunctor.{u, u}} {α β : Type u} {C : StepClass.{u, v}} [C.HasProd] [C.HasSum]
  [C.HasOption] [DecidableEq p.A] {Q : QuantitativeStepClass.{u, v, w} C} {bd : Boundary C p α β}
  {allows : ∀ position, p.B position → Prop}

namespace QuantitativeRealization

/-- A state reachable by allowed answers ends a conforming trace. -/
theorem exists_conforms_of_reachableUnder (R : QuantitativeRealization Q bd)
    {start finish : R.machine.State} (h : R.machine.ReachableUnder allows start finish) :
    ∃ trace : R.ExecutionTrace start finish, trace.Conforms allows := by
  induction h with
  | refl state => exact ⟨.nil state, trivial⟩
  | step hview direction hallows _ ih =>
    obtain ⟨trace, htrace⟩ := ih
    exact ⟨.query hview direction trace, hallows, htrace⟩

/-- **A polynomial run from a run bound.** Take sizes that agree with the backend's. A run bound
whose query count and peak state size are polynomial in the encoded input size gives a `PolyRun`
with those rounds and that space bound. -/
@[expose] def RunsWithinUnder.toPolyRun [C.HasSize]
    (hsize : ∀ {A : Type u} (a : C.Str A) (x : A), StepClass.HasSize.size a x = Q.size a x)
    {R : QuantitativeRealization Q bd} {bound : α → ExecutionCost}
    (h : R.RunsWithinUnder allows bound)
    (hqueries : StepClass.IsPolyBounded bd.input fun input => (bound input).queries)
    (hspace : StepClass.IsPolyBounded bd.input fun input => (bound input).peakStateSize) :
    PolyRun C bd allows where
  toRealization := R.toRealization
  rounds input := (bound input).queries
  resolves := h.2.1
  rounds_poly := hqueries
  space input := (bound input).peakStateSize
  space_le input _ hreach := by
    obtain ⟨trace, htrace⟩ := R.exists_conforms_of_reachableUnder hreach
    rw [hsize]
    exact h.size_state_le input trace htrace
  space_poly := hspace

end QuantitativeRealization

namespace PolynomialRunBound

variable {label : Type x} {R : QuantitativeRealization Q bd}
  {contract : ResponseResourceContract Q bd.interface label}

/-- **A polynomial run from a polynomial run bound.** At a contract model whose response lengths
are bounded by ordinary polynomials, the second-order bound is polynomial in the input size, and
the realization is a `PolyRun` along the answers the model allows. -/
def toPolyRun [C.HasSize]
    (hsize : ∀ {A : Type u} (a : C.Str A) (x : A), StepClass.HasSize.size a x = Q.size a x)
    (certificate : PolynomialRunBound R contract) (model : contract.Model)
    (bounds : ResponseModulus label → Polynomial ℕ)
    (hbounds : ∀ i m, model.modulus i m ≤ (bounds i).eval m) :
    PolyRun C bd model.resourceModel.allows :=
  have hqueries := isPolyBounded_eval hsize bd.input certificate.polynomial.queries _ bounds hbounds
  have hspace :=
    isPolyBounded_eval hsize bd.input certificate.polynomial.peakStateSize _ bounds hbounds
  (certificate.runsWithin model).toPolyRun hsize (by simpa using hqueries) (by simpa using hspace)

end PolynomialRunBound

end PFunctor.DynSystem.DynComputation
