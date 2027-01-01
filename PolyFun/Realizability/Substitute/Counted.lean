/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.Substitute
public import PolyFun.PFunctor.Handler.CountMat

/-!
# Substitution with rounds from a demand certificate

`PolyRun.substitute` gives the run of a substituted program `(program input).liftM
(impl.thenTick tick)` the rounds of `PolyRun.loop`, `(k + 1) * (m + 1)`, where `k` bounds the
rounds of the outer run and `m` the rounds of the implementation's run at a request. This file
reads the rounds instead off two cost bounds. The outer program is within a vector budget
`u input` over resources `ι`, along the answers that `impl` can return. Each call at `position` is
implemented within `∑ i, c position i • d i` over resources `ι'` of `r`, along the allowed answers
of `r`: the certificate of `Handler.CostedOn.ofDemand` with demand matrix `d`. The composite then
makes at most `∑ j, vecMul (u input) d j + ∑ i, u input i` calls along the allowed answers
(`Handler.isChargeBoundUnder_liftM_thenTick`), and `PolyRun.substituteDemand` takes this as the
rounds of the run of `PolyRun.substitute`, with its realization and space (`PolyRun.withRounds`).

The first sum counts the calls of the implementations, and the second the calls `tick`, one after
each answer. Both need unit domination: every call of `r` costs at least one unit in total under
`e`, and every call of `p` at least one unit under `c`. Without the second, a call that `c` prices
at zero still costs the composite a `tick` and a round, so no bound in `u` bounds the rounds.

The certificate is asked only along the allowed answers of `r`, which is what `PolyRun.substitute`
needs: its implementation run, too, covers only those answers. A handler certified by a count
matrix on every branch (`Handler.Counted`) meets it through `FreeM.IsChargeBound.under`
(`PolyRun.substituteCounted`).

## Main definitions

* `PFunctor.DynSystem.DynComputation.PolyRun.substituteDemand`: the run of a substituted program,
  with rounds from a demand certificate over allowed answers.
* `PFunctor.DynSystem.DynComputation.PolyRun.substituteCounted`: the same for a handler certified
  by a count matrix.

## Main statements

* `PFunctor.Handler.isChargeBoundUnder_thenTick`: the call `tick` adds its charge to a budget.
* `PFunctor.Handler.isChargeBoundUnder_liftM_thenTick`: a vector budget of the outer program and a
  demand certificate bound the calls of the substituted program.
-/

public section

universe u v w w'

open scoped BigOperators

namespace PFunctor

namespace Handler

variable {p r : PFunctor.{u, u}}

/-- The call `tick` after each answer adds its charge `d tick` to a budget of the implementation
along allowed answers. -/
theorem isChargeBoundUnder_thenTick {ω : Type w} [AddMonoid ω] [Preorder ω]
    [CanonicallyOrderedAdd ω] [AddRightMono ω] {impl : Handler (FreeM r) p} {tick : r.A}
    {d : r.A → ω} {allows : (a : r.A) → r.B a → Prop} {position : p.A} {B : ω}
    (h : (impl position).IsChargeBoundUnder d allows B) :
    (impl.thenTick tick position).IsChargeBoundUnder d allows (B + d tick) :=
  h.bind_of_wpFold (post := fun _ => True)
    (FreeM.wpFold_demonicUnder_of_forall _ (fun _ => trivial) _)
    fun _ _ => ⟨(zero_add _).le, fun _ _ => (zero_add _).le⟩

/-- Along allowed answers, a free handler followed by the call `tick` returns only answers that the
handler can return. -/
theorem wpFold_thenTick_answersUnder (impl : Handler (FreeM r) p) (tick : r.A)
    (allows : (a : r.A) → r.B a → Prop) (position : p.A) :
    FreeM.wpFold (OpSpec.demonicUnder allows) (impl.thenTick tick position)
      (impl.answersUnder allows position) := by
  change FreeM.LeavesSatisfyUnder allows _ (FreeM.bind _ _)
  rw [FreeM.leavesSatisfyUnder_bind_iff, FreeM.leavesSatisfyUnder_iff_forall_reachable]
  exact fun direction hdirection _ _ =>
    (answersUnder_iff impl allows position direction).2 hdirection

variable {ι : Type w} {ι' : Type w'} [Fintype ι] [Fintype ι']

/-- **Calls of a substituted program.** Suppose `x` is within the vector budget `u` over the
resources `ι`, along the answers that `impl` can return. Suppose each call at `position` is
implemented within `∑ i, c position i • d i` over the resources `ι'` of `r`, along the answers that
`allows` admits. If every call of `p` costs at least one unit under `c` and every call of `r` at
least one unit under `e`, the program with `impl` substituted and the call `tick` after each answer
makes at most `∑ j, vecMul u d j + ∑ i, u i` calls along the allowed answers. The first sum bounds
the calls of the implementations, and the second the calls `tick`. -/
theorem isChargeBoundUnder_liftM_thenTick {impl : Handler (FreeM r) p} {tick : r.A}
    {allows : (a : r.A) → r.B a → Prop} {c : p.A → ι → ℕ} {e : r.A → ι' → ℕ}
    {d : ι → ι' → ℕ}
    (hh : ∀ position, (impl position).IsChargeBoundUnder e allows (∑ i, c position i • d i))
    (hc : ∀ position, 1 ≤ ∑ i, c position i) (he : ∀ position, 1 ≤ ∑ j, e position j)
    {β : Type u} {x : FreeM p β} {u : ι → ℕ}
    (hx : x.IsChargeBoundUnder c (impl.answersUnder allows) u) :
    (x.liftM (impl.thenTick tick)).IsChargeBoundUnder (fun _ => 1) allows
      (∑ j, Matrix.vecMul u (Matrix.of d) j + ∑ i, u i) := by
  -- The total of a vector over `ι'`, and the weight of a budget over `ι`: the target units it
  -- demands plus its own units.
  let total : (ι' → ℕ) →+o ℕ := priceHom 1 zero_le_one
  let demand : (ι → ℕ) →+o (ι' → ℕ) := demandHom d fun _ _ => Nat.zero_le _
  let weight : (ι → ℕ) →+o ℕ := total.comp demand + priceHom 1 zero_le_one
  have htotal (v : ι' → ℕ) : total v = ∑ j, v j :=
    (priceHom_apply 1 zero_le_one v).trans (by simp)
  have hweight (v : ι → ℕ) : weight v = total (demand v) + ∑ i, v i :=
    congrArg (total (demand v) + ·) ((priceHom_apply 1 zero_le_one v).trans (by simp))
  have hstep (position : p.A) : (impl.thenTick tick position).IsChargeBoundUnder (fun _ => 1) allows
      (total (demand (c position)) + 1) := by
    have h := (hh position).map total
    rw [map_zero] at h
    exact isChargeBoundUnder_thenTick (h.mono_charge fun a => (he a).trans_eq (htotal _).symm)
  have hdemand : demand u = Matrix.vecMul u (Matrix.of d) := (Matrix.vecMul_eq_sum u _).symm
  have hx' := hx.map weight
  rw [map_zero, hweight, htotal, hdemand] at hx'
  refine (hx'.mono_charge fun position => ?_).liftM (impl.thenTick tick) hstep
    (wpFold_thenTick_answersUnder impl tick allows)
  exact (Nat.add_le_add_left (hc position) _).trans_eq (hweight _).symm

end Handler

namespace DynSystem.DynComputation

open StepClass

variable {p r : PFunctor.{u, u}} {α β : Type u} [DecidableEq p.A] [DecidableEq r.A]
  {C : StepClass.{u, v}} [C.HasProd] [C.HasSum] [C.HasOption] [C.HasSize] [C.IsDistributive]
  [C.IsPolySize] [C.HasOptionGetD]
  {bd : Boundary C p α β} {allows : ∀ position, r.B position → Prop} {s : Set α} {t : Set p.A}
  {posRep : C.Str r.A} {idxRep : C.Str r.Idx} {tick : r.A} {impl : Handler (FreeM r) p}
  {program : α → FreeM p β} {ι : Type w} {ι' : Type w'} [Fintype ι] [Fintype ι']

namespace PolyRun

/-- The polynomial run of a substituted program, `PolyRun.substitute`, with its rounds read off two
cost bounds. On each input in `s`, `program input` is within the vector budget `u input` over the
resources `ι`, along the answers that `impl` can return (`hu`), and each coordinate of `u` is
polynomial in the input (`hu_poly`). Each call at `position` is implemented within
`∑ i, c position i • d i` over the resources `ι'` of `r`, along the answers that `allows` admits
(`hh`). Every call of `p` costs at least one unit under `c` (`hc`) and every call of `r` at least
one unit under `e` (`he`). The rounds are `∑ j, vecMul (u input) d j + ∑ i, u input i`: the calls
of the implementations and the calls `tick`. -/
@[expose, simps! toRealization rounds space]
noncomputable def substituteDemand
    (R : PolyRun C bd (impl.answersUnder allows) s) (hR : R.machine.Implements program)
    (RN : PolyRun C (bd.implementation posRep idxRep) allows t)
    (hRN : RN.machine.Implements fun position ↦
      (fun direction ↦ (⟨position, direction⟩ : p.Idx)) <$> impl position)
    (hcalls : ∀ input ∈ s, ((program input).restrict (impl.answersUnder allows)).CallsIn t)
    (htick : C.Hom R.state posRep fun _ ↦ tick)
    (htag : (Lens.id r).IsAdmissible C (bd.withInterface posRep idxRep) posRep idxRep)
    {c : p.A → ι → ℕ} {e : r.A → ι' → ℕ} (d : ι → ι' → ℕ)
    (hh : ∀ position, (impl position).IsChargeBoundUnder e allows (∑ i, c position i • d i))
    (hc : ∀ position, 1 ≤ ∑ i, c position i) (he : ∀ position, 1 ≤ ∑ j, e position j)
    (u : α → ι → ℕ)
    (hu : ∀ input ∈ s, (program input).IsChargeBoundUnder c (impl.answersUnder allows) (u input))
    (hu_poly : ∀ i, IsPolyBounded bd.input fun input ↦ u input i) :
    PolyRun C (bd.withInterface posRep idxRep) allows s :=
  (R.substitute hR RN hRN hcalls htick htag).withRounds
    (R.implements_substitute hR RN hRN hcalls htick htag)
    (fun input ↦ ∑ j, Matrix.vecMul (u input) (Matrix.of d) j + ∑ i, u input i)
    (((IsPolyBounded.sum Finset.univ fun j _ ↦ IsPolyBounded.sum Finset.univ fun i _ ↦
        (hu_poly i).mul_const (d i j)).add (IsPolyBounded.sum Finset.univ fun i _ ↦ hu_poly i)).mono
      fun input ↦ by simp [Matrix.vecMul, dotProduct])
    fun input hinput ↦ Handler.isChargeBoundUnder_liftM_thenTick hh hc he (hu input hinput)

/-- The polynomial run of a program with a handler substituted that is certified by a count matrix
on every branch (`Handler.Counted`): `PolyRun.substituteDemand` with the count matrix as the demand
matrix. Its rounds are `∑ j, vecMul (u input) D j + ∑ i, u input i` for the count matrix `D`. -/
@[expose, simps! toRealization rounds space]
noncomputable def substituteCounted [DecidableEq ι'] {c : p.A → ι → ℕ} {e : r.A → ι' → ℕ}
    (D : Handler.Counted p r c e)
    (R : PolyRun C bd (D.handler.answersUnder allows) s) (hR : R.machine.Implements program)
    (RN : PolyRun C (bd.implementation posRep idxRep) allows t)
    (hRN : RN.machine.Implements fun position ↦
      (fun direction ↦ (⟨position, direction⟩ : p.Idx)) <$> D.handler position)
    (hcalls : ∀ input ∈ s, ((program input).restrict (D.handler.answersUnder allows)).CallsIn t)
    (htick : C.Hom R.state posRep fun _ ↦ tick)
    (htag : (Lens.id r).IsAdmissible C (bd.withInterface posRep idxRep) posRep idxRep)
    (hc : ∀ position, 1 ≤ ∑ i, c position i) (he : ∀ position, 1 ≤ ∑ j, e position j)
    (u : α → ι → ℕ)
    (hu : ∀ input ∈ s,
      (program input).IsChargeBoundUnder c (D.handler.answersUnder allows) (u input))
    (hu_poly : ∀ i, IsPolyBounded bd.input fun input ↦ u input i) :
    PolyRun C (bd.withInterface posRep idxRep) allows s :=
  substituteDemand R hR RN hRN hcalls htick htag (D.lens.demand ℕ)
    (fun position ↦ (D.certificate position).under allows) hc he u hu hu_poly

end PolyRun

end DynSystem.DynComputation

end PFunctor
