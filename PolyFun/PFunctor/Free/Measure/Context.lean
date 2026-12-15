/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.WP.Context
public import PolyFun.PFunctor.Free.Measure.Lintegral
public import ToCslib.MeasureTheory.Integral.Lebesgue.Singleton

/-!
# The integral through a one-hole context

Under answer measures `ν`, the reading of a one-hole context is affine in the value at the hole.
Its slope is `PFunctor.FreeM.Context.reach ν ctx`, the product of the masses that `ν` gives to
the answers taken along the context. Its constant is the reading with zero at the hole, which is
the part of the integral that comes from the runs that leave the context.

So the integral of a program is affine in the integral of the subprogram at any hole
(`PFunctor.FreeM.wpFold_lintegral_plug`), and at any cursor
(`PFunctor.FreeM.Cursor.Spine.wpFold_lintegral_eq`). Two programs that differ only below a hole
have integrals that differ by at most the reach of the hole times the integral there
(`PFunctor.FreeM.wpFold_lintegral_plug_le_add`).

The answer spaces have measurable singletons. Nothing else is assumed of them or of `ν`.

## Main definitions

* `PFunctor.FreeM.Context.reach`: the product of the masses of the answers taken along a
  context.

## Main statements

* `PFunctor.Obj.lintegral_snd_plug`: the integral of one layer with a value at its hole is
  affine in that value, and its slope is the mass of the answer at the hole.
* `PFunctor.FreeM.Context.wpFold_lintegral`: the reading of a context under the integration
  specification is affine in the value at the hole, with slope `reach`.
* `PFunctor.FreeM.wpFold_lintegral_plug`, `PFunctor.FreeM.wpFold_lintegral_plug_add`,
  `PFunctor.FreeM.wpFold_lintegral_plug_le_add`: the integral of a plugged program.
* `PFunctor.FreeM.Cursor.Spine.wpFold_lintegral_eq`: the integral of a program, split at a
  cursor.
* `PFunctor.FreeM.Context.reach_eq_wpFold_withHole`,
  `PFunctor.FreeM.Context.measureFold_withHole_singleton_none`: the reach of a context is the
  mass with which the context, run as a program, ends at its hole.
* `PFunctor.FreeM.Context.reach_le_one`: under subprobability answers the reach is at most one.
-/

public section

open MeasureTheory
open scoped ENNReal

universe uA uB v

namespace PFunctor

variable {P : PFunctor.{uA, uB}}

/-- The integral of one layer with a value at its hole is affine in that value, and its slope is
the mass of the answer at the hole. -/
theorem Obj.lintegral_snd_plug [∀ a, DecidableEq (P.B a)] (d : (derivative P).Obj ℝ≥0∞)
    [MeasurableSpace (P.B d.fst.1)] [MeasurableSingletonClass (P.B d.fst.1)]
    (μ : Measure (P.B d.fst.1)) (x : ℝ≥0∞) :
    ∫⁻ b, (d.plug x).snd b ∂μ = μ {d.fst.2} * x + ∫⁻ b, (d.plug 0).snd b ∂μ :=
  lintegral_dite_eq_singleton μ d.fst.2 x d.snd

namespace FreeM

variable [∀ a, MeasurableSpace (P.B a)] (ν : (a : P.A) → Measure (P.B a)) {α β : Type v}

namespace Context

/-! ## The reach of a context -/

/-- The reach of a context: the product of the masses that the answer measures give to the
answers taken along it. -/
noncomputable def reach (ctx : Context P α) : ℝ≥0∞ :=
  (ctx.map fun fr => ν fr.fst.1 {fr.fst.2}).prod

@[simp]
theorem reach_nil : reach ν ([] : Context P α) = 1 := by
  simp [reach]

theorem reach_cons (fr : Frame P α) (ctx : Context P α) :
    reach ν (fr :: ctx) = ν fr.fst.1 {fr.fst.2} * reach ν ctx := by
  simp [reach]

@[simp]
theorem reach_append (ctx₁ ctx₂ : Context P α) :
    reach ν (ctx₁ ++ ctx₂) = reach ν ctx₁ * reach ν ctx₂ := by
  simp [reach]

/-- The reach of a context depends only on its requests and on the answers taken. -/
theorem reach_map (g : FreeM P α → FreeM P β) (ctx : Context P α) :
    reach ν (ctx.map ((derivative P).map g)) = reach ν ctx := by
  induction ctx with
  | nil => simp
  | cons fr ctx ih =>
    rw [List.map_cons, reach_cons, reach_cons, ih]
    rfl

/-- Under subprobability answers, the reach of a context is at most one. -/
theorem reach_le_one [∀ a, IsSubprobabilityMeasure (ν a)] (ctx : Context P α) :
    reach ν ctx ≤ 1 := by
  induction ctx with
  | nil => simp
  | cons fr ctx ih =>
    rw [reach_cons]
    exact mul_le_one' (measure_le_one (ν fr.fst.1) _) ih

/-! ## The reading of a context is affine -/

section Affine

variable [∀ a, DecidableEq (P.B a)]

/-- With the zero postcondition and zero at the hole, a context reads zero. -/
@[simp]
theorem wpFold_lintegral_zero (ctx : Context P α) :
    wpFold (OpSpec.lintegral ν) ctx (fun _ => 0) 0 = 0 := by
  rw [wpFold_eq_wpFold_withHole]
  have h : (fun o : Option α => o.elim (0 : ℝ≥0∞) fun _ => 0) = fun _ => 0 :=
    funext fun o => by cases o <;> rfl
  rw [h, FreeM.wpFold_lintegral_zero]

variable [∀ a, MeasurableSingletonClass (P.B a)]

/-- The reading of a context under the integration specification is affine in the value at the
hole. Its slope is the reach of the context, and its constant is the reading with zero at the
hole. -/
theorem wpFold_lintegral (ctx : Context P α) (post : α → ℝ≥0∞) (x : ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) ctx post x =
      reach ν ctx * x + wpFold (OpSpec.lintegral ν) ctx post 0 := by
  induction ctx generalizing x with
  | nil => simp
  | cons fr ctx ih =>
    have key (y : ℝ≥0∞) : wpFold (OpSpec.lintegral ν) (fr :: ctx) post y =
        ν fr.fst.1 {fr.fst.2} * wpFold (OpSpec.lintegral ν) ctx post y +
          ∫⁻ b, (if h : b = fr.fst.2 then 0
            else FreeM.wpFold (OpSpec.lintegral ν) (fr.snd ⟨b, h⟩) post) ∂ν fr.fst.1 :=
      lintegral_dite_eq_singleton (ν fr.fst.1) fr.fst.2 _
        fun b => FreeM.wpFold (OpSpec.lintegral ν) (fr.snd b) post
    rw [key x, key 0, ih x, reach_cons]
    ring

/-- The reach of a context is the integral, over the context run as a program, of the indicator
of ending at the hole. -/
theorem reach_eq_wpFold_withHole (ctx : Context P α) :
    reach ν ctx =
      FreeM.wpFold (OpSpec.lintegral ν) (withHole ctx) fun o => o.elim 1 fun _ => 0 := by
  rw [← wpFold_eq_wpFold_withHole, wpFold_lintegral, wpFold_lintegral_zero, mul_one, add_zero]

/-- Over discrete answers, the reach of a context is the mass with which the context, run as a
program, ends at its hole. -/
theorem measureFold_withHole_singleton_none [∀ a, DiscreteMeasurableSpace (P.B a)]
    [MeasurableSpace (Option α)] (h : MeasurableSet ({none} : Set (Option α)))
    (ctx : Context P α) :
    measureFold ν (withHole ctx) {none} = reach ν ctx := by
  rw [measureFold_apply_eq_wpFold ν _ h, reach_eq_wpFold_withHole]
  congr 1
  funext o
  cases o <;> simp

end Affine

end Context

/-! ## The integral of a plugged program -/

section Plug

variable [∀ a, DecidableEq (P.B a)] [∀ a, MeasurableSingletonClass (P.B a)]

/-- The integral of a plugged program is affine in the integral of the program at the hole. Its
slope is the reach of the context. -/
theorem wpFold_lintegral_plug (ctx : Context P α) (r : FreeM P α) (post : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) (Context.plug ctx r) post =
      Context.reach ν ctx * wpFold (OpSpec.lintegral ν) r post +
        Context.wpFold (OpSpec.lintegral ν) ctx post 0 := by
  rw [wpFold_plug, Context.wpFold_lintegral]

/-- Replacing the program at a hole changes the integral by the reach of the hole times the
change of the integral there. The statement has no subtraction. -/
theorem wpFold_lintegral_plug_add (ctx : Context P α) (r r' : FreeM P α) (post : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) (Context.plug ctx r) post +
        Context.reach ν ctx * wpFold (OpSpec.lintegral ν) r' post =
      wpFold (OpSpec.lintegral ν) (Context.plug ctx r') post +
        Context.reach ν ctx * wpFold (OpSpec.lintegral ν) r post := by
  rw [wpFold_lintegral_plug, wpFold_lintegral_plug]
  ring

/-- Two programs that differ only below a hole have integrals that differ by at most the reach
of the hole times the integral there. -/
theorem wpFold_lintegral_plug_le_add (ctx : Context P α) (r r' : FreeM P α)
    (post : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) (Context.plug ctx r) post ≤
      wpFold (OpSpec.lintegral ν) (Context.plug ctx r') post +
        Context.reach ν ctx * wpFold (OpSpec.lintegral ν) r post := by
  rw [← wpFold_lintegral_plug_add]
  exact le_self_add

/-- The integral of a program, split at a cursor: the reach of the cursor times the integral of
its residual, plus the integral over the runs that leave the cursor's context. -/
theorem Cursor.Spine.wpFold_lintegral_eq {program residual : FreeM P α}
    (spine : Cursor.Spine program residual) (post : α → ℝ≥0∞) :
    wpFold (OpSpec.lintegral ν) program post =
      Context.reach ν spine.toContext * wpFold (OpSpec.lintegral ν) residual post +
        Context.wpFold (OpSpec.lintegral ν) spine.toContext post 0 := by
  rw [← Cursor.Spine.wpFold_toContext (OpSpec.lintegral ν) spine post,
    Context.wpFold_lintegral]

end Plug

end FreeM

end PFunctor
