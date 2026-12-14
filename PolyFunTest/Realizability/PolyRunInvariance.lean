/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Realizability.PolyRunInvariance
public import PolyFunTest.Realizability.PolyRunClosure

/-!
# Representation invariance checks for polynomial runs

On the `polySize` fixture of `PolyFunTest.Realizability.PolyRunClosure`, the call `n`, answered by
some `b ≤ n` and returning `n + b`, keeps a polynomial run when its input, its result, or both are
encoded at twice their size. Doubling a size is a translation in both directions.

The same call keeps its run, by the same machine, with all four boundary encodings doubled and
no admissible tag test. Along the inclusion of `polySize` into the class of all functions, which
keeps sizes, the call keeps a polynomial run; the inclusion into the same class with every size
zero is not a refinement that keeps sizes.

The checks fail if a translation of the input or result encoding stops preserving polynomial runs,
or if the whole-boundary equivalence stops composing the interface, input and result steps. They
also fail if translating whole boundaries starts to need a tag test, or if a refinement that forgets
sizes satisfies `Refines.IsPolySized`.
-/

@[expose] public section

namespace PFunctor.PolyRunInvarianceTest

open DynSystem DynSystem.DynComputation StepClass PolyRunClosureTest

/-- Doubling a size is a polynomial bound, and so is halving it. -/
theorem polyTranslatable_double {A : Type} (a : polySize.Str A) :
    PolyTranslatable (C := polySize) a fun x => 2 * a x where
  forward := ⟨2, 1, fun x => by
    change 2 * a x ≤ 2 * (a x + 1) ^ 1
    rw [pow_one]
    omega⟩
  backward := ⟨1, 1, fun x => le_one_mul_succ_pow_one (by
    change a x ≤ 2 * a x
    omega)⟩

/-- The call `n`, answered by some `b ≤ n` and returning `n + b`, has a polynomial run. -/
theorem call_isPolyRealizableOn : IsPolyRealizableOn polySize bd allows Set.univ fun n =>
    (FreeM.lift n).bind fun direction => FreeM.pure (n + direction) :=
  ⟨callRun, PolyRun.implements_call hquery hanswer htag _⟩

/-- The call keeps a polynomial run with its input encoded at twice its size. -/
example : IsPolyRealizableOn polySize (bd.withInput fun n => 2 * n) allows Set.univ fun n =>
    (FreeM.lift n).bind fun direction => FreeM.pure (n + direction) :=
  (isPolyRealizableOn_withInput_iff (polyTranslatable_double bd.input)).2 call_isPolyRealizableOn

/-- The call keeps a polynomial run with its result encoded at twice its size. -/
example : IsPolyRealizableOn polySize (bd.withOut fun n => 2 * n) allows Set.univ fun n =>
    (FreeM.lift n).bind fun direction => FreeM.pure (n + direction) :=
  (isPolyRealizableOn_withOut_iff (polyTranslatable_double bd.out)).2 call_isPolyRealizableOn

/-- The call keeps a polynomial run with both its input and its result encoded at twice their size,
through the whole-boundary equivalence. -/
example : IsPolyRealizableOn polySize ⟨fun n => 2 * n, fun n => 2 * n, bd.pos, bd.idx⟩ allows
    Set.univ fun n => (FreeM.lift n).bind fun direction => FreeM.pure (n + direction) :=
  (isPolyRealizableOn_iff_of_polyTranslatable
    (bd' := ⟨fun n => 2 * n, fun n => 2 * n, bd.pos, bd.idx⟩) (polyTranslatable_double bd.input)
    (polyTranslatable_double bd.out) htag htag).1 call_isPolyRealizableOn

/-- The call keeps a polynomial run, by the same machine, with all four boundary encodings at
twice their size. No admissible tag test is needed. -/
example : IsPolyRealizableOn polySize
    ⟨fun n => 2 * n, fun n => 2 * n, fun n => 2 * n, fun index => 2 * bd.idx index⟩ allows
    Set.univ fun n => (FreeM.lift n).bind fun direction => FreeM.pure (n + direction) :=
  (isPolyRealizableOn_iff_of_boundary_polyTranslatable
    (bd' := ⟨fun n => 2 * n, fun n => 2 * n, fun n => 2 * n, fun index => 2 * bd.idx index⟩)
    ⟨polyTranslatable_double bd.input, polyTranslatable_double bd.out,
      polyTranslatable_double bd.pos, polyTranslatable_double bd.idx⟩).1 call_isPolyRealizableOn

/-! ## Refinements of step classes -/

/-- Every function, with a size function as the representation of a type, and the products, sums
and optional values of `polySize`. -/
def allFns : StepClass.{0, 0} where
  Str A := A → ℕ
  Hom _ _ _ := True
  id_mem _ := trivial
  comp_mem _ _ := trivial

instance : allFns.HasProd where
  prod a b xy := a xy.1 + b xy.2
  fst_mem _ _ := trivial
  snd_mem _ _ := trivial
  pair_mem _ _ := trivial

instance : allFns.HasSum where
  sum a b := Sum.elim a b
  inl_mem _ _ := trivial
  inr_mem _ _ := trivial
  elim_mem _ _ := trivial

instance : allFns.HasOption where
  option a o := o.elim 0 a
  omap_mem _ := trivial
  none_mem _ _ := trivial
  obindCtx_mem _ := trivial
  some_mem _ := trivial

instance : allFns.HasSize where
  size a x := a x

/-- The inclusion of `polySize` into `allFns`, with the same representations. -/
def toAllFns : polySize.Refines allFns where
  str a := a
  hom _ := trivial
  str_prod _ _ := rfl
  str_sum _ _ := rfl
  str_option _ := rfl

/-- The inclusion keeps sizes. -/
theorem isPolySized_toAllFns : toAllFns.IsPolySized where
  size_str_le a := isPolyBounded_size (C := polySize) a
  size_le_size_str a := isPolyBounded_size (C := allFns) a

/-- The call keeps a polynomial run in the class of all functions. -/
example : IsPolyRealizableOn allFns (bd.mapRefines toAllFns) allows Set.univ fun n =>
    (FreeM.lift n).bind fun direction => FreeM.pure (n + direction) :=
  call_isPolyRealizableOn.mapRefines toAllFns isPolySized_toAllFns

/-- `allFns` with every size zero. -/
def zeroSizes : StepClass.{0, 0} := allFns

instance : zeroSizes.HasProd := inferInstanceAs allFns.HasProd

instance : zeroSizes.HasSum := inferInstanceAs allFns.HasSum

instance : zeroSizes.HasOption := inferInstanceAs allFns.HasOption

instance : zeroSizes.HasSize where
  size _ _ := 0

/-- The inclusion of `polySize` into `zeroSizes`, which forgets sizes. -/
def toZeroSizes : polySize.Refines zeroSizes where
  str a := a
  hom _ := trivial
  str_prod _ _ := rfl
  str_sum _ _ := rfl
  str_option _ := rfl

/-- A refinement that forgets sizes does not keep them: no constant bounds every natural number,
so the size of `n` under the identity encoding is not polynomial in the zero size. -/
theorem not_isPolySized_toZeroSizes : ¬ toZeroSizes.IsPolySized := by
  intro h
  obtain ⟨c, d, hle⟩ := h.size_le_size_str (A := ℕ) id
  have hc : c + 1 ≤ c * (0 + 1) ^ d := hle (c + 1)
  simp at hc

end PFunctor.PolyRunInvarianceTest
