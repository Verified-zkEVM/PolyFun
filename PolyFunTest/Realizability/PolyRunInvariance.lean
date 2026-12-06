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

The checks fail if a translation of the input or result encoding stops preserving polynomial runs,
or if the whole-boundary equivalence stops composing the interface, input and result steps.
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

end PFunctor.PolyRunInvarianceTest
