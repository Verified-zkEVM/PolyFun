/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.PFunctor.Display

/-!
# Displayed extension across response universes

`PFunctor.Display.liftM_bind`, and the displayed handler it takes, do not require the target
interface's response universe to equal the source response universe.
-/

@[expose] public section

universe uA uA' uB uB' uC uD uC' uD' uF uG

namespace PFunctor.Display.HeterogeneousResponseUniverseTest

variable {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA', uB'}}
  (S : Display.{uA, uB, uC, uD} P)
  (T : Display.{uA', uB', uC', uD'} Q)
  {E E' : Type uB} {F : E → Type uF} {G : E' → Type uG}

example (t : FreeM P E)
    (d : FreeM.Displayed (S.toDisplayedAlgebra F) t)
    (g : E → FreeM P E')
    (dg : (x : E) → F x → FreeM.Displayed (S.toDisplayedAlgebra G) (g x))
    (first : PFunctor.Handler (FreeM Q) P)
    (dfirst : Handler S T first) :=
  S.liftM_bind T t d g dg first dfirst

end PFunctor.Display.HeterogeneousResponseUniverseTest
