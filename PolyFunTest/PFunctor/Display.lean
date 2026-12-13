/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.PFunctor.Display

/-!
# Displayed extension and the fiber display of a chart

`PFunctor.Display.liftM_bind`, and the displayed handler it takes, do not require the target
interface's response universe to equal the source response universe.

The chart equivalence `PFunctor.Display.ofChartTotalEquiv` is made of
`PFunctor.Display.ofChartSource` and `PFunctor.Display.ofChartLift`.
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

/-!
## The chart equivalence of a fiber display

The two charts of `ofChartTotalEquiv f` reduce to `ofChartSource f` and `ofChartLift f`, the charts
its docstring names. This fails if the equivalence is rebuilt with a classical inverse.
-/

namespace PFunctor.Display.ChartEquivTest

example {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA', uB'}} (f : Chart Q P) :
    (ofChartTotalEquiv f).toChart = ofChartSource f ∧
      (ofChartTotalEquiv f).invChart = ofChartLift f :=
  ⟨rfl, rfl⟩

end PFunctor.Display.ChartEquivTest
