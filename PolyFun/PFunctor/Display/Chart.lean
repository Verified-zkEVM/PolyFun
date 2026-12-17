/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.PFunctor.Display.Basic
public import PolyFun.PFunctor.Chart.Basic

/-!
# Displays as polynomial charts

A display `S` over `P` has a total polynomial `S.total`. Its positions pair a base position
with a displayed position above it, and its directions pair a base direction with a displayed
direction above it. The chart `S.forget : Chart S.total P` projects these pairs back to `P`.

Conversely, `Display.ofChart f` takes the literal fibers of an arbitrary chart
`f : Chart Q P`. Its displayed positions and directions therefore contain equality witnesses.
`Display.ofChartTotalEquiv` shows that the total polynomial of this display is
chart-equivalent to `Q`. In this sense displays are a fiberwise normal form for charts into `P`.

## Main definitions

* `PFunctor.Display.total`: the total polynomial of a display.
* `PFunctor.Display.forget`: the chart from the total polynomial to the base.
* `PFunctor.Display.ofChart`: the display of the fibers of a chart into `P`.
* `PFunctor.Display.ofChartTotalEquiv`: the total polynomial of `ofChart f` is
  chart-equivalent to the source of `f`.

## Implementation notes

`forget` and `ofChartTotalEquiv` compare displays with charts; they do not replace displays
as the primary representation. Keeping the fibers as `PFunctor.Display.position` and
`PFunctor.Display.direction` avoids the equality transports needed to recover them from an
arbitrary chart. A display is the better choice when the fibers are the primitive data.
-/

@[expose] public section

universe uA uB uC uD uA' uB'

namespace PFunctor
namespace Display

variable {P : PFunctor.{uA, uB}}

/-- The total polynomial of a display. Its positions pair a base position
with a displayed position, and its directions pair a base direction with a
displayed direction above it. -/
def total (S : Display.{uA, uB, uC, uD} P) :
    PFunctor.{max uA uC, max uB uD} where
  A := Σ a, S.position a
  B ac := Σ b, S.direction ac.1 ac.2 b

@[simp]
theorem total_A (S : Display.{uA, uB, uC, uD} P) :
    S.total.A = (Σ a, S.position a) :=
  rfl

@[simp]
theorem total_B (S : Display.{uA, uB, uC, uD} P)
    (a : P.A) (c : S.position a) :
    S.total.B ⟨a, c⟩ = (Σ b, S.direction a c b) :=
  rfl

/-- The chart forgetting displayed positions and directions. -/
def forget (S : Display.{uA, uB, uC, uD} P) : Chart S.total P where
  toFunA ac := ac.1
  toFunB _ bd := bd.1

@[simp]
theorem forget_toFunA (S : Display.{uA, uB, uC, uD} P)
    (a : P.A) (c : S.position a) :
    S.forget.toFunA ⟨a, c⟩ = a :=
  rfl

@[simp]
theorem forget_toFunB (S : Display.{uA, uB, uC, uD} P)
    (a : P.A) (c : S.position a) (b : P.B a)
    (d : S.direction a c b) :
    S.forget.toFunB ⟨a, c⟩ ⟨b, d⟩ = b :=
  rfl

/-! ## Recovering fibers from a chart -/

/-- The display whose positions and directions are the literal fibers of a
chart into `P`.

Unlike a primitive display, this representation carries equality witnesses
and transports because the source polynomial was not originally presented as
dependent fibers over `P`. -/
def ofChart {Q : PFunctor.{uA', uB'}} (f : Chart Q P) :
    Display.{uA, uB, uA', uB'} P where
  position a := {q : Q.A // f.toFunA q = a}
  direction _a q b :=
    {d : Q.B q.val // q.property ▸ f.toFunB q.val d = b}

@[simp]
theorem ofChart_position {Q : PFunctor.{uA', uB'}} (f : Chart Q P)
    (a : P.A) :
    (ofChart f).position a = {q : Q.A // f.toFunA q = a} :=
  rfl

@[simp]
theorem ofChart_direction {Q : PFunctor.{uA', uB'}} (f : Chart Q P)
    (a : P.A) (q : (ofChart f).position a) (b : P.B a) :
    (ofChart f).direction a q b =
      {d : Q.B q.val // q.property ▸ f.toFunB q.val d = b} :=
  rfl

/-- Forget the equality witnesses in the total polynomial of the fiber display
of a chart. -/
def ofChartSource {Q : PFunctor.{uA', uB'}} (f : Chart Q P) :
    Chart (ofChart f).total Q where
  toFunA aq := aq.2.val
  toFunB _ bd := bd.2.val

/-- Present each source position and direction as an inhabitant of its literal
fiber in `ofChart f`. -/
def ofChartLift {Q : PFunctor.{uA', uB'}} (f : Chart Q P) :
    Chart Q (ofChart f).total where
  toFunA q := ⟨f.toFunA q, ⟨q, rfl⟩⟩
  toFunB q d := ⟨f.toFunB q d, ⟨d, rfl⟩⟩

@[simp]
theorem ofChartSource_toFunA {Q : PFunctor.{uA', uB'}} (f : Chart Q P)
    (a : P.A) (q : (ofChart f).position a) :
    (ofChartSource f).toFunA ⟨a, q⟩ = q.val :=
  rfl

@[simp]
theorem ofChartSource_toFunB {Q : PFunctor.{uA', uB'}} (f : Chart Q P)
    (a : P.A) (q : (ofChart f).position a) (b : P.B a)
    (d : (ofChart f).direction a q b) :
    (ofChartSource f).toFunB ⟨a, q⟩ ⟨b, d⟩ = d.val :=
  rfl

@[simp]
theorem ofChartLift_toFunA {Q : PFunctor.{uA', uB'}} (f : Chart Q P)
    (q : Q.A) :
    (ofChartLift f).toFunA q = ⟨f.toFunA q, ⟨q, rfl⟩⟩ :=
  rfl

@[simp]
theorem ofChartLift_toFunB {Q : PFunctor.{uA', uB'}} (f : Chart Q P)
    (q : Q.A) (d : Q.B q) :
    (ofChartLift f).toFunB q d = ⟨f.toFunB q d, ⟨d, rfl⟩⟩ :=
  rfl

/-- The total polynomial of the literal fiber display of a chart `f : Chart Q P` is
chart-equivalent to `Q`: `ofChartSource f` forgets the equality witnesses and
`ofChartLift f` places each position and direction of `Q` in its own fiber. -/
def ofChartTotalEquiv {Q : PFunctor.{uA', uB'}} (f : Chart Q P) :
    (ofChart f).total ≃c Q where
  toChart := ofChartSource f
  invChart := ofChartLift f
  left_inv := by
    ext ac bd <;> obtain ⟨a, q, hq⟩ := ac <;> cases hq
    · rfl
    · obtain ⟨b, d, hd⟩ := bd
      cases hd
      rfl
  right_inv := rfl

end Display
end PFunctor
