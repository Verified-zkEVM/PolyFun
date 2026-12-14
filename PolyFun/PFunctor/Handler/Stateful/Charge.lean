/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Handler.Charge
public import PolyFun.PFunctor.Handler.Stateful.Link

/-!
# Charge certificates for stateful packages

A stateful package `Stateful (FreeM Q) σ P` answers each call of `P` with a `Q`-program that also
updates a private state. It is within a charge when, from every state, the program answering a
call at `a` stays within `c a` under the target charge `d` (`Stateful.WithinCharge`).

* A stateless certificate lifts to any state (`Handler.WithinCharge.lift`).
* A certificate pushes forward along a change of cost type (`Stateful.WithinCharge.map`), which
  plays the role of the exchange of a costed handler.
* Certificates compose along `Stateful.link`, which runs the outer package's programs through the
  inner package (`Stateful.WithinCharge.link`). Linking chains the layers of a cost argument
  with private state: a protocol implemented by a stateful algorithm, implemented in turn by a
  stateful machine model.
* A program within budget, run through a certified package from any state, is within the same
  budget (`Stateful.WithinCharge.run`), by `FreeM.IsChargeBound.run_liftM`.

## Main definitions

* `PFunctor.Handler.Stateful.WithinCharge`: from every state, each call's program stays within
  its charge.

## Main statements

* `PFunctor.Handler.Stateful.runReduction_isChargeBound` adds setup and finalization costs
  to the client budget after converting it to target units.

* `PFunctor.Handler.Stateful.WithinCharge.link`: certificates compose along `link`.
* `PFunctor.Handler.Stateful.WithinCharge.run`: a program within budget runs through a certified
  package within the same budget.
* `PFunctor.Handler.WithinCharge.lift`: a stateless certificate holds from every state.
-/

@[expose] public section

universe u uE uM uMB uI uIB w

namespace PFunctor

namespace Handler

namespace Stateful

variable {S T : Type u} {E : PFunctor.{uE, u}} {M : PFunctor.{uM, uMB}} {I : PFunctor.{uI, uIB}}
  {ω : Type w}

/-- A charge certificate for a stateful package `h`: from every state `s`, the program answering
each call at `a` stays within `c a` under the target charge `d`, starting from nothing spent. A
call of that program whose answer type is empty is still charged, as in `FreeM.IsChargeBound`. -/
def WithinCharge [Add ω] [LE ω] [Zero ω] (h : Stateful (FreeM M) S E) (d : M.A → ω)
    (c : E.A → ω) : Prop :=
  ∀ a s, ((h a).run s).IsChargeBound d (c a)

variable [AddMonoid ω] [Preorder ω]

/-- A certificate pushes forward along a monotone additive map of cost types. -/
theorem WithinCharge.map {ω' : Type*} [AddZeroClass ω'] [Preorder ω']
    {h : Stateful (FreeM M) S E} {d : M.A → ω} {c : E.A → ω} (hh : h.WithinCharge d c)
    (φ : ω →+o ω') : h.WithinCharge (φ ∘ d) (φ ∘ c) := fun a s => by
  simpa using (hh a s).map φ

variable [AddLeftMono ω] [AddRightMono ω]

/-- **Certificates compose along `link`.** If the outer package answers each call within `c a`
under `d`, and the inner package answers each of those calls within `d` under `e`, the linked
package answers each call within `c a` under `e`. The middle interface answers in `Type u`, since
the inner package implements it. -/
theorem WithinCharge.link {M : PFunctor.{uM, u}} {outer : Stateful (FreeM M) S E}
    {inner : Stateful (FreeM I) T M}
    {c : E.A → ω} {d : M.A → ω} {e : I.A → ω} (ho : outer.WithinCharge d c)
    (hi : inner.WithinCharge e d) : (outer.link inner).WithinCharge e c := by
  rintro a ⟨s, t⟩
  rw [link_apply_run, FreeM.isChargeBound_map_iff']
  exact (ho a s).run_liftM inner hi t

/-- A program within budget, run through a certified package from any state, stays within the
budget. -/
theorem WithinCharge.run {h : Stateful (FreeM M) S E} {d : M.A → ω} {c : E.A → ω}
    (hh : h.WithinCharge d c) {α : Type u} {x : FreeM E α} {B s : ω}
    (hx : x.IsChargeBound c B s) (σ₀ : S) : (h.run x σ₀).IsChargeBound d B s :=
  hx.run_liftM h hh σ₀

/-- Run a client through a stateful implementation between two fixed-budget stages.
The setup result selects the implementation and initial state. The final stage can inspect
the client result and the last state. Only the client's budget changes units. -/
theorem runReduction_isChargeBound [CanonicallyOrderedAdd ω] {ν : Type*} [AddMonoid ν]
    [Preorder ν] {σ α β : Type u} {c : E.A → ν} {d : M.A → ω} {B : ν} {A F : ω}
    {setup : FreeM M σ} {x : FreeM E α} {h : σ → Stateful (FreeM M) S E}
    {finish : σ → α × S → FreeM M β} (init : σ → S) (exchange : ν →+o ω)
    (hs : setup.IsChargeBound d A) (hh : ∀ k, (h k).WithinCharge d (exchange ∘ c))
    (hx : x.IsChargeBound c B) (hf : ∀ k r, (finish k r).IsChargeBound d F) :
    (FreeM.bind setup fun k => FreeM.bind ((h k).run x (init k)) (finish k)).IsChargeBound
      d (A + exchange B + F) := by
  have hcost := hx.map exchange
  rw [map_zero] at hcost
  rw [add_assoc]
  exact hs.bind fun k => ((hh k).run hcost (init k)).bind (hf k)

end Stateful

variable {S : Type u} {E : PFunctor.{uE, u}} {M : PFunctor.{uM, uMB}} {ω : Type w}

/-- A stateless certificate holds from every state of the lifted package. -/
theorem WithinCharge.lift [AddZeroClass ω] [Preorder ω] {h : Handler (FreeM M) E}
    {d : M.A → ω} {c : E.A → ω} (hh : h.WithinCharge d c) :
    (Stateful.lift (S := S) h).WithinCharge d c := by
  intro a s
  simpa [Stateful.lift] using hh a

end Handler

end PFunctor
