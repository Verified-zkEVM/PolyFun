/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bas Spitters
-/

module

public import PolyFun.PFunctor.Handler.Stateful.Link

/-!
# Systems with an initial state, and their wiring

A `PSys m τ P` is a stateful handler of the interface `P` over a monad `m`, together with an
initial state. A client program over `P` observes the system through `view`, which runs the
program from the initial state and discards the final state. Wiring a stateful package in front of
a system gives a system on the exported interface of the package. All statements hold in an
arbitrary lawful monad.

## Main definitions

* `PFunctor.Handler.Stateful.PSys`: a handler with its initial state.
* `PFunctor.Handler.Stateful.PSys.wire`: a stateful package installed in front of a system.
* `PFunctor.Handler.Stateful.PSys.view`: the result of a client program run against a system.
* `PFunctor.Handler.Stateful.PSys.mapState`: transport of the state along an equivalence.
* `PFunctor.Handler.Stateful.PSys.rewire`: a stateless wiring installed in front of a system.
* `PFunctor.Handler.Stateful.PSys.par`: parallel composition on the sum of the interfaces.

## Main results

* `PFunctor.Handler.Stateful.PSys.view_wire`: the view of a wired system is the view of the inner
  system on the program produced by the package.
* `PFunctor.Handler.Stateful.PSys.wire_wire`: wiring is associative up to reassociation of states.
* `PFunctor.Handler.Stateful.PSys.wire_id`, `PFunctor.Handler.Stateful.PSys.rewire_id` and
  `PFunctor.Handler.Stateful.PSys.rewire_comp`: identity and composition laws.
* `PFunctor.Handler.Stateful.PSys.wire_sumMap_par`: wiring and parallel composition interchange.
-/

@[expose] public section

universe u v uP uQ uM uM₁ uM₂ uE uE₁ uE₂ uI

namespace PFunctor
namespace Handler
namespace Stateful

/-- A system on the interface `P` over the monad `m`: an initial state and a stateful handler. -/
structure PSys (m : Type u → Type v) (τ : Type u) (P : PFunctor.{uP, u}) where
  /-- Initial state. -/
  init : τ
  /-- The handler of the requests. -/
  step : Stateful m τ P

namespace PSys

variable {m : Type u → Type v} {τ υ σ ρ ζ : Type u}
variable {P : PFunctor.{uP, u}} {Q : PFunctor.{uQ, u}} {M : PFunctor.{uM, u}}
variable {E : PFunctor.{uE, u}} {I : PFunctor.{uI, u}}

/-- A stateful package installed in front of a system. The package state comes first. -/
def wire [Monad m] (o : Stateful (FreeM M) σ E) (s : σ) (X : PSys m τ M) : PSys m (σ × τ) E :=
  ⟨(s, X.init), o.link X.step⟩

/-- The result of a client program run against the system from its initial state. -/
def view [Monad m] (X : PSys m τ P) (x : FreeM P ζ) : m ζ :=
  Prod.fst <$> X.step.run x X.init

/-- Transport of the state of a system along an equivalence. -/
def mapState [Functor m] (e : τ ≃ υ) (X : PSys m τ P) : PSys m υ P :=
  ⟨e X.init, stateCongr e X.step⟩

/-- A stateless wiring installed in front of a system. -/
def rewire [Monad m] (f : Handler (FreeM M) E) (X : PSys m τ M) : PSys m τ E :=
  ⟨X.init, X.step.reindex f⟩

/-- Parallel composition of two systems, on the sum of the interfaces and the product of the
states. -/
def par [Functor m] (X : PSys m τ P) (Y : PSys m υ Q) :
    PSys m (τ × υ) (P + Q : PFunctor.{max uP uQ, u}) :=
  ⟨(X.init, Y.init), Stateful.sum X.step Y.step⟩

/-- A client program sees a wired system as the inner system sees the program that the package
produces from it. -/
@[simp, grind =]
theorem view_wire [Monad m] [LawfulMonad m] (o : Stateful (FreeM M) σ E) (s : σ)
    (X : PSys m τ M) (x : FreeM E ζ) :
    (wire o s X).view x = Prod.fst <$> X.view (o.run x s) := by
  simp [view, wire, run_link]

/-- Transporting the state does not change the view. -/
@[simp, grind =]
theorem view_mapState [Monad m] [LawfulMonad m] (e : τ ≃ υ) (X : PSys m τ P) (x : FreeM P ζ) :
    (X.mapState e).view x = X.view x := by
  simp [view, mapState, run_stateCongr]

/-- The view of a rewired system is the view of the system on the translated program. -/
@[simp, grind =]
theorem view_rewire [Monad m] [LawfulMonad m] (f : Handler (FreeM M) E) (X : PSys m τ M)
    (x : FreeM E ζ) : (rewire f X).view x = X.view (x.liftM f) := by
  simp [view, rewire, run_reindex]

/-- Wiring a linked package is wiring the two packages in turn, up to reassociation of the
states. -/
theorem wire_wire [Monad m] [LawfulMonad m] (a : Stateful (FreeM M) σ E)
    (b : Stateful (FreeM I) ρ M) (s : σ) (r : ρ) (X : PSys m τ I) :
    wire (a.link b) (s, r) X =
      (wire a s (wire b r X)).mapState (_root_.Equiv.prodAssoc σ ρ τ).symm := by
  simp [wire, mapState, link_assoc]

/-- Wiring the identity package adds a trivial state component. -/
@[simp]
theorem wire_id [Monad m] [LawfulMonad m] (X : PSys m τ M) :
    wire (lift (S := PUnit.{u + 1}) (Handler.id M)) PUnit.unit X =
      X.mapState (_root_.Equiv.punitProd τ).symm := by
  simp [wire, mapState, lift_id_link]

/-- Rewiring along the identity handler does nothing. -/
@[simp, grind =]
theorem rewire_id [Monad m] [LawfulMonad m] (X : PSys m τ M) : rewire (Handler.id M) X = X := by
  simp [rewire]

/-- Rewiring twice is rewiring along the composite handler. -/
@[simp, grind =]
theorem rewire_comp [Monad m] [LawfulMonad m] (g : Handler (FreeM I) M)
    (f : Handler (FreeM M) E) (X : PSys m τ I) :
    rewire f (rewire g X) = rewire (g.comp f) X := by
  simp [rewire, reindex_comp]

/-- **Interchange.** Wiring a parallel package into a parallel system is the parallel composite of
the two wired systems, up to the exchange of the middle state components. -/
theorem wire_sumMap_par [Monad m] [LawfulMonad m] {M₁ : PFunctor.{uM₁, u}}
    {M₂ : PFunctor.{uM₂, u}} {E₁ : PFunctor.{uE₁, u}} {E₂ : PFunctor.{uE₂, u}}
    {σ₁ σ₂ τ₁ τ₂ : Type u} (o₁ : Stateful (FreeM M₁) σ₁ E₁) (o₂ : Stateful (FreeM M₂) σ₂ E₂)
    (s₁ : σ₁) (s₂ : σ₂) (X₁ : PSys m τ₁ M₁) (X₂ : PSys m τ₂ M₂) :
    wire (sumMap o₁ o₂) (s₁, s₂) (par X₁ X₂) =
      (par (wire o₁ s₁ X₁) (wire o₂ s₂ X₂)).mapState
        (_root_.Equiv.prodProdProdComm σ₁ τ₁ σ₂ τ₂) := by
  simp [wire, par, mapState, sumMap_link_sum]

end PSys
end Stateful
end Handler
end PFunctor
