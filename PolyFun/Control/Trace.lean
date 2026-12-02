/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Group.Hom.Defs

/-!
# Traces into a monoid

`Control.Trace ω X` is the type `X → ω` for any monoid `ω`.

It is the universal carrier of "stateless effectful trace" data:
each input contributes one element of a fixed monoid `ω`, and pointwise
multiplication (via `Pi.monoid`) gives `Trace ω X` itself the structure of a
monoid.  Nothing in this file requires a monad.

Many bookkeeping and observation patterns share this exact shape and need only a monoid, not a
monad:

* event logs: `ω = PFunctor.TraceList P`, the free monoid on the events of a polynomial
  functor `P` (the polynomial-trace specialisation in `PFunctor/Trace.lean`), for example
  `Interaction.Open.BoundaryAction.emit` with `P = Δ.Out`,
* per-index counts: `ω = ι → ℕ`, a commutative monoid under pointwise addition,
* abstract cost functions: `ω` any commutative monoid (for example `ℝ≥0`).

The monoid axioms are exactly what is needed to turn "one contribution per
input" into a meaningful aggregate over a sequence of inputs.

## Main definitions

* `Control.Trace`: the trace type `X → ω`, a monoid under pointwise multiplication.
* `Control.Trace.precomp`: change the inputs of a trace along `f : Y → X`.
* `Control.Trace.map`: post-compose a trace with a monoid homomorphism.
* `Control.Trace.mapHom`: `map φ` bundled as a monoid homomorphism of trace monoids.

## Implementation notes

The companion file `PolyFun/PFunctor/Trace.lean` specialises this at
`ω = FreeMonoid (Idx P)` for a polynomial functor `P`, recovering the
universal "log of P-events" trace, together with a universal property
`Trace P X → Control.Trace ω X` (`toMonoid`) coming from the free-monoid
universal property.

`Trace` is `@[reducible]` so that `Pi.monoid` and `Pi.commMonoid` apply
directly, and so that other abbreviations of shape `X → ω` can be exhibited as
`Trace`-instances by `rfl`.

## References

* Bonchi, Di Lavore, Romàn, *Effectful Mealy machines and Kleisli
  categories*.
* Hancock, Setzer, *Interactive programs and weakly final coalgebras in
  dependent type theory*.
* [NS24] Niu and Spivak, *Polynomial Functors*; see `REFERENCES.md`.
-/

@[expose] public section

universe u u' u'' v

namespace Control

/--
`Trace ω X` is the type `X → ω` of stateless valuations from inputs `X` into
a monoid `ω`.  It inherits a monoid structure from `Pi.monoid`, with `1`
the constant trace and `*` the pointwise product.

See the module docstring for motivation and examples of the monoid `ω`.
-/
abbrev Trace (ω : Type u) (X : Type v) : Type max u v := X → ω

namespace Trace

variable {ω : Type u} {ω' : Type u'} {ω'' : Type u''} {X Y Z : Type v}

/-- Pre-compose a trace with `f : Y → X`, giving a trace on `Y`. -/
def precomp (f : Y → X) (t : Trace ω X) : Trace ω Y := t ∘ f

/-- Post-compose a trace with a monoid homomorphism. -/
def map [MulOneClass ω] [MulOneClass ω'] (φ : ω →* ω') (t : Trace ω X) :
    Trace ω' X := φ ∘ t

/-! ### Pointwise behaviour of `precomp` -/

@[simp] theorem precomp_apply (f : Y → X) (t : Trace ω X) (y : Y) :
    precomp f t y = t (f y) := rfl

@[simp] theorem precomp_id (t : Trace ω X) : precomp id t = t := rfl

@[simp] theorem precomp_comp (g : Z → Y) (f : Y → X) (t : Trace ω X) :
    precomp g (precomp f t) = precomp (f ∘ g) t := rfl

@[simp] theorem precomp_one [One ω] (f : Y → X) :
    precomp f (1 : Trace ω X) = 1 := rfl

@[simp] theorem precomp_mul [Mul ω] (f : Y → X) (t s : Trace ω X) :
    precomp f (t * s) = precomp f t * precomp f s := rfl

/-! ### Pointwise behaviour of `map` -/

@[simp] theorem map_apply [MulOneClass ω] [MulOneClass ω']
    (φ : ω →* ω') (t : Trace ω X) (x : X) :
    map φ t x = φ (t x) := rfl

@[simp] theorem map_id [MulOneClass ω] (t : Trace ω X) :
    map (MonoidHom.id ω) t = t := rfl

@[simp] theorem map_comp [MulOneClass ω] [MulOneClass ω'] [MulOneClass ω'']
    (g : ω' →* ω'') (f : ω →* ω') (t : Trace ω X) :
    map (g.comp f) t = map g (map f t) := rfl

@[simp] theorem map_precomp [MulOneClass ω] [MulOneClass ω']
    (φ : ω →* ω') (f : Y → X) (t : Trace ω X) :
    map φ (precomp f t) = precomp f (map φ t) := rfl

@[simp] theorem map_one [MulOneClass ω] [MulOneClass ω'] (φ : ω →* ω') :
    map φ (1 : Trace ω X) = 1 := by
  funext x; exact φ.map_one

@[simp] theorem map_mul [MulOneClass ω] [MulOneClass ω'] (φ : ω →* ω')
    (t s : Trace ω X) :
    map φ (t * s) = map φ t * map φ s := by
  funext x; exact φ.map_mul _ _

/--
Bundle `map φ` as a monoid homomorphism on the trace monoid.

This is the manifest algebraic content of `map`: post-composing a trace with
a monoid hom is itself a monoid hom on the pointwise-monoid `Trace ω X`.
Because `Trace ω X` is reducibly the Pi type `X → ω`, this is Mathlib's
`MonoidHom.compLeft`, which needs only `MulOneClass`. -/
def mapHom [MulOneClass ω] [MulOneClass ω'] (φ : ω →* ω') :
    Trace ω X →* Trace ω' X :=
  φ.compLeft X

@[simp] theorem mapHom_apply [MulOneClass ω] [MulOneClass ω'] (φ : ω →* ω') (t : Trace ω X) :
    mapHom φ t = map φ t := rfl

end Trace

end Control
