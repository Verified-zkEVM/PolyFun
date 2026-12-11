/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Control.Monad.Hom.Kleisli
public import PolyFun.PFunctor.Handler.Free

/-!
# Free handlers as functors of Kleisli categories

A free handler `impl : Handler (FreeM Q) P` substitutes a program over `Q` for each request of `P`,
and `FreeM.liftMHom impl : FreeM P →ᵐ FreeM Q` is that substitution as a monad morphism. Its functor
of Kleisli categories (`CategoryTheory.KleisliCat.map`) is `Handler.substFunctor impl`. It sends a
family of programs `program : α → FreeM P β`, an arrow from `α` to `β` of `KleisliCat (FreeM P)`, to
`fun x => (program x).liftM impl`. Substitution is functorial in the handler: the identity free
handler gives the identity functor (`Handler.substFunctor_id`), and `second.comp first` gives the
functor of `first` followed by that of `second` (`Handler.substFunctor_comp`).

The objects of `KleisliCat (FreeM P)` are the types of one universe `Type u`, so `P`, `Q` and `R`
share the answer universe `u`, which is also the universe of the input and result types. Their
position universes are independent. `Handler.comp` and `Handler.liftM_comp` already ask for one
answer universe.

## Main definitions

* `PFunctor.Handler.substFunctor`: substitution of a free handler, as a functor of Kleisli
  categories.

## Main statements

* `PFunctor.Handler.substFunctor_id`, `PFunctor.Handler.substFunctor_comp`: the identity free
  handler gives the identity functor, and a composite of free handlers the composite functor.
-/

@[expose] public section

universe u uA uA' uA''

open CategoryTheory

namespace PFunctor.Handler

variable {P : PFunctor.{uA, u}} {Q : PFunctor.{uA', u}} {R : PFunctor.{uA'', u}}

/-- Substitution of the free handler `impl`, as the functor `KleisliCat (FreeM P) ⥤
KleisliCat (FreeM Q)` of the monad morphism `FreeM.liftMHom impl`. It sends a family of programs
`program : α → FreeM P β` to `fun x => (program x).liftM impl`. -/
def substFunctor (impl : Handler (FreeM Q) P) : KleisliCat (FreeM P) ⥤ KleisliCat (FreeM Q) :=
  KleisliCat.map (FreeM.liftMHom impl)

@[simp] theorem substFunctor_map (impl : Handler (FreeM Q) P) {α β : KleisliCat (FreeM P)}
    (program : α ⟶ β) (x : α) :
    (substFunctor impl).map program x = (program x : FreeM P β).liftM impl :=
  rfl

/-- The identity free handler gives the identity functor. -/
theorem substFunctor_id : substFunctor (Handler.id P) = 𝟭 (KleisliCat (FreeM P)) := by
  rw [substFunctor, ← KleisliCat.map_id]
  exact congrArg KleisliCat.map (MonadHom.ext' fun _ x => FreeM.liftM_lift_eq_self x)

/-- Substituting `second.comp first` is substituting `first`, then `second`. -/
theorem substFunctor_comp (second : Handler (FreeM R) Q) (first : Handler (FreeM Q) P) :
    substFunctor (second.comp first) = substFunctor first ⋙ substFunctor second := by
  rw [substFunctor, substFunctor, substFunctor, ← KleisliCat.map_comp]
  exact congrArg KleisliCat.map (MonadHom.ext' fun _ x => liftM_comp second first x)

end PFunctor.Handler
