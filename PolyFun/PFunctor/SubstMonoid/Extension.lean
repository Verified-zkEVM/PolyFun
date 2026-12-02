/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.SubstMonoid
public import PolyFun.Control.Monad.Hom

/-!
# Extensions of substitution monoids

The unit and multiplication of a substitution monoid `M` equip the extension of its carrier,
`M.carrier.Obj α` for `α` in the direction universe, with a lawful monad. Each lens acts on
extensions through
`PFunctor.Lens.mapObj`, which turns the unit and multiplication lenses into `pure` and `bind`.
This file connects monoid objects for polynomial substitution with ordinary monads on types.

## Main definitions

* `PFunctor.SubstMonoid.Extension`: the extension of the carrier of a substitution monoid.
* `PFunctor.SubstMonoid.Extension.pure`, `PFunctor.SubstMonoid.Extension.bind`: the unit and
  bind induced by the unit and multiplication lenses.
* `PFunctor.SubstMonoid.Extension.instMonad`, `PFunctor.SubstMonoid.Extension.instLawfulMonad`:
  the monad on the extension and its laws.
* `PFunctor.SubstMonoid.Hom.toMonadHom`: the monad morphism induced by a substitution monoid
  homomorphism.
-/

@[expose] public section

universe uA uB

namespace PFunctor

namespace SubstMonoid

/-- The extension of the carrier polynomial of a substitution monoid.  It is
kept as a named type constructor so its monad instance determines the source
substitution monoid unambiguously. -/
@[reducible]
def Extension (M : SubstMonoid.{uA, uB}) (α : Type uB) : Type (max uA uB) :=
  M.carrier.Obj α

namespace Extension

variable (M : SubstMonoid.{uA, uB})

/-- The extension-level unit induced by the polynomial unit lens. -/
def pure {α : Type uB} (x : α) : Extension M α :=
  Lens.mapObj M.one
    (Obj.mk PUnit.unit (fun _ => x) : y.{max uA uB, uB}.Obj α)

/-- The extension-level bind induced by polynomial substitution. -/
def bind {α β : Type uB} (x : Extension M α) (f : α → Extension M β) : Extension M β :=
  Lens.mapObj M.mul
    (Obj.mk ⟨x.fst, fun d => (f (x.snd d)).fst⟩
      (fun direction => (f (x.snd direction.1)).snd direction.2) :
      (M.carrier ◃ M.carrier).Obj β)

/-- The monad on the extension of a substitution monoid, with `pure` and `bind` from its
unit and multiplication lenses. -/
instance instMonad : Monad (Extension M) where
  pure := pure M
  bind := bind M

@[simp]
theorem pure_def {α : Type uB} (x : α) : (Pure.pure x : Extension M α) = pure M x :=
  rfl

@[simp]
theorem bind_def {α β : Type uB} (x : Extension M α) (f : α → Extension M β) :
    x >>= f = bind M x f :=
  rfl

theorem pure_bind {α β : Type uB} (x : α) (f : α → Extension M β) :
    (Pure.pure x : Extension M α) >>= f = f x :=
  congrArg (fun lens => Lens.mapObj lens (f x)) M.one_mul

theorem bind_pure {α : Type uB} (x : Extension M α) :
    x >>= (fun y => (Pure.pure y : Extension M α)) = x :=
  congrArg (fun lens => Lens.mapObj lens x) M.mul_one

theorem bind_assoc {α β γ : Type uB} (x : Extension M α) (f : α → Extension M β)
    (g : β → Extension M γ) : (x >>= f) >>= g = x >>= fun y => f y >>= g :=
  let source : ((M.carrier ◃ M.carrier) ◃ M.carrier).Obj γ :=
    Obj.mk ⟨⟨x.fst, fun d => (f (x.snd d)).fst⟩,
        fun direction => (g ((f (x.snd direction.1)).snd direction.2)).fst⟩
      (fun direction =>
        (g ((f (x.snd direction.1.1)).snd direction.1.2)).snd direction.2)
  congrArg (fun lens => Lens.mapObj lens source) M.mul_assoc

/-- The substitution monoid laws make the extension a lawful monad. -/
instance instLawfulMonad : LawfulMonad (Extension M) := LawfulMonad.mk'
  (bind_pure_comp := by
    intro α β f x
    exact congrArg
      (fun lens => Lens.mapObj lens (Obj.mk x.fst (f ∘ x.snd) : M.carrier.Obj β)) M.mul_one)
  (id_map := fun _ => rfl)
  (pure_bind := pure_bind M)
  (bind_assoc := bind_assoc M)

end Extension

namespace Hom

variable {M N : SubstMonoid.{uA, uB}}

/-- A substitution-monoid homomorphism induces a monad homomorphism between
the extensions of its carrier polynomials. -/
def toMonadHom (f : SubstMonoid.Hom M N) : (Extension M) →ᵐ (Extension N) where
  toFun _ := Lens.mapObj f.toLens
  toFun_pure' x :=
    congrArg (fun lens => Lens.mapObj lens
      (Obj.mk PUnit.unit (fun _ => x) : y.{max uA uB, uB}.Obj _)) f.map_one
  toFun_bind' x k :=
    let source : (M.carrier ◃ M.carrier).Obj _ :=
      Obj.mk ⟨x.fst, fun d => (k (x.snd d)).fst⟩
        (fun direction => (k (x.snd direction.1)).snd direction.2)
    congrArg (fun lens => Lens.mapObj lens source) f.map_mul

@[simp]
theorem toMonadHom_apply (f : SubstMonoid.Hom M N) {α : Type uB} (x : Extension M α) :
    f.toMonadHom x = Lens.mapObj f.toLens x :=
  rfl

end Hom

end SubstMonoid

end PFunctor
