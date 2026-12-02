/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.PFunctor.Display.Handler
public import PolyFun.PFunctor.Free.Universal

/-!
# Free handlers as polynomial Kleisli lenses

A free handler `Handler (FreeM Q) P` assigns to every `P`-operation a well-founded
`Q`-program whose leaves are labelled by the answer returned to the original
operation.  The polynomial extension equivalence for `FreeP Q` packages
exactly the same data as a lens `P ⇆ FreeP Q`.

This file makes that identification structural and shows that it preserves
identity and composition:

* `Handler.id` is `FreeP.generator`;
* `Handler.comp` is composition with the universal `FreeP.foldLens` into
  `FreeP.substMonoid`.

The file therefore defines no category of its own: free handlers inherit identity and
composition from lenses into free polynomials.

## Main definitions

* `PFunctor.Handler.toFreeLens`, `PFunctor.Handler.ofFreeLens`: a free handler as a lens
  `P ⇆ FreeP Q`, and back.
* `PFunctor.Handler.equivFreeLens`: the equivalence between free handlers and lenses into the
  free polynomial.

## Main statements

* `PFunctor.Handler.toFreeLens_id` identifies the identity handler with `FreeP.generator`.
* `PFunctor.Handler.toFreeLens_comp` gives the lens of the first handler followed by the
  fold of the second handler into `FreeP.substMonoid`. It builds the fold with
  `FreeP.foldLens` and uses polynomials in one universe.

## Implementation notes

The displayed handlers `PFunctor.Display.Handler` of `PolyFun/PFunctor/Display/Handler.lean`
sit over ordinary handlers and keep their `Type`-valued, proof-relevant data. Their identity
and composition laws are stated by transport along the corresponding base-handler equalities,
not by collapsing displayed witnesses into ordinary hom equality.
-/

@[expose] public section

universe u u' uA uA' uA'' uA''' uC uD uC' uD' uC'' uD'' uC''' uD'''

namespace PFunctor
namespace Handler

/- Lean 4.33 compares assigned metavariable types at implicit transparency,
so rewriting through `Extension (FreeP.substMonoid R)` needs `substMonoid`
(and `PFunctor.Obj` beneath it) to unfold there. `implicit_reducible`
(not `reducible`) keeps the `substMonoid`-headed goals opaque to typeclass
resolution, which must recover `Monad (Extension ?M)` without unfolding
`?M`. -/
attribute [local implicit_reducible] FreeP.substMonoid

/-- Package a free handler as the corresponding lens into the free
polynomial.  The forward map is the erased program shape and the backward map
reads the label at the selected complete path. -/
def toFreeLens {P : PFunctor.{uA, u}} {Q : PFunctor.{uA', u'}}
    (f : Handler (FreeM Q) P) : Lens P (FreeP Q) where
  toFunA operation := (FreeP.encode (f operation)).fst
  toFunB operation := (FreeP.encode (f operation)).snd

/-- Decode a lens into a free polynomial as a free handler. -/
@[simps]
def ofFreeLens {P : PFunctor.{uA, u}} {Q : PFunctor.{uA', u'}}
    (lens : Lens P (FreeP Q)) : Handler (FreeM Q) P where
  toFun operation :=
    FreeP.decode (.mk (lens.toFunA operation) (lens.toFunB operation))

/-- Free handlers are structurally equivalent to lenses into the free
polynomial, with independent position and direction universes for the source
and target interfaces. -/
def equivFreeLens {P : PFunctor.{uA, u}} {Q : PFunctor.{uA', u'}} :
    Handler (FreeM Q) P ≃ Lens P (FreeP Q) where
  toFun := toFreeLens
  invFun := ofFreeLens
  left_inv f := by
    ext operation : 1
    exact FreeP.decode_encode (f operation)
  right_inv lens := by
    apply Lens.ext_mapObj
    intro operation
    exact FreeP.encode_decode
      (.mk (lens.toFunA operation) (lens.toFunB operation) :
        (FreeP Q).Obj (P.B operation))

@[simp]
theorem equivFreeLens_apply {P : PFunctor.{uA, u}} {Q : PFunctor.{uA', u'}}
    (f : Handler (FreeM Q) P) : equivFreeLens f = toFreeLens f :=
  rfl

@[simp]
theorem equivFreeLens_symm_apply {P : PFunctor.{uA, u}} {Q : PFunctor.{uA', u'}}
    (lens : Lens P (FreeP Q)) : equivFreeLens.symm lens = ofFreeLens lens :=
  rfl

/-- The identity free handler corresponds to the generator lens `P ⇆ FreeP P`. -/
@[simp]
theorem toFreeLens_id (P : PFunctor.{uA, u}) :
    toFreeLens (Handler.id P) = FreeP.generator P := rfl

private theorem decode_extension_bind {R : PFunctor.{u, u}} {E F : Type u}
    (x : SubstMonoid.Extension (FreeP.substMonoid R) E)
    (f : E → SubstMonoid.Extension (FreeP.substMonoid R) F) :
    FreeP.decode
        (SubstMonoid.Extension.bind (FreeP.substMonoid R) x f) =
      FreeM.bind (FreeP.decode x) (fun value => FreeP.decode (f value)) := by
  let source : (FreeP R ◃ FreeP R).Obj F :=
    .mk ⟨x.fst, fun path => (f (x.snd path)).fst⟩
      (fun direction => (f (x.snd direction.1)).snd direction.2)
  change FreeP.decode (Lens.mapObj (FreeP.mul (P := R)) source) = _
  rw [FreeP.decode_mul]
  have hnest : FreeP.nest source =
      FreeP.relabel (fun value => FreeP.decode (f value)) x := rfl
  rw [hnest, FreeP.decode_relabel]
  let g := fun value => FreeP.decode (f value)
  calc
    FreeM.bind (FreeM.map g (FreeP.decode x)) _root_.id =
        FreeM.bind
          (FreeM.bind (FreeP.decode x) (FreeM.pure ∘ g)) _root_.id :=
      congrArg (fun tree => FreeM.bind tree _root_.id)
        (FreeM.bind_pure_comp g (FreeP.decode x)).symm
    _ = FreeM.bind (FreeP.decode x)
          (fun value => FreeM.bind (FreeM.pure (g value)) _root_.id) :=
      FreeM.bind_assoc _ _ _
    _ = FreeM.bind (FreeP.decode x) g := rfl

private theorem liftM_encode {Q R : PFunctor.{u, u}} (second : Handler (FreeM R) Q) {E : Type u}
    (program : FreeM Q E) :
    FreeM.liftM
        (m := SubstMonoid.Extension (FreeP.substMonoid R))
        (fun query =>
          (FreeP.encode (second query) :
            SubstMonoid.Extension (FreeP.substMonoid R) (Q.B query)))
        program =
      FreeP.encode (program.liftM second) := by
  induction program with
  | pure value => rfl
  | lift_bind query next ih =>
      apply (FreeP.objEquiv (P := R) (α := E)).injective
      let extHandler : (q : Q.A) →
          SubstMonoid.Extension (FreeP.substMonoid R) (Q.B q) :=
        fun q => FreeP.encode (second q)
      have hleft : FreeM.liftM extHandler ((FreeM.lift query).bind next) =
          SubstMonoid.Extension.bind (FreeP.substMonoid R)
            (FreeP.encode (second query)) (fun direction =>
              FreeM.liftM extHandler (next direction)) := rfl
      have hright : FreeM.liftM second ((FreeM.lift query).bind next) =
          FreeM.bind (second query)
            (fun direction => FreeM.liftM second (next direction)) := rfl
      change FreeP.decode (FreeM.liftM
          (m := SubstMonoid.Extension (FreeP.substMonoid R)) extHandler
          ((FreeM.lift query).bind next)) =
        FreeP.decode (FreeP.encode
          (FreeM.liftM second ((FreeM.lift query).bind next)))
      rw [hleft, hright]
      rw [decode_extension_bind, FreeP.decode_encode]
      rw [FreeP.decode_encode]
      apply congrArg (FreeM.bind (second query))
      funext direction
      rw [ih direction, FreeP.decode_encode]

private theorem foldObjAt_encode {Q R : PFunctor.{u, u}} (second : Handler (FreeM R) Q) {E : Type u}
    (program : FreeM Q E) :
    FreeP.foldObjAt (FreeP.substMonoid R) (toFreeLens second)
        (FreeP.encode program).fst (FreeP.encode program).snd =
      FreeP.encode (program.liftM second) := by
  unfold FreeP.foldObjAt
  rw [show FreeP.decodeAt (FreeP.encode program).fst
      (FreeP.encode program).snd = program from FreeP.decode_encode _]
  exact liftM_encode second program

/-- The lens of a composite free handler first applies the lens of the first handler, then
the universal fold of the second handler. All three polynomials in this law have positions
and directions in the same universe. The equivalence `equivFreeLens` allows independent
position and direction universes for both polynomials. -/
theorem toFreeLens_comp {P Q R : PFunctor.{u, u}}
    (second : Handler (FreeM R) Q) (first : Handler (FreeM Q) P) :
    toFreeLens (second.comp first) =
      FreeP.foldLens (FreeP.substMonoid R) (toFreeLens second) ∘ₗ
        toFreeLens first := by
  apply Lens.ext_mapObj
  intro operation
  change FreeP.encode ((first operation).liftM second) =
    Lens.mapObj
      (FreeP.foldLens (FreeP.substMonoid R) (toFreeLens second))
      (FreeP.encode (first operation))
  calc
    _ = FreeP.foldObjAt (FreeP.substMonoid R) (toFreeLens second)
        (FreeP.encode (first operation)).fst
        (FreeP.encode (first operation)).snd :=
      (foldObjAt_encode second (first operation)).symm
    _ = _ := FreeP.foldObjAt_eq _ _ _ _

end Handler
end PFunctor
