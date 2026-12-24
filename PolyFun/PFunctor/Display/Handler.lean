/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

public import PolyFun.PFunctor.Display.Free
public import PolyFun.PFunctor.Handler.Free

/-!
# Displayed handlers between polynomial interfaces

This file supplies the display-level counterpart of a free-monad handler. If

```text
f : PFunctor.Handler (FreeM Q) P
```

implements every operation of `P` as a `Q`-program, then
`Display.Handler S T f` implements every displayed position of `S` as
displayed data over that program, using the target display `T`.

`Display.Handler` is the PolyFun form of the morphisms of dependent polynomials in
Aberlé [Abe26]. Its name follows the `FreeM.liftM` handler API; the file defines no separate
arrow notation. `Display.liftM` is its free extension, and `Handler.comp` is displayed Kleisli
composition.

## Main definitions

* `PFunctor.Display.Handler`: a displayed handler over a free-monad handler `f`.
* `PFunctor.Display.liftM`: the extension of a displayed handler over displayed free programs.
* `PFunctor.Display.Handler.id`, `PFunctor.Display.Handler.comp`: the identity displayed
  handler and displayed Kleisli composition.
* `PFunctor.Display.Handler.transport`: transport of a displayed handler along an equality of
  base handlers.

## Main statements

* `PFunctor.Display.liftM_id`, `PFunctor.Display.liftM_bind`, `PFunctor.Display.liftM_comp`:
  `liftM` respects the identity, substitution and composition, after transport along the
  base-tree laws.
* `PFunctor.Display.Handler.id_comp`, `PFunctor.Display.Handler.comp_id`,
  `PFunctor.Display.Handler.comp_assoc`: the category laws of displayed handlers, over the
  category laws of base handlers.

## Implementation notes

The category laws are stated after transport along the base-handler laws
`PFunctor.Handler.id_comp`, `PFunctor.Handler.comp_id` and `PFunctor.Handler.comp_assoc`.
Transport keeps the `Type`-valued displayed data; it does not truncate them to propositions.

## References

Aberlé [Abe26]; see `REFERENCES.md`.
-/

@[expose] public section

universe uA uA' uA'' uA''' uB uB' uC uD uC' uD' uC'' uD'' uC''' uD''' uF uG

namespace PFunctor
namespace Display

variable {P : PFunctor.{uA, uB}}

/-- A displayed implementation of a free-monad handler `f`.

For each operation `a` of `P` and displayed position `c : S.position a`, it gives displayed
data over the program `f a`. Each node carries a position of `T` with displayed children, and
each leaf with answer `b` carries an element of `S.direction a c b`.

The source and target response universes are independent. In composition,
only the source and intermediate interfaces must share a response universe;
the final target remains independent. -/
abbrev Handler
    {Q : PFunctor.{uA', uB'}}
    (S : Display.{uA, uB, uC, uD} P)
    (T : Display.{uA', uB', uC', uD'} Q)
    (f : PFunctor.Handler (FreeM Q) P) :=
  (a : P.A) → (c : S.position a) →
    FreeM.Displayed (T.toDisplayedAlgebra (S.direction a c)) (f a)

/-- Extend a displayed handler recursively over a free source program. This
maps the base tree with `FreeM.liftM` and its displayed data in lockstep. -/
def liftM
    {Q : PFunctor.{uA', uB'}}
    (S : Display.{uA, uB, uC, uD} P)
    (T : Display.{uA', uB', uC', uD'} Q)
    {E : Type uB} {F : E → Type uF}
    (t : FreeM P E)
    (d : FreeM.Displayed (S.toDisplayedAlgebra F) t)
    (f : PFunctor.Handler (FreeM Q) P)
    (df : Handler S T f) :
    FreeM.Displayed (T.toDisplayedAlgebra F) (t.liftM f) :=
  match t, d with
  | .pure x, d => T.leaf F x d.down
  | .liftBind a rest, ⟨c, children⟩ =>
      T.bind (f a) (df a c) (fun b => (rest b).liftM f)
        (fun b e => S.liftM T (rest b) (children b e) f df)

@[simp]
theorem liftM_pure
    {Q : PFunctor.{uA', uB'}}
    (S : Display.{uA, uB, uC, uD} P)
    (T : Display.{uA', uB', uC', uD'} Q)
    {E : Type uB} {F : E → Type uF}
    (x : E) (d : ULift.{max uC uB uD} (F x))
    (f : PFunctor.Handler (FreeM Q) P) (df : Handler S T f) :
    S.liftM T (pure x) d f df = T.leaf F x d.down :=
  rfl

theorem liftM_liftBind
    {Q : PFunctor.{uA', uB'}}
    (S : Display.{uA, uB, uC, uD} P)
    (T : Display.{uA', uB', uC', uD'} Q)
    {E : Type uB} {F : E → Type uF}
    (a : P.A) (rest : P.B a → FreeM P E) (c : S.position a)
    (children : (b : P.B a) → S.direction a c b →
      FreeM.Displayed (S.toDisplayedAlgebra F) (rest b))
    (f : PFunctor.Handler (FreeM Q) P) (df : Handler S T f) :
    S.liftM T (FreeM.liftBind a rest) ⟨c, children⟩ f df =
      T.bind (f a) (df a c) (fun b => (rest b).liftM f)
        (fun b e => S.liftM T (rest b) (children b e) f df) :=
  rfl

/-- Extending displayed handlers respects pointwise-compatible replacement of
the underlying handler. The transport is forced by the equality of the base
handlers. -/
theorem liftM_congr
    {Q : PFunctor.{uA', uB'}}
    (S : Display.{uA, uB, uC, uD} P)
    (T : Display.{uA', uB', uC', uD'} Q)
    {E : Type uB} {F : E → Type uF}
    (t : FreeM P E)
    (d : FreeM.Displayed (S.toDisplayedAlgebra F) t)
    {f g : PFunctor.Handler (FreeM Q) P}
    (h : f = g)
    (df : Handler S T f) (dg : Handler S T g)
    (hd : (a : P.A) → (c : S.position a) →
      T.transport (S.direction a c) (PFunctor.Handler.congr_fun h a) (df a c) = dg a c) :
    T.transport F (congrArg (fun k : PFunctor.Handler (FreeM Q) P => t.liftM k) h)
        (S.liftM T t d f df) =
      S.liftM T t d g dg := by
  subst h
  obtain rfl : df = dg := funext₂ hd
  rfl

namespace Handler

/-- The identity displayed handler: retain every displayed position and pass
each displayed direction directly to the corresponding continuation. -/
@[implicit_reducible]
def id (S : Display.{uA, uB, uC, uD} P) :
    Handler S S (PFunctor.Handler.id P) :=
  fun a c =>
    ⟨c, fun b d => S.leaf (S.direction a c) b d⟩

/-- Displayed Kleisli composition of handlers, in categorical order:
`second.comp first` first interprets by `first`, then by `second`.

The source and intermediate interfaces share a response universe because the
first handler returns a tree whose leaves are source responses and whose nodes
are intermediate operations. The final target's response universe remains
independent. -/
@[implicit_reducible]
def comp
    {Q : PFunctor.{uA', uB}} {R : PFunctor.{uA'', uB'}}
    {S : Display.{uA, uB, uC, uD} P}
    {T : Display.{uA', uB, uC', uD'} Q}
    {U : Display.{uA'', uB', uC'', uD''} R}
    {f : PFunctor.Handler (FreeM Q) P} {g : PFunctor.Handler (FreeM R) Q}
    (second : Handler T U g) (first : Handler S T f) :
    Handler S U (PFunctor.Handler.comp g f) :=
  fun a c => T.liftM U (f a) (first a c) g second

@[simp]
theorem comp_apply
    {Q : PFunctor.{uA', uB}} {R : PFunctor.{uA'', uB'}}
    {S : Display.{uA, uB, uC, uD} P}
    {T : Display.{uA', uB, uC', uD'} Q}
    {U : Display.{uA'', uB', uC'', uD''} R}
    {f : PFunctor.Handler (FreeM Q) P} {g : PFunctor.Handler (FreeM R) Q}
    (second : Handler T U g) (first : Handler S T f)
    (a : P.A) (c : S.position a) :
    second.comp first a c = T.liftM U (f a) (first a c) g second :=
  rfl

end Handler

private theorem liftM_id_eq {E : Type uB} :
    (t : FreeM P E) → t.liftM (fun a => FreeM.lift a) = t
  | .pure _ => rfl
  | .liftBind a rest =>
      congrArg (FreeM.liftBind a) (funext fun b => liftM_id_eq (rest b))

/-- Extending the identity displayed handler is the identity on displayed
free trees, after transport along the corresponding base-tree identity law. -/
theorem liftM_id
    (S : Display.{uA, uB, uC, uD} P)
    {E : Type uB} {F : E → Type uF}
    (t : FreeM P E)
    (d : FreeM.Displayed (S.toDisplayedAlgebra F) t) :
    S.transport F (FreeM.liftM_lift_eq_self t)
        (S.liftM S t d (PFunctor.Handler.id P) (Handler.id S)) = d :=
  match t, d with
  | .pure _, _ => rfl
  | .liftBind a rest, ⟨c, children⟩ =>
      (S.transport_liftBind F a (funext fun b => FreeM.liftM_lift_eq_self (rest b)) c _).trans <|
        congrArg (Sigma.mk c) (funext₂ fun b e => S.liftM_id (rest b) (children b e))

private theorem liftM_bind_eq
    {Q : PFunctor.{uA', uB'}}
    {E E' : Type uB}
    (f : PFunctor.Handler (FreeM Q) P) (g : E → FreeM P E') :
    (t : FreeM P E) →
      (t.bind g).liftM f = (t.liftM f).bind fun x => (g x).liftM f
  | .pure _ => rfl
  | .liftBind a rest =>
      (congrArg (FreeM.bind (f a))
        (funext fun b => liftM_bind_eq f g (rest b))).trans
      (FreeM.bind_assoc (f a) (fun b => (rest b).liftM f)
        (fun x => (g x).liftM f)).symm

/-- Displayed handler extension preserves displayed substitution, after
transport along the corresponding base-tree `FreeM.liftM_bind` law. -/
theorem liftM_bind
    {Q : PFunctor.{uA', uB'}}
    (S : Display.{uA, uB, uC, uD} P)
    (T : Display.{uA', uB', uC', uD'} Q)
    {E E' : Type uB} {F : E → Type uF} {G : E' → Type uG}
    (t : FreeM P E)
    (d : FreeM.Displayed (S.toDisplayedAlgebra F) t)
    (g : E → FreeM P E')
    (dg : (x : E) → F x → FreeM.Displayed (S.toDisplayedAlgebra G) (g x))
    (f : PFunctor.Handler (FreeM Q) P)
    (df : Handler S T f) :
    T.transport G (FreeM.liftM_bind f t g)
        (S.liftM T (t.bind g) (S.bind t d g dg) f df) =
      T.bind (t.liftM f) (S.liftM T t d f df)
        (fun x => (g x).liftM f)
        (fun x dx => S.liftM T (g x) (dg x dx) f df) :=
  match t, d with
  | .pure _, _ => rfl
  | .liftBind a rest, ⟨c, children⟩ =>
      let k : P.B a → FreeM Q E := fun b => (rest b).liftM f
      let h : E → FreeM Q E' := fun x => (g x).liftM f
      have childEq : (fun b => ((rest b).bind g).liftM f) = fun b => (k b).bind h :=
        funext fun b => FreeM.liftM_bind f (rest b) g
      have assocEq := (FreeM.bind_assoc (f a) k h).symm
      calc
        _ = T.transport G assocEq (T.transport G (congrArg (FreeM.bind (f a)) childEq) _) :=
          (T.transport_trans G _ assocEq _).symm
        _ = T.transport G assocEq
              (T.bind (f a) (df a c) (fun b => (k b).bind h) fun b e =>
                T.bind (k b) (S.liftM T (rest b) (children b e) f df) h
                  fun x dx => S.liftM T (g x) (dg x dx) f df) :=
          congrArg _ <| (T.transport_bind _ _ childEq _).trans <| congrArg (T.bind _ _ _) <|
            funext₂ fun b e => S.liftM_bind T (rest b) (children b e) g dg f df
        _ = _ := T.bind_assoc_symm (f a) (df a c) k _ h _

private theorem liftM_comp_eq
    {Q : PFunctor.{uA', uB}} {R : PFunctor.{uA'', uB'}}
    {E : Type uB}
    (first : PFunctor.Handler (FreeM Q) P)
    (second : PFunctor.Handler (FreeM R) Q) :
    (t : FreeM P E) →
      (t.liftM first).liftM second =
        t.liftM (fun a => (first a).liftM second)
  | .pure _ => rfl
  | .liftBind a rest =>
      (FreeM.liftM_bind second (first a) (fun b => (rest b).liftM first)).trans
      (congrArg (FreeM.bind ((first a).liftM second))
        (funext fun b => liftM_comp_eq first second (rest b)))

/-- Extending two displayed handlers in sequence agrees with extending their
displayed Kleisli composite, after transport along `FreeM.liftM_comp`. -/
theorem liftM_comp
    {Q : PFunctor.{uA', uB}} {R : PFunctor.{uA'', uB'}}
    (S : Display.{uA, uB, uC, uD} P)
    (T : Display.{uA', uB, uC', uD'} Q)
    (U : Display.{uA'', uB', uC'', uD''} R)
    {E : Type uB} {F : E → Type uF}
    (t : FreeM P E)
    (d : FreeM.Displayed (S.toDisplayedAlgebra F) t)
    (first : PFunctor.Handler (FreeM Q) P)
    (dfirst : Handler S T first)
    (second : PFunctor.Handler (FreeM R) Q)
    (dsecond : Handler T U second) :
    U.transport F
        (FreeM.liftM_comp (P := P) (Q := Q) (m := FreeM R) t first second)
        (T.liftM U (t.liftM first) (S.liftM T t d first dfirst)
          second dsecond) =
      S.liftM U t d (PFunctor.Handler.comp second first)
        (dsecond.comp dfirst) :=
  match t, d with
  | .pure _, _ => rfl
  | .liftBind a rest, ⟨c, children⟩ =>
      let k : P.B a → FreeM Q E := fun b => (rest b).liftM first
      have childEq : (fun b => (k b).liftM second) =
          fun b => (rest b).liftM (PFunctor.Handler.comp second first) :=
        funext fun b => FreeM.liftM_comp (rest b) first second
      have nodeEq := congrArg (FreeM.bind ((first a).liftM second)) childEq
      have bindEq := FreeM.liftM_bind second (first a) k
      calc
        _ = U.transport F nodeEq (U.transport F bindEq _) := (U.transport_trans F bindEq _ _).symm
        _ = U.transport F nodeEq
              (U.bind ((first a).liftM second) (dsecond.comp dfirst a c)
                (fun b => (k b).liftM second) fun b e => T.liftM U (k b)
                  (S.liftM T (rest b) (children b e) first dfirst) second dsecond) :=
          congrArg _ (T.liftM_bind U (first a) (dfirst a c) k _ second dsecond)
        _ = _ := (U.transport_bind _ _ childEq _).trans <| congrArg (U.bind _ _ _) <|
          funext₂ fun b e => S.liftM_comp T U (rest b) (children b e) first dfirst second dsecond

namespace Handler

/-- Left identity for displayed handler composition, stated pointwise: composing with the
identity displayed handler returns `first a c`, after transport along the base equality that
the identity handler leaves the program `f a` unchanged. -/
theorem id_comp_apply
    {Q : PFunctor.{uA', uB}}
    {S : Display.{uA, uB, uC, uD} P}
    {T : Display.{uA', uB, uC', uD'} Q}
    {f : PFunctor.Handler (FreeM Q) P}
    (first : Handler S T f) (a : P.A) (c : S.position a) :
    T.transport (S.direction a c) (FreeM.liftM_lift_eq_self (f a))
        ((Handler.id T).comp first a c) = first a c :=
  T.liftM_id (f a) (first a c)

/-- Right identity for displayed handler composition, stated pointwise with
the generator interpretation equality made explicit. -/
theorem comp_id_apply
    {Q : PFunctor.{uA', uB'}}
    {S : Display.{uA, uB, uC, uD} P}
    {T : Display.{uA', uB', uC', uD'} Q}
    {f : PFunctor.Handler (FreeM Q) P}
    (first : Handler S T f) (a : P.A) (c : S.position a) :
    T.transport (S.direction a c) (FreeM.liftM_lift f a)
        (first.comp (Handler.id S) a c) = first a c :=
  T.bind_leaf (f a) (first a c)

/-- Associativity for displayed handler composition, stated pointwise with
the base free-monad composition equality made explicit. -/
theorem comp_assoc_apply
    {Q : PFunctor.{uA', uB}} {R : PFunctor.{uA'', uB}} {V : PFunctor.{uA''', uB'}}
    {S : Display.{uA, uB, uC, uD} P}
    {T : Display.{uA', uB, uC', uD'} Q}
    {U : Display.{uA'', uB, uC'', uD''} R}
    {W : Display.{uA''', uB', uC''', uD'''} V}
    {f : PFunctor.Handler (FreeM Q) P}
    {g : PFunctor.Handler (FreeM R) Q}
    {h : PFunctor.Handler (FreeM V) R}
    (first : Handler S T f) (second : Handler T U g)
    (third : Handler U W h) (a : P.A) (c : S.position a) :
    W.transport (S.direction a c)
        (FreeM.liftM_comp (P := Q) (Q := R) (m := FreeM V) (f a) g h)
        (third.comp (second.comp first) a c) =
      (third.comp second).comp first a c :=
  T.liftM_comp U W (f a) (first a c) g second h third

/-! ## Transported categorical laws -/

/-- Transport a displayed handler along equality of its ordinary free
handler index.  This is hom-fiber transport and does not truncate the
`Type`-valued displayed witness. -/
def transport
    {Q : PFunctor.{uA', uB'}}
    {S : Display.{uA, uB, uC, uD} P}
    {T : Display.{uA', uB', uC', uD'} Q}
    {f g : PFunctor.Handler (FreeM Q) P} (h : f = g) :
    Display.Handler S T f → Display.Handler S T g :=
  h ▸ _root_.id

@[simp] theorem transport_rfl
    {Q : PFunctor.{uA', uB'}}
    {S : Display.{uA, uB, uC, uD} P}
    {T : Display.{uA', uB', uC', uD'} Q}
    {f : PFunctor.Handler (FreeM Q) P} (df : Display.Handler S T f) :
    transport rfl df = df :=
  rfl

theorem transport_proof_irrel
    {Q : PFunctor.{uA', uB'}}
    {S : Display.{uA, uB, uC, uD} P}
    {T : Display.{uA', uB', uC', uD'} Q}
    {f g : PFunctor.Handler (FreeM Q) P} (h h' : f = g)
    (df : Display.Handler S T f) :
    transport h df = transport h' df := rfl

theorem transport_trans
    {Q : PFunctor.{uA', uB'}}
    {S : Display.{uA, uB, uC, uD} P}
    {T : Display.{uA', uB', uC', uD'} Q}
    {f g h : PFunctor.Handler (FreeM Q) P} (hfg : f = g) (hgh : g = h)
    (df : Display.Handler S T f) :
    transport hgh (transport hfg df) = transport (hfg.trans hgh) df := by
  cases hfg
  cases hgh
  rfl

/-- Whole-handler transport acts pointwise by displayed-free transport. -/
theorem transport_apply
    {Q : PFunctor.{uA', uB'}}
    {S : Display.{uA, uB, uC, uD} P}
    {T : Display.{uA', uB', uC', uD'} Q}
    {f g : PFunctor.Handler (FreeM Q) P} (h : f = g)
    (df : Display.Handler S T f) (operation : P.A)
    (displayedPosition : S.position operation) :
    (transport h df) operation displayedPosition =
      T.transport (S.direction operation displayedPosition)
        (PFunctor.Handler.congr_fun h operation) (df operation displayedPosition) := by
  cases h
  rfl

/-- Displayed left identity: `(Handler.id T).comp first` is `first`, after transport along
the base law `PFunctor.Handler.id_comp`. -/
theorem id_comp
    {Q : PFunctor.{uA', uB}}
    {S : Display.{uA, uB, uC, uD} P}
    {T : Display.{uA', uB, uC', uD'} Q}
    {f : PFunctor.Handler (FreeM Q) P}
    (first : Display.Handler S T f) :
    transport (PFunctor.Handler.id_comp f)
        ((Display.Handler.id T).comp first) = first :=
  funext₂ fun a c => (transport_apply _ _ a c).trans (id_comp_apply first a c)

/-- Displayed right identity: `first.comp (Handler.id S)` is `first`, after transport along
the base law `PFunctor.Handler.comp_id`. -/
theorem comp_id
    {Q : PFunctor.{uA', uB'}}
    {S : Display.{uA, uB, uC, uD} P}
    {T : Display.{uA', uB', uC', uD'} Q}
    {f : PFunctor.Handler (FreeM Q) P}
    (first : Display.Handler S T f) :
    transport (PFunctor.Handler.comp_id f)
        (first.comp (Display.Handler.id S)) = first :=
  funext₂ fun a c => (transport_apply _ _ a c).trans (comp_id_apply first a c)

/-- Displayed associativity: the two bracketings of a triple composite agree, after
transport along the base law `PFunctor.Handler.comp_assoc`. -/
theorem comp_assoc
    {Q : PFunctor.{uA', uB}} {R : PFunctor.{uA'', uB}} {V : PFunctor.{uA''', uB'}}
    {S : Display.{uA, uB, uC, uD} P}
    {T : Display.{uA', uB, uC', uD'} Q}
    {U : Display.{uA'', uB, uC'', uD''} R}
    {W : Display.{uA''', uB', uC''', uD'''} V}
    {f : PFunctor.Handler (FreeM Q) P} {g : PFunctor.Handler (FreeM R) Q}
    {h : PFunctor.Handler (FreeM V) R}
    (first : Display.Handler S T f)
    (second : Display.Handler T U g)
    (third : Display.Handler U W h) :
    transport (PFunctor.Handler.comp_assoc h g f)
        ((third.comp second).comp first) =
      third.comp (second.comp first) := by
  funext a c
  rw [transport_apply, ← comp_assoc_apply first second third]
  exact W.transport_symm_transport _ _ _

end Handler

end Display
end PFunctor
