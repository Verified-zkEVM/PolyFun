/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Context
public import PolyFun.PFunctor.Free.WP

/-!
# The fold through a one-hole context

A one-hole context of a free program reads as a function on values: the value at the root as a
function of the value at the hole. `PFunctor.FreeM.Context.wpFold Φ ctx post` is that function
for the fold `PFunctor.FreeM.wpFold` of a specification `Φ`. The fold of a plugged program is
the reading of the context applied to the fold of the program at the hole
(`PFunctor.FreeM.wpFold_plug`). This holds for every specification, with no hypothesis on it.

A context is also a program with one more leaf. `PFunctor.FreeM.Context.withHole ctx` returns
`none` at the hole and `some y` at each other leaf that returns `y`. Plugging a program is
sequencing after it, and the reading of the context is its fold with a value at the hole.

## Main definitions

* `PFunctor.FreeM.Context.wpFold`: the reading of a context under the fold of a specification.
* `PFunctor.FreeM.Context.withHole`: a context as a program that returns `none` at the hole.

## Main statements

* `PFunctor.FreeM.wpFold_plug`: the fold of a plugged program is the reading of the context
  applied to the fold of the program at the hole.
* `PFunctor.FreeM.Cursor.Spine.wpFold_toContext`: the fold of a program is the reading of the
  context of a cursor applied to the fold of its residual.
* `PFunctor.FreeM.Context.wpFold_append`: the reading of an appended context is the composition
  of the two readings.
* `PFunctor.FreeM.Context.wpFold_mono`: under a monotone specification the reading is monotone
  in the value at the hole.
* `PFunctor.FreeM.Context.plug_eq_withHole_bind`: plugging `r` runs the context as a program
  and continues with `r` at the hole.
* `PFunctor.FreeM.Context.wpFold_eq_wpFold_withHole`: the reading of a context is the fold of
  its program, with the hole valued.

## Implementation notes

`PFunctor.FreeM.Context.wpFold` writes the comparison with the answer taken on the request
itself, as `PFunctor.FreeM.Context.plug` does. `PFunctor.FreeM.Context.wpFold_cons_eq_plug`
states one frame through `PFunctor.Obj.plug`: fold the programs of the frame, put the value from
below at the hole, and apply the specification to that layer.

The bodies of `Context.wpFold` and `Context.withHole` are public, so `rfl` and `decide` evaluate
them on closed contexts.
-/

public section

universe uA uB v w

namespace PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} {l : Type w} {α β : Type v}

namespace Context

variable [∀ a, DecidableEq (P.B a)]

/-! ## The reading of a context -/

/-- The reading of a context under the fold of `Φ`: the value at the root as a function of the
value at the hole. Each frame applies `Φ` at its request, to the value from below at the answer
taken and to the folds of the frame's programs at the other answers. -/
@[expose] def wpFold (Φ : OpSpec P l) : Context P α → (α → l) → l → l
  | [], _, x => x
  | fr :: ctx, post, x =>
    Φ fr.fst.1 fun b =>
      if h : b = fr.fst.2 then wpFold Φ ctx post x else FreeM.wpFold Φ (fr.snd ⟨b, h⟩) post

@[simp]
theorem wpFold_nil (Φ : OpSpec P l) (post : α → l) (x : l) :
    wpFold Φ ([] : Context P α) post x = x :=
  rfl

theorem wpFold_cons (Φ : OpSpec P l) (fr : Frame P α) (ctx : Context P α) (post : α → l)
    (x : l) :
    wpFold Φ (fr :: ctx) post x =
      Φ fr.fst.1 fun b =>
        if h : b = fr.fst.2 then wpFold Φ ctx post x else FreeM.wpFold Φ (fr.snd ⟨b, h⟩) post :=
  rfl

/-- One frame reads through `PFunctor.Obj.plug`: fold the programs of the frame, put the value
from below at the hole, and apply `Φ` to that layer. -/
theorem wpFold_cons_eq_plug (Φ : OpSpec P l) (fr : Frame P α) (ctx : Context P α)
    (post : α → l) (x : l) :
    wpFold Φ (fr :: ctx) post x =
      Φ (Obj.plug ((derivative P).map (FreeM.wpFold Φ · post) fr) (wpFold Φ ctx post x)).fst
        (Obj.plug ((derivative P).map (FreeM.wpFold Φ · post) fr) (wpFold Φ ctx post x)).snd :=
  rfl

/-- The reading of an appended context is the reading of the outer context after the reading of
the inner context. -/
@[simp]
theorem wpFold_append (Φ : OpSpec P l) (ctx₁ ctx₂ : Context P α) (post : α → l) (x : l) :
    wpFold Φ (ctx₁ ++ ctx₂) post x = wpFold Φ ctx₁ post (wpFold Φ ctx₂ post x) := by
  induction ctx₁ with
  | nil => rfl
  | cons fr ctx₁ ih => rw [List.cons_append, wpFold_cons, wpFold_cons, ih]

/-- Mapping a function over the outputs of the programs of a context composes it into the
postcondition. -/
theorem wpFold_map (Φ : OpSpec P l) (f : α → β) (ctx : Context P α) (post : β → l) (x : l) :
    wpFold Φ (ctx.map ((derivative P).map (FreeM.map f))) post x =
      wpFold Φ ctx (fun a => post (f a)) x := by
  induction ctx with
  | nil => rfl
  | cons fr ctx ih =>
    change Φ fr.fst.1 (fun b =>
        if h : b = fr.fst.2 then wpFold Φ (ctx.map ((derivative P).map (FreeM.map f))) post x
        else FreeM.wpFold Φ (FreeM.map f (fr.snd ⟨b, h⟩)) post) =
      Φ fr.fst.1 fun b =>
        if h : b = fr.fst.2 then wpFold Φ ctx (fun a => post (f a)) x
        else FreeM.wpFold Φ (fr.snd ⟨b, h⟩) fun a => post (f a)
    refine congrArg (Φ fr.fst.1) (funext fun b => ?_)
    split
    · exact ih
    · exact FreeM.wpFold_map Φ f _ post

/-- Under a monotone specification, the reading of a context is monotone in the value at the
hole. -/
theorem wpFold_mono [Preorder l] {Φ : OpSpec P l} (hΦ : Φ.Monotone) (ctx : Context P α)
    (post : α → l) : Monotone (wpFold Φ ctx post) := by
  induction ctx with
  | nil => exact fun _ _ h => h
  | cons fr ctx ih =>
    intro x y hxy
    rw [wpFold_cons, wpFold_cons]
    refine hΦ fr.fst.1 fun b => ?_
    split
    · exact ih hxy
    · exact le_rfl

end Context

/-! ## The fold of a plugged program -/

section Plug

variable [∀ a, DecidableEq (P.B a)]

/-- The fold of a plugged program is the reading of the context applied to the fold of the
program at the hole. -/
theorem wpFold_plug (Φ : OpSpec P l) (ctx : Context P α) (r : FreeM P α) (post : α → l) :
    wpFold Φ (Context.plug ctx r) post = Context.wpFold Φ ctx post (wpFold Φ r post) := by
  induction ctx with
  | nil => rfl
  | cons fr ctx ih =>
    rw [Context.plug_cons, wpFold_liftBind, Context.wpFold_cons, ← ih]
    exact congrArg (Φ fr.fst.1) (funext fun b =>
      apply_dite (wpFold Φ · post) (b = fr.fst.2) (fun _ => Context.plug ctx r)
        fun h => fr.snd ⟨b, h⟩)

/-- The fold of a program is the reading of the context of a cursor applied to the fold of its
residual. -/
theorem Cursor.Spine.wpFold_toContext {program residual : FreeM P α} (Φ : OpSpec P l)
    (spine : Cursor.Spine program residual) (post : α → l) :
    Context.wpFold Φ spine.toContext post (wpFold Φ residual post) = wpFold Φ program post := by
  rw [← wpFold_plug, Cursor.Spine.plug_toContext]

end Plug

/-! ## A context as a program -/

namespace Context

variable [∀ a, DecidableEq (P.B a)]

/-- A context as a program: it returns `none` at the hole and `some y` at each other leaf that
returns `y`. -/
@[expose] def withHole (ctx : Context P α) : FreeM P (Option α) :=
  plug (ctx.map ((derivative P).map (FreeM.map some))) (pure none)

@[simp]
theorem withHole_nil : withHole ([] : Context P α) = pure none :=
  rfl

theorem withHole_cons (fr : Frame P α) (ctx : Context P α) :
    withHole (fr :: ctx) =
      FreeM.liftBind fr.fst.1 fun b =>
        if h : b = fr.fst.2 then withHole ctx else (fr.snd ⟨b, h⟩).map some :=
  rfl

/-- Plugging is sequencing: plugging `r` into a context runs the context as a program and
continues with `r` at the hole. -/
theorem plug_eq_withHole_bind (ctx : Context P α) (r : FreeM P α) :
    plug ctx r = (withHole ctx).bind fun o => o.elim r pure := by
  induction ctx with
  | nil => rfl
  | cons fr ctx ih =>
    rw [plug_cons, withHole_cons]
    change _ = FreeM.liftBind fr.fst.1 fun b =>
      (if h : b = fr.fst.2 then withHole ctx else (fr.snd ⟨b, h⟩).map some).bind
        fun o => o.elim r pure
    refine congrArg (FreeM.liftBind fr.fst.1) (funext fun b => ?_)
    split
    · exact ih
    · rw [FreeM.bind_map]
      exact (FreeM.bind_pure _).symm

/-- The reading of a context is the fold of its program, with the value `x` at the hole. -/
theorem wpFold_eq_wpFold_withHole (Φ : OpSpec P l) (ctx : Context P α) (post : α → l) (x : l) :
    wpFold Φ ctx post x = FreeM.wpFold Φ (withHole ctx) fun o => o.elim x post := by
  rw [withHole, FreeM.wpFold_plug, wpFold_map]
  rfl

end Context

end PFunctor.FreeM
