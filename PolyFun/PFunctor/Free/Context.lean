/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import PolyFun.PFunctor.Derivative
public import PolyFun.PFunctor.Free.Cursor
import PolyFun.PFunctor.Obj

/-!
# One-hole contexts of free programs

A one-hole context of a free program is the program around one of its subprograms. It is a list
of frames, from the root to the hole. A frame is a one-hole context of one layer, an element of
`(PFunctor.derivative P).Obj (FreeM P α)`: a request, the answer taken, and the programs at the
other answers.

`PFunctor.FreeM.Context.plug ctx r` puts the program `r` at the hole of `ctx`. Contexts compose
by list append, and `FreeM.bind` and `FreeM.map` act on a context frame by frame.

A cursor into `program` with residual `r` is a context that plugs `r` back to `program`.
`PFunctor.FreeM.Cursor.Spine.toContext` reads the context of a cursor, and
`PFunctor.FreeM.Context.toSpine` is the cursor of a context, into the program that the context
plugs to.

## Main definitions

* `PFunctor.FreeM.Frame`, `PFunctor.FreeM.Context`: frames, and contexts as lists of frames.
* `PFunctor.FreeM.Context.plug`: put a program at the hole of a context.
* `PFunctor.FreeM.Cursor.Spine.toContext`: the context of a cursor.
* `PFunctor.FreeM.Context.toSpine`: the cursor of a context.
* `PFunctor.FreeM.Cursor.Spine.cast`: transport a cursor along an equality of its program.
* `PFunctor.FreeM.Cursor.Spine.equivContext`: the cursors into `program` with residual `r` are
  the contexts that plug `r` to `program`.
* `PFunctor.FreeM.Context.sigmaCursorEquiv`: a program with a cursor is a context together with
  a program.

## Main statements

* `PFunctor.FreeM.Context.plug_append`: plugging into `ctx₁ ++ ctx₂` plugs into `ctx₂` and
  then into `ctx₁`.
* `PFunctor.FreeM.Context.bind_plug`, `PFunctor.FreeM.Context.map_plug`: `bind` and `map`
  commute with plugging, and act on the programs of each frame.
* `PFunctor.FreeM.Cursor.Spine.toContext_comp`: composing cursors appends their contexts.
* `PFunctor.FreeM.Cursor.Spine.plug_toContext`: plugging the residual into the context of a
  cursor gives the program.
* `PFunctor.FreeM.Cursor.Spine.toContext_injective`: its context determines a cursor.
* `PFunctor.FreeM.Cursor.Spine.map_fst_toContext`: the holes of the context of a cursor are the
  events of its trace.

## Implementation notes

Reading the context of a cursor takes no hypothesis. Plugging compares each answer with the
answer taken, so `PFunctor.FreeM.Context.plug` and what depends on it take decidable equality of
answers.

`PFunctor.FreeM.Context.plug` writes the comparison with the answer taken on the request itself.
`PFunctor.FreeM.Context.plug_cons_eq_liftBind_plug` states one step through `PFunctor.Obj.plug`.

`PFunctor.FreeM.Context` is an abbreviation of `List`. Its append and map are those of lists,
and field notation on a context resolves to `List`, so plugging is written `Context.plug ctx r`.

The bodies of `PFunctor.FreeM.Context.plug` and `PFunctor.FreeM.Cursor.Spine.toContext` are
public, so `rfl` and `decide` evaluate them on closed programs. The bodies of
`PFunctor.FreeM.Cursor.Spine.cast`, `PFunctor.FreeM.Context.toSpine`,
`PFunctor.FreeM.Cursor.Spine.equivContext` and `PFunctor.FreeM.Context.sigmaCursorEquiv` are not
public. `PFunctor.FreeM.Cursor.Spine.cast_rfl` and the `apply` lemmas of the two equivalences
evaluate them. `PFunctor.FreeM.Context.toContext_toSpine` determines the cursor of a context,
because its context determines a cursor.

`PFunctor.FreeM.Cursor.plug` is another operation: it extends a path of the residual to a path
of the program.

## References

McBride [McB01]; see `REFERENCES.md`.
-/

public section

universe uA uB v w

namespace PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} {α : Type v} {β : Type w}

/-- One frame of a context: a request, the answer taken, and the programs at the other
answers. It is a one-hole context of one layer of `P` whose values are programs. -/
abbrev Frame (P : PFunctor.{uA, uB}) (α : Type v) : Type (max uA uB v) :=
  (derivative P).Obj (FreeM P α)

/-- A one-hole context of a free program: its frames, from the root to the hole. -/
abbrev Context (P : PFunctor.{uA, uB}) (α : Type v) : Type (max uA uB v) :=
  List (Frame P α)

/-! ## Plugging a program into a context -/

namespace Context

section Plug

variable [∀ a, DecidableEq (P.B a)]

/-- Put the program `r` at the hole of a context. Each frame becomes a request that continues
with the rest of the context at the answer taken, and with the frame's programs at the other
answers. -/
@[expose] def plug : Context P α → FreeM P α → FreeM P α
  | [], r => r
  | fr :: ctx, r =>
    FreeM.liftBind fr.fst.1 fun b => if h : b = fr.fst.2 then plug ctx r else fr.snd ⟨b, h⟩

@[simp]
theorem plug_nil (r : FreeM P α) : plug ([] : Context P α) r = r :=
  rfl

theorem plug_cons (fr : Frame P α) (ctx : Context P α) (r : FreeM P α) :
    plug (fr :: ctx) r =
      FreeM.liftBind fr.fst.1 fun b => if h : b = fr.fst.2 then plug ctx r else fr.snd ⟨b, h⟩ :=
  rfl

/-- One step of plugging puts the rest at the hole of one layer, with `PFunctor.Obj.plug`, and
makes the request of that layer. -/
theorem plug_cons_eq_liftBind_plug (fr : Frame P α) (ctx : Context P α) (r : FreeM P α) :
    plug (fr :: ctx) r =
      FreeM.liftBind (Obj.plug fr (plug ctx r)).fst (Obj.plug fr (plug ctx r)).snd :=
  rfl

/-- Plugging into an appended context plugs into the inner context and then into the outer
context. -/
@[simp]
theorem plug_append (ctx₁ ctx₂ : Context P α) (r : FreeM P α) :
    plug (ctx₁ ++ ctx₂) r = plug ctx₁ (plug ctx₂ r) := by
  induction ctx₁ with
  | nil => rfl
  | cons fr ctx₁ ih => rw [List.cons_append, plug_cons, plug_cons, ih]

/-- A map of programs that commutes with requests commutes with plugging. It acts on the
programs of each frame, through the map of `derivative P` on objects. -/
theorem apply_plug (g : FreeM P α → FreeM P β)
    (hg : ∀ a k, g (FreeM.liftBind a k) = FreeM.liftBind a fun b => g (k b))
    (ctx : Context P α) (r : FreeM P α) :
    g (plug ctx r) = plug (ctx.map ((derivative P).map g)) (g r) := by
  induction ctx with
  | nil => rfl
  | cons fr ctx ih =>
    change g (FreeM.liftBind fr.fst.1 fun b =>
        if h : b = fr.fst.2 then plug ctx r else fr.snd ⟨b, h⟩) =
      FreeM.liftBind fr.fst.1 fun b =>
        if h : b = fr.fst.2 then plug (ctx.map ((derivative P).map g)) (g r)
        else g (fr.snd ⟨b, h⟩)
    rw [hg, ← ih]
    exact congrArg (FreeM.liftBind fr.fst.1) (funext fun b =>
      apply_dite g (b = fr.fst.2) (fun _ => plug ctx r) fun h => fr.snd ⟨b, h⟩)

/-- `bind` commutes with plugging: a hole of `t` is a hole of `t.bind f`, with `f` bound into
the programs of each frame and into the program at the hole. -/
theorem bind_plug (f : α → FreeM P β) (ctx : Context P α) (r : FreeM P α) :
    (plug ctx r).bind f = plug (ctx.map ((derivative P).map (·.bind f))) (r.bind f) :=
  apply_plug (·.bind f) (fun _ _ => rfl) ctx r

/-- `map` commutes with plugging, and acts on the programs of each frame and on the program at
the hole. -/
theorem map_plug (f : α → β) (ctx : Context P α) (r : FreeM P α) :
    (plug ctx r).map f = plug (ctx.map ((derivative P).map (FreeM.map f))) (r.map f) :=
  apply_plug (FreeM.map f) (fun _ _ => rfl) ctx r

end Plug

end Context

/-! ## The context of a cursor -/

namespace Cursor.Spine

variable {program program' middle residual : FreeM P α}

/-- The context of a cursor: at each step, the request, the answer taken and the programs at
the other answers. It takes no hypothesis. -/
@[expose] def toContext : {program residual : FreeM P α} → Spine program residual → Context P α
  | _, _, .root _ => []
  | _, _, .down (a := a) (next := next) answer tail =>
    (Obj.mk (P := derivative P) ⟨a, answer⟩ fun b => next b.val) :: tail.toContext

@[simp]
theorem toContext_root (program : FreeM P α) : (root program).toContext = [] :=
  rfl

@[simp]
theorem toContext_down {a : P.A} {next : P.B a → FreeM P α} (answer : P.B a)
    (tail : Spine (next answer) residual) :
    (down answer tail).toContext =
      (Obj.mk (P := derivative P) ⟨a, answer⟩ fun b => next b.val) :: tail.toContext :=
  rfl

/-- Composing cursors appends their contexts. -/
@[simp]
theorem toContext_comp (first : Spine program middle) (second : Spine middle residual) :
    (first.comp second).toContext = first.toContext ++ second.toContext := by
  induction first with
  | root _ => rfl
  | down answer tail ih => exact congrArg (List.cons _) (ih second)

/-- A context has one frame for each step of its cursor. -/
@[simp]
theorem length_toContext (spine : Spine program residual) :
    spine.toContext.length = spine.length := by
  induction spine with
  | root _ => rfl
  | down answer tail ih => rw [toContext_down, List.length_cons, ih, length_down]

/-- The holes of the context of a cursor are the events of its trace. -/
theorem map_fst_toContext (spine : Spine program residual) :
    spine.toContext.map (fun fr => fr.fst) = FreeMonoid.toList spine.trace := by
  induction spine with
  | root _ => rfl
  | down answer tail ih =>
    exact (congrArg (List.cons _) ih).trans (FreeMonoid.toList_of_mul _ _).symm

/-- Its context determines a cursor. -/
theorem toContext_injective :
    Function.Injective (toContext : Spine program residual → Context P α) := by
  intro spine spine' h
  induction spine with
  | root _ =>
    cases spine' with
    | root => rfl
    | down answer tail => exact absurd h.symm (List.cons_ne_nil _ _)
  | down answer tail ih =>
    cases spine' with
    | root => exact absurd h (List.cons_ne_nil _ _)
    | down answer' tail' =>
      rw [toContext_down, toContext_down, List.cons.injEq] at h
      obtain ⟨h₁, h₂⟩ := h
      obtain rfl : answer = answer' := eq_of_heq (Sigma.mk.inj_iff.mp (Obj.mk.inj h₁).1).2
      rw [ih h₂]

/-- Transport a cursor along an equality of its program. -/
def cast (h : program = program') (spine : Spine program residual) : Spine program' residual :=
  h ▸ spine

@[simp]
theorem cast_rfl (spine : Spine program residual) : spine.cast rfl = spine := by
  rfl

@[simp]
theorem toContext_cast (h : program = program') (spine : Spine program residual) :
    (spine.cast h).toContext = spine.toContext := by
  subst h
  rfl

/-- A program with a cursor is unchanged, as a pair, when the cursor is transported along an
equality of programs. -/
theorem sigma_mk_cast (h : program = program') (spine : Spine program residual) :
    (⟨program', ⟨residual, spine.cast h⟩⟩ : Σ program : FreeM P α, Cursor program) =
      ⟨program, ⟨residual, spine⟩⟩ := by
  subst h
  rfl

/-- Plugging the residual into the context of a cursor gives the program back. -/
@[simp]
theorem plug_toContext [∀ a, DecidableEq (P.B a)] (spine : Spine program residual) :
    Context.plug spine.toContext residual = program := by
  induction spine with
  | root _ => rfl
  | down answer tail ih =>
    rename_i a next _
    rw [toContext_down, Context.plug_cons, ih]
    refine congrArg (FreeM.liftBind a) (funext fun b => ?_)
    change (if h : b = answer then next answer else next b) = next b
    split
    · next h => rw [h]
    · rfl

end Cursor.Spine

/-! ## The cursor of a context -/

namespace Context

variable [∀ a, DecidableEq (P.B a)]

/-- The cursor of a context: the cursor into the program that the context plugs `r` to, with
residual `r`, that takes the answer of each frame. -/
def toSpine : (ctx : Context P α) → (r : FreeM P α) → Cursor.Spine (plug ctx r) r
  | [], r => .root r
  | fr :: ctx, r =>
    .down (next := fun b => if h : b = fr.fst.2 then plug ctx r else fr.snd ⟨b, h⟩) fr.fst.2
      ((toSpine ctx r).cast (dite_eq_left rfl).symm)

/-- The context of the cursor of a context is that context. -/
@[simp]
theorem toContext_toSpine (ctx : Context P α) (r : FreeM P α) :
    (toSpine ctx r).toContext = ctx := by
  induction ctx with
  | nil => rfl
  | cons fr ctx ih =>
    change (Obj.mk (P := derivative P) ⟨fr.fst.1, fr.fst.2⟩ fun b =>
        if h : b.val = fr.fst.2 then plug ctx r else fr.snd ⟨b.val, h⟩) ::
      ((toSpine ctx r).cast _).toContext = fr :: ctx
    rw [Cursor.Spine.toContext_cast, ih]
    exact congrArg (· :: ctx) (Obj.ext rfl (heq_of_eq (funext fun b => dite_eq_right b.property)))

end Context

namespace Cursor.Spine

variable {program program' residual : FreeM P α} [∀ a, DecidableEq (P.B a)]

/-- **A cursor is a context that plugs back.** The cursors into `program` with residual
`residual` are the contexts that plug `residual` to `program`. The forward map is
`PFunctor.FreeM.Cursor.Spine.toContext`, and the inverse is `PFunctor.FreeM.Context.toSpine`. -/
def equivContext (program residual : FreeM P α) :
    Spine program residual ≃ {ctx : Context P α // Context.plug ctx residual = program} where
  toFun spine := ⟨spine.toContext, spine.plug_toContext⟩
  invFun ctx := (Context.toSpine ctx.val residual).cast ctx.property
  left_inv spine := toContext_injective <|
    (toContext_cast _ _).trans (Context.toContext_toSpine spine.toContext residual)
  right_inv ctx := Subtype.ext <|
    (toContext_cast ctx.property _).trans (Context.toContext_toSpine ctx.val residual)

@[simp]
theorem equivContext_apply (spine : Spine program residual) :
    (equivContext program residual spine : Context P α) = spine.toContext := by
  rfl

@[simp]
theorem equivContext_symm_apply
    (ctx : {ctx : Context P α // Context.plug ctx residual = program}) :
    (equivContext program residual).symm ctx =
      (Context.toSpine ctx.val residual).cast ctx.property := by
  rfl

end Cursor.Spine

namespace Context

variable [∀ a, DecidableEq (P.B a)]

/-- **A program with a cursor is a context together with a program.** The forward map reads
the context and the residual of the cursor. The inverse plugs the program into the context, and
points at it with the cursor of the context. -/
def sigmaCursorEquiv :
    (Σ program : FreeM P α, Cursor program) ≃ Context P α × FreeM P α where
  toFun x := (x.2.spine.toContext, x.2.residual)
  invFun y := ⟨plug y.1 y.2, ⟨y.2, toSpine y.1 y.2⟩⟩
  left_inv := fun ⟨program, ⟨residual, spine⟩⟩ =>
    (Cursor.Spine.sigma_mk_cast spine.plug_toContext (toSpine spine.toContext residual)).symm.trans
      (congrArg (fun s => (⟨program, ⟨residual, s⟩⟩ : Σ program : FreeM P α, Cursor program))
        ((Cursor.Spine.equivContext program residual).left_inv spine))
  right_inv y := Prod.ext (toContext_toSpine y.1 y.2) rfl

@[simp]
theorem sigmaCursorEquiv_apply (x : Σ program : FreeM P α, Cursor program) :
    sigmaCursorEquiv x = (x.2.spine.toContext, x.2.residual) := by
  rfl

@[simp]
theorem sigmaCursorEquiv_symm_apply (y : Context P α × FreeM P α) :
    sigmaCursorEquiv.symm y = ⟨plug y.1 y.2, ⟨y.2, toSpine y.1 y.2⟩⟩ := by
  rfl

end Context

end PFunctor.FreeM
