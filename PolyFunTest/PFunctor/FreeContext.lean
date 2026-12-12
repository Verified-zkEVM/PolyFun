/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Free.Context

/-!
# One-hole contexts of free programs: regression tests

The fixture is a program over an interface whose answer type depends on the request, with a
different number at each leaf. A cursor of two steps selects one leaf. The examples read its
context, plug another program into it, and run the result with handlers that give each request
a fixed answer.

The theorems of the module determine the values these examples state. The examples check what
the theorems leave open. They fail if `PFunctor.FreeM.Context.plug` does not reduce on closed
terms, or takes no decidable equality of answers. They fail if the return type shares a universe
with the interface. They fail if one of `PFunctor.FreeM.Context.plug_append`,
`PFunctor.FreeM.Cursor.Spine.toContext_comp`, `PFunctor.FreeM.Cursor.Spine.plug_toContext` and
`PFunctor.FreeM.Context.toContext_toSpine` is not a `simp` lemma. They fail if
`PFunctor.FreeM.Context.sigmaCursorEquiv` has no equation for its two directions.
-/

@[expose] public section

namespace PFunctor.FreeM.ContextExamples

universe uA uB v w

/-- Three answers. -/
inductive Three
  | zero
  | one
  | two
  deriving DecidableEq

/-- The answers to the request `true` are `Three`, and those to `false` are `Bool`. -/
abbrev Answer : Bool → Type
  | true => Three
  | false => Bool

instance : ∀ a, DecidableEq (Answer a)
  | true => inferInstanceAs (DecidableEq Three)
  | false => inferInstanceAs (DecidableEq Bool)

/-- An interface whose answer type depends on the request. -/
abbrev I : PFunctor.{0, 0} := ⟨Bool, Answer⟩

/-- The continuation below answer `one` of the root: it returns `11` or `10`. -/
def innerNext : Bool → FreeM I ℕ
  | true => .pure 11
  | false => .pure 10

/-- The continuation of the root: it returns `0` and `200` at answers `zero` and `two`, and
asks `false` at answer `one`. -/
def rootNext : Three → FreeM I ℕ
  | .zero => .pure 0
  | .one => .liftBind false innerNext
  | .two => .pure 200

/-- The fixture: it asks `true` and continues with `rootNext`. -/
def program : FreeM I ℕ :=
  .liftBind true rootNext

/-- The cursor that takes answer `one` and then answer `true`, to the leaf `11`. -/
def spine : Cursor.Spine program (.pure 11) :=
  Cursor.Spine.down (P := I) (a := true) (next := rootNext) Three.one
    (Cursor.Spine.down (P := I) (a := false) (next := innerNext) true
      (Cursor.Spine.root (innerNext true)))

/-- Run a program with a handler that gives one fixed answer to each request. -/
def run (pick : (a : I.A) → I.B a) : FreeM I ℕ → ℕ
  | .pure x => x
  | .liftBind a next => run pick (next (pick a))

/-- The handler that answers `true` with `t` and `false` with `b`. -/
def pick (t : Three) (b : Bool) : (a : I.A) → I.B a
  | true => t
  | false => b

/-! ## The context of a cursor -/

/-! The context has one frame for each step, and its holes are the answers taken, root first. -/

example : spine.toContext.length = 2 := rfl

example : spine.toContext.map (fun fr => fr.fst) = [⟨true, Three.one⟩, ⟨false, true⟩] := rfl

/-! Reading a context takes no hypothesis on the interface, in any universes. -/

example {P : PFunctor.{uA, uB}} {α : Type v} {program residual : FreeM P α}
    (spine : Cursor.Spine program residual) : Context P α :=
  spine.toContext

/-! ## Plugging -/

/-! Plugging `pure 7` into the context changes the run through both holes, and no other run.
The second example takes the first hole and another answer at the second request, where the
program of the second frame stays. Each value is computed by `decide`. -/

example : run (pick .one true) (Context.plug spine.toContext (.pure 7)) = 7 := by decide

example : run (pick .one false) (Context.plug spine.toContext (.pure 7)) = 10 := by decide

example : run (pick .zero true) (Context.plug spine.toContext (.pure 7)) = 0 := by decide

example : run (pick .two true) (Context.plug spine.toContext (.pure 7)) = 200 := by decide

/-! Plugging the residual back gives the program, by `simp`. -/

example : Context.plug spine.toContext (.pure 11) = program := by simp

/-! Plugging takes decidable equality of answers: without it `Context.plug` does not
elaborate. -/

example {P : PFunctor.{uA, uB}} {α : Type v} (ctx : Context P α) (r : FreeM P α) :
    (ctx, r) = (ctx, r) := by
  fail_if_success exact (fun _ => rfl) (Context.plug ctx r)
  rfl

/-! ## Composition -/

/-! `simp` splits the context of a composite cursor, and plugs into an appended context one
part at a time. -/

example {P : PFunctor.{uA, uB}} {α : Type v} [∀ a, DecidableEq (P.B a)]
    {program middle residual : FreeM P α} (first : Cursor.Spine program middle)
    (second : Cursor.Spine middle residual) (r : FreeM P α) :
    Context.plug (first.comp second).toContext r =
      Context.plug first.toContext (Context.plug second.toContext r) := by
  simp

/-! ## `bind` -/

/-! `bind` acts on the program at the hole and on the programs of each frame. The continuation
adds one to each result: the run through the hole gives `8`, and a run through another answer
gives one more than its leaf. The return types lie in different universes in the statement. -/

example :
    run (pick .one true) ((Context.plug spine.toContext (.pure 7)).bind fun n => .pure (n + 1)) =
      8 := by
  decide

example :
    run (pick .two true)
      (Context.plug (spine.toContext.map ((derivative I).map (·.bind fun n => .pure (n + 1))))
        ((FreeM.pure 7).bind fun n => .pure (n + 1))) = 201 := by
  decide

example {P : PFunctor.{uA, uB}} {α : Type v} {β : Type w} [∀ a, DecidableEq (P.B a)]
    (f : α → FreeM P β) (ctx : Context P α) (x : α) :
    (Context.plug ctx (.pure x)).bind f =
      Context.plug (ctx.map ((derivative P).map (·.bind f))) (f x) :=
  Context.bind_plug f ctx (.pure x)

/-! ## The cursor of a context -/

/-! The cursor of a context has that context, by `simp`. The pair of a program with a cursor
goes to its context and its residual, by the equations of the equivalence. -/

example : (Context.toSpine spine.toContext (.pure 7)).toContext = spine.toContext := by simp

example :
    (Context.sigmaCursorEquiv ⟨program, ⟨_, spine⟩⟩).2 = FreeM.pure 11 := by
  rw [Context.sigmaCursorEquiv_apply]

example :
    (Context.sigmaCursorEquiv.symm (spine.toContext, .pure 7)).2.residual = FreeM.pure 7 := by
  rw [Context.sigmaCursorEquiv_symm_apply]

end PFunctor.FreeM.ContextExamples
