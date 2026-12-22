/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.PFunctor.Free.Path.Execution

/-!
# Cursors into free polynomial programs

A cursor into a free program `program : FreeM P α` is a finite path prefix: a sequence of
answers that descends from the root of `program` to some subtree, its `residual`. Unlike a
complete path (`PFunctor.FreeM.Path`, defined in `PolyFun/PFunctor/Free/Path.lean`), a cursor may
stop at the root or at any internal subtree. Cursors let a proof name a point inside a program,
continue from it, and plug a complete path of the residual back into a path of the whole
program.

Cursors compose by continuing from the selected residual. Terminal cursors, which stop at a
leaf, correspond exactly to complete root-to-leaf paths. Cursors are structural: they do not run
the program and give the visited prefix no further meaning.

## Main definitions

* `PFunctor.FreeM.Cursor.Spine`: the answers of a cursor, indexed by the program and the
  residual.
* `PFunctor.FreeM.Cursor`: a cursor, a residual together with its spine.
* `PFunctor.FreeM.Cursor.pureEquiv`, `PFunctor.FreeM.Cursor.liftBindEquiv`: the cursors into a
  leaf and into a node, as types.
* `PFunctor.FreeM.Cursor.comp`: continue a cursor with a cursor into its residual.
* `PFunctor.FreeM.Cursor.trace`, `PFunctor.FreeM.Cursor.length`: the events visited before the
  residual, and their number.
* `PFunctor.FreeM.Cursor.plug`: extend a complete path of the residual to a complete path of the
  program.
* `PFunctor.FreeM.Cursor.Edge`: a cursor of one step into an immediate child.
* `PFunctor.FreeM.Cursor.Extends`, `PFunctor.FreeM.Cursor.ExtendsByOne`: evidence that one cursor
  continues another, by any number of steps or by one step.
* `PFunctor.FreeM.Cursor.Terminal`: a cursor that ends at a leaf, with the value at that leaf.
* `PFunctor.FreeM.Cursor.terminalEquivPath`: terminal cursors are equivalent to complete paths.

## Main statements

* `PFunctor.FreeM.Cursor.forall_pure_iff`, `PFunctor.FreeM.Cursor.forall_liftBind_iff`: case
  analysis of cursors into a leaf and into a node.
* `PFunctor.FreeM.Cursor.output_plug`, `PFunctor.FreeM.Cursor.trace_plug`: a plugged path has the
  output of the residual path, and its trace is the cursor's trace followed by the residual
  path's trace.
* `PFunctor.FreeM.Cursor.isTerminal_iff_exists_terminal`: a cursor is terminal exactly when it is
  the cursor of a `PFunctor.FreeM.Cursor.Terminal`.
-/

@[expose] public section

universe uA uB v

namespace PFunctor.FreeM

variable {P : PFunctor.{uA, uB}} {α : Type v}

namespace Cursor

/-- The typed spine of a cursor, indexed by its source program and selected
residual. Keeping the residual as an index makes composition preserve it
definitionally. -/
inductive Spine : (program residual : FreeM P α) → Type (max uA uB v)
  | root (program : FreeM P α) : Spine program program
  | down {a : P.A} {next : P.B a → FreeM P α} {residual : FreeM P α}
      (answer : P.B a) (tail : Spine (next answer) residual) :
      Spine (FreeM.liftBind a next) residual

namespace Spine

variable {program middle residual suffix : FreeM P α}

/-- Compose typed cursor spines. -/
def comp : {program middle residual : FreeM P α} →
    Spine program middle → Spine middle residual → Spine program residual
  | _, _, _, .root _, suffix => suffix
  | _, _, _, .down answer tail, suffix => .down answer (tail.comp suffix)

@[simp]
theorem root_comp (suffix : Spine program residual) :
    (Spine.root program).comp suffix = suffix :=
  rfl

@[simp]
theorem comp_root (spine : Spine program residual) :
    spine.comp (Spine.root residual) = spine := by
  induction spine with
  | root => rfl
  | down answer tail ih => rw [comp, ih]

@[simp]
theorem comp_assoc (first : Spine program middle)
    (second : Spine middle residual) (third : Spine residual suffix) :
    (first.comp second).comp third = first.comp (second.comp third) := by
  induction first with
  | root => rfl
  | down answer tail ih => simp only [comp, ih]

/-- Number of edges in a cursor spine. -/
def length : {program residual : FreeM P α} → Spine program residual → Nat
  | _, _, .root _ => 0
  | _, _, .down _ tail => tail.length + 1

@[simp]
theorem length_root (program : FreeM P α) :
    (Spine.root program).length = 0 :=
  rfl

@[simp]
theorem length_down {a : P.A} {next : P.B a → FreeM P α}
    {residual : FreeM P α} (answer : P.B a)
    (tail : Spine (next answer) residual) :
    (Spine.down answer tail).length = tail.length + 1 :=
  rfl

@[simp]
theorem length_comp (first : Spine program middle)
    (second : Spine middle residual) :
    (first.comp second).length = first.length + second.length := by
  induction first with
  | root => simp only [comp, length, Nat.zero_add]
  | down answer tail ih =>
      simp only [comp, length, ih]
      omega

/-- Erased events visited by a cursor spine. -/
def trace : {program residual : FreeM P α} →
    Spine program residual → PFunctor.TraceList P
  | _, _, .root _ => 1
  | _, _, .down (a := a) answer tail => FreeMonoid.of (α := P.Idx) ⟨a, answer⟩ * tail.trace

@[simp]
theorem trace_root (program : FreeM P α) :
    (Spine.root program).trace = 1 :=
  rfl

@[simp]
theorem trace_down {a : P.A} {next : P.B a → FreeM P α}
    {residual : FreeM P α} (answer : P.B a)
    (tail : Spine (next answer) residual) :
    (Spine.down answer tail).trace = FreeMonoid.of (α := P.Idx) ⟨a, answer⟩ * tail.trace :=
  rfl

@[simp]
theorem trace_comp (first : Spine program middle)
    (second : Spine middle residual) :
    (first.comp second).trace = first.trace * second.trace := by
  induction first with
  | root => rfl
  | down answer tail ih =>
      simp only [comp, trace, ih]
      rfl

theorem length_eq_length_trace (spine : Spine program residual) :
    spine.length = spine.trace.toList.length := by
  induction spine with
  | root => rfl
  | down answer tail ih =>
      simp only [length, trace, ih]
      rfl

/-- Plug a complete path through the residual back through a cursor spine. -/
def plug : {program residual : FreeM P α} →
    Spine program residual → Path residual → Path program
  | _, _, .root _, path => path
  | _, _, .down answer tail, path => ⟨answer, tail.plug path⟩

@[simp]
theorem plug_root (program : FreeM P α) (path : Path program) :
    (Spine.root program).plug path = path :=
  rfl

@[simp]
theorem plug_down {a : P.A} {next : P.B a → FreeM P α}
    {residual : FreeM P α} (answer : P.B a)
    (tail : Spine (next answer) residual) (path : Path residual) :
    (Spine.down answer tail).plug path = ⟨answer, tail.plug path⟩ :=
  rfl

@[simp]
theorem plug_comp (first : Spine program middle)
    (second : Spine middle residual) (path : Path residual) :
    (first.comp second).plug path = first.plug (second.plug path) := by
  induction first with
  | root => rfl
  | down answer tail ih =>
      rw [comp, plug_down, plug_down, ih]

@[simp]
theorem output_plug (spine : Spine program residual) (path : Path residual) :
    output program (spine.plug path) = output residual path := by
  induction spine with
  | root => rfl
  | down answer tail ih =>
      exact ih path

@[simp]
theorem trace_plug (spine : Spine program residual) (path : Path residual) :
    Path.trace program (spine.plug path) =
      spine.trace * Path.trace residual path := by
  induction spine with
  | root => rfl
  | down answer tail ih =>
      rw [plug_down, Path.trace_liftBind, trace_down, ih, mul_assoc]

end Spine

end Cursor

/-- A finite typed path prefix selecting a residual subtree of a free
polynomial program. -/
structure Cursor (program : FreeM P α) where
  /-- The subtree selected by the cursor. -/
  residual : FreeM P α
  /-- Typed evidence that the residual occurs below `program`. -/
  spine : Cursor.Spine program residual

namespace Cursor

variable {program middle residual suffix : FreeM P α}

/-- The cursor that stops at the root. -/
def root (program : FreeM P α) : Cursor program :=
  ⟨program, Spine.root program⟩

/-- Prepend one typed descent to a cursor. -/
def down {a : P.A} {next : P.B a → FreeM P α}
    (answer : P.B a) (tail : Cursor (next answer)) :
    Cursor (FreeM.liftBind a next) :=
  ⟨tail.residual, Spine.down answer tail.spine⟩

@[simp]
theorem residual_root (program : FreeM P α) :
    (root program).residual = program :=
  rfl

@[simp]
theorem residual_down {a : P.A} {next : P.B a → FreeM P α}
    (answer : P.B a) (tail : Cursor (next answer)) :
    (down answer tail).residual = tail.residual :=
  rfl

/-- The only cursor into a leaf is the root. -/
theorem forall_pure_iff {x : α} {p : Cursor (FreeM.pure (P := P) x) → Prop} :
    (∀ cursor, p cursor) ↔ p (root _) := by
  refine ⟨fun h => h _, fun hroot => ?_⟩
  rintro ⟨residual, spine⟩
  cases spine with
  | root => exact hroot

/-- Every cursor into a node is the root or descends through one answer. -/
theorem forall_liftBind_iff {a : P.A} {next : P.B a → FreeM P α}
    {p : Cursor (FreeM.liftBind a next) → Prop} :
    (∀ cursor, p cursor) ↔ p (root _) ∧ ∀ answer (tail : Cursor (next answer)),
      p (down answer tail) := by
  refine ⟨fun h => ⟨h _, fun _ _ => h _⟩, ?_⟩
  rintro ⟨hroot, hdown⟩ ⟨residual, spine⟩
  cases spine with
  | root => exact hroot
  | down answer tail => exact hdown answer ⟨residual, tail⟩

/-- The cursors into a leaf: only the root. -/
def pureEquiv (x : α) : Cursor (FreeM.pure (P := P) x) ≃ PUnit.{1} where
  toFun _ := ⟨⟩
  invFun _ := root _
  left_inv := forall_pure_iff.2 rfl
  right_inv _ := rfl

/-- The cursors into a node: the root, or one answer and a cursor below it. -/
def liftBindEquiv (a : P.A) (next : P.B a → FreeM P α) :
    Cursor (FreeM.liftBind a next) ≃ Option (Σ answer, Cursor (next answer)) where
  toFun
    | ⟨_, .root _⟩ => none
    | ⟨residual, .down answer tail⟩ => some ⟨answer, ⟨residual, tail⟩⟩
  invFun
    | none => root _
    | some ⟨answer, tail⟩ => down answer tail
  left_inv := forall_liftBind_iff.2 ⟨rfl, fun _ _ => rfl⟩
  right_inv := by rintro (_ | ⟨answer, tail⟩) <;> rfl

theorem liftBindEquiv_root (a : P.A) (next : P.B a → FreeM P α) :
    liftBindEquiv a next (root _) = none :=
  rfl

theorem liftBindEquiv_down (a : P.A) (next : P.B a → FreeM P α) (answer : P.B a)
    (tail : Cursor (next answer)) :
    liftBindEquiv a next (down answer tail) = some ⟨answer, tail⟩ :=
  rfl

/-- Descending through a fixed answer is injective. -/
theorem down_injective {a : P.A} {next : P.B a → FreeM P α} (answer : P.B a) :
    Function.Injective (down (next := next) answer) := fun c d h => by
  simpa using (liftBindEquiv a next).symm.injective (a₁ := some ⟨answer, c⟩)
    (a₂ := some ⟨answer, d⟩) h

/-- Cursors that descend through different answers are different. -/
theorem down_ne_down {a : P.A} {next : P.B a → FreeM P α} {answer answer' : P.B a}
    (h : answer ≠ answer') (c : Cursor (next answer)) (d : Cursor (next answer')) :
    down (next := next) answer c ≠ down answer' d := fun heq =>
  h (congrArg Sigma.fst (Option.some.inj ((liftBindEquiv a next).symm.injective
    (a₁ := some ⟨answer, c⟩) (a₂ := some ⟨answer', d⟩) heq)))

/-- Continue a cursor with another cursor rooted at its selected residual. -/
def comp (cursor : Cursor program) (continuation : Cursor cursor.residual) :
    Cursor program :=
  ⟨continuation.residual, cursor.spine.comp continuation.spine⟩

@[simp]
theorem residual_comp (cursor : Cursor program)
    (continuation : Cursor cursor.residual) :
    (cursor.comp continuation).residual = continuation.residual :=
  rfl

@[simp]
theorem root_comp (continuation : Cursor program) :
    (root program).comp continuation = continuation :=
  rfl

@[simp]
theorem down_comp {a : P.A} {next : P.B a → FreeM P α}
    (answer : P.B a) (tail : Cursor (next answer))
    (continuation : Cursor tail.residual) :
    (down answer tail).comp continuation = down answer (tail.comp continuation) :=
  rfl

@[simp]
theorem comp_root (cursor : Cursor program) :
    cursor.comp (root cursor.residual) = cursor := by
  cases cursor with
  | mk residual spine =>
      simp only [comp, root, Spine.comp_root]

@[simp]
theorem comp_assoc (first : Cursor program) (second : Cursor first.residual)
    (third : Cursor second.residual) :
    (first.comp second).comp third = first.comp (second.comp third) := by
  cases first with
  | mk firstResidual firstSpine =>
      cases second with
      | mk secondResidual secondSpine =>
          cases third with
          | mk thirdResidual thirdSpine =>
              simp only [comp, Spine.comp_assoc]

/-- Number of edges in a cursor. -/
def length (cursor : Cursor program) : Nat :=
  cursor.spine.length

@[simp]
theorem length_root (program : FreeM P α) : (root program).length = 0 :=
  rfl

@[simp]
theorem length_down {a : P.A} {next : P.B a → FreeM P α}
    (answer : P.B a) (tail : Cursor (next answer)) :
    (down answer tail).length = tail.length + 1 :=
  rfl

@[simp]
theorem length_comp (first : Cursor program) (second : Cursor first.residual) :
    (first.comp second).length = first.length + second.length :=
  Spine.length_comp first.spine second.spine

/-- Only the root can be continued to the root. -/
theorem eq_root_of_comp_eq_root {first : Cursor program}
    {second : Cursor first.residual} (h : first.comp second = root program) :
    first = root program := by
  have hlen := congrArg length h
  rw [length_comp, length_root] at hlen
  obtain ⟨_, spine⟩ := first
  cases spine with
  | root => rfl
  | down _ _ => exact absurd (Nat.eq_zero_of_add_eq_zero_right hlen) (Nat.succ_ne_zero _)

/-- Erased events visited before the selected residual. -/
def trace (cursor : Cursor program) : PFunctor.TraceList P :=
  cursor.spine.trace

@[simp]
theorem trace_root (program : FreeM P α) : (root program).trace = 1 :=
  rfl

@[simp]
theorem trace_down {a : P.A} {next : P.B a → FreeM P α}
    (answer : P.B a) (tail : Cursor (next answer)) :
    (down answer tail).trace = FreeMonoid.of (α := P.Idx) ⟨a, answer⟩ * tail.trace :=
  rfl

@[simp]
theorem trace_comp (first : Cursor program) (second : Cursor first.residual) :
    (first.comp second).trace = first.trace * second.trace :=
  Spine.trace_comp first.spine second.spine

theorem length_eq_length_trace (cursor : Cursor program) :
    cursor.length = cursor.trace.toList.length :=
  Spine.length_eq_length_trace cursor.spine

/-- Plug a complete residual path back into the source program. -/
def plug (cursor : Cursor program) : Path cursor.residual → Path program :=
  cursor.spine.plug

@[simp]
theorem plug_root (program : FreeM P α) (path : Path program) :
    (root program).plug path = path :=
  rfl

@[simp]
theorem plug_down {a : P.A} {next : P.B a → FreeM P α}
    (answer : P.B a) (tail : Cursor (next answer))
    (path : Path tail.residual) :
    (down answer tail).plug path = ⟨answer, tail.plug path⟩ :=
  rfl

@[simp]
theorem plug_comp (first : Cursor program) (second : Cursor first.residual)
    (path : Path second.residual) :
    (first.comp second).plug path = first.plug (second.plug path) :=
  Spine.plug_comp first.spine second.spine path

@[simp]
theorem output_plug (cursor : Cursor program) (path : Path cursor.residual) :
    output program (cursor.plug path) = output cursor.residual path :=
  Spine.output_plug cursor.spine path

@[simp]
theorem trace_plug (cursor : Cursor program) (path : Path cursor.residual) :
    Path.trace program (cursor.plug path) =
      cursor.trace * Path.trace cursor.residual path :=
  Spine.trace_plug cursor.spine path

/-- In a fixed program the list of requests and answers determines the cursor, even when
several branches have the same residual. -/
theorem trace_injective : Function.Injective (trace (program := program)) := by
  suffices ∀ c d : Cursor program, c.trace = d.trace → c = d from fun {c d} => this c d
  induction program using FreeM.rec with
  | pure => rw [forall_pure_iff, forall_pure_iff]; exact fun _ => rfl
  | liftBind a next ih =>
    rw [forall_liftBind_iff]
    constructor
    · rw [forall_liftBind_iff]
      refine ⟨fun _ => rfl, fun b c h => ?_⟩
      cases congrArg FreeMonoid.toList h
    · intro b c
      rw [forall_liftBind_iff]
      constructor
      · intro h
        cases congrArg FreeMonoid.toList h
      · intro b' d h
        have head : (⟨a, b⟩ : P.Idx) = ⟨a, b'⟩ :=
          (List.cons.inj (congrArg FreeMonoid.toList h)).1
        have hb : b = b' := eq_of_heq (Sigma.mk.inj head).2
        subst b'
        rw [trace_down, trace_down] at h
        exact congrArg (down b) (ih b c d (mul_left_cancel h))

/-- A prefix of the event log picks out a cursor and the remaining path. -/
theorem exists_of_trace_prefix (path : Path program) {log : List P.Idx}
    (h : log <+: (Path.trace program path).toList) :
    ∃ c : Cursor program, c.trace.toList = log ∧ ∃ tail, c.plug tail = path := by
  induction program using FreeM.rec generalizing log with
  | pure =>
      have he : log = [] := List.prefix_nil.mp h
      exact ⟨root _, he.symm, path, rfl⟩
  | liftBind a next ih =>
      obtain ⟨b, path⟩ := path
      cases log with
      | nil => exact ⟨root _, rfl, _, rfl⟩
      | cons e l =>
          obtain ⟨suffix, hs⟩ := h
          obtain ⟨rfl, hl⟩ := List.cons.inj hs
          obtain ⟨c, rfl, tail, rfl⟩ := ih b path (log := l) ⟨suffix, hl⟩
          exact ⟨down b c, rfl, tail, rfl⟩

/-- A path visits a cursor precisely when its trace begins with the cursor's trace. -/
theorem exists_plug_iff (c : Cursor program) (path : Path program) :
    (∃ tail, c.plug tail = path) ↔ c.trace.toList <+: (Path.trace program path).toList := by
  constructor
  · rintro ⟨tail, rfl⟩
    rw [trace_plug]
    exact ⟨_, rfl⟩
  · intro h
    obtain ⟨d, he, hd⟩ := exists_of_trace_prefix path h
    have : d = c := trace_injective (congrArg FreeMonoid.ofList he)
    exact this ▸ hd

/-! ## Immediate edges and extension witnesses -/

namespace Edge

/-- Evidence for one immediate descent and its selected child. -/
inductive Witness : (program residual : FreeM P α) → Type (max uA uB v)
  | down {a : P.A} {next : P.B a → FreeM P α} (answer : P.B a) :
      Witness (FreeM.liftBind a next) (next answer)

end Edge

/-- A one-edge cursor with its residual exposed definitionally. -/
structure Edge (program : FreeM P α) where
  /-- Child selected by the edge. -/
  residual : FreeM P α
  /-- Typed evidence for the immediate descent. -/
  witness : Edge.Witness program residual

namespace Edge

/-- Select one immediate child of an internal node. -/
def down {a : P.A} {next : P.B a → FreeM P α} (answer : P.B a) :
    Edge (FreeM.liftBind a next) :=
  ⟨next answer, Witness.down answer⟩

/-- Regard an immediate edge as a cursor. -/
def toCursor : {program : FreeM P α} → (edge : Edge program) → Cursor program
  | _, ⟨_, .down (next := next) answer⟩ =>
      Cursor.down answer (Cursor.root (next answer))

@[simp]
theorem residual_toCursor (edge : Edge program) :
    edge.toCursor.residual = edge.residual := by
  cases edge with
  | mk residual witness => cases witness; rfl

@[simp]
theorem length_toCursor (edge : Edge program) :
    edge.toCursor.length = 1 := by
  cases edge with
  | mk residual witness => cases witness; rfl

end Edge

/-- Witness that `later` continues `earlier` from its selected residual. -/
structure Extends (earlier later : Cursor program) : Type (max uA uB v) where
  /-- Continuation from the earlier cursor's residual. -/
  continuation : Cursor earlier.residual
  /-- Composing the continuation gives the later cursor. -/
  comp_eq : earlier.comp continuation = later

namespace Extends

variable {earlier later : Cursor program}

/-- Every cursor extends itself by the root cursor on its residual. -/
def refl (cursor : Cursor program) : Extends cursor cursor where
  continuation := root cursor.residual
  comp_eq := comp_root cursor

/-- Compose two cursor-extension witnesses. -/
def trans {first second third : Cursor program}
    (firstToSecond : Extends first second)
    (secondToThird : Extends second third) : Extends first third := by
  rcases firstToSecond with ⟨continuation₁, rfl⟩
  rcases first with ⟨firstResidual, firstSpine⟩
  rcases continuation₁ with ⟨secondResidual, secondSpine⟩
  rcases secondToThird with ⟨continuation₂, comp_eq₂⟩
  refine ⟨⟨continuation₂.residual,
    secondSpine.comp continuation₂.spine⟩, ?_⟩
  simpa only [comp, Spine.comp_assoc] using comp_eq₂

/-- Extending a cursor adds the length of the retained continuation. -/
theorem length_eq (extension : Extends earlier later) :
    later.length = earlier.length + extension.continuation.length :=
  calc
    later.length = (earlier.comp extension.continuation).length :=
      congrArg length extension.comp_eq.symm
    _ = earlier.length + extension.continuation.length :=
      length_comp earlier extension.continuation

/-- Cursor length is monotone under extension. -/
theorem length_le (extension : Extends earlier later) :
    earlier.length ≤ later.length := by
  rw [extension.length_eq]
  omega

/-- Extending a cursor appends the continuation trace. -/
theorem trace_eq (extension : Extends earlier later) :
    later.trace = earlier.trace * extension.continuation.trace :=
  calc
    later.trace = (earlier.comp extension.continuation).trace :=
      congrArg Cursor.trace extension.comp_eq.symm
    _ = earlier.trace * extension.continuation.trace :=
      trace_comp earlier extension.continuation

end Extends

/-- Witness that `later` is exactly one edge beyond `earlier`. -/
structure ExtendsByOne (earlier later : Cursor program) : Type (max uA uB v) where
  /-- Immediate edge below the earlier cursor. -/
  edge : Edge earlier.residual
  /-- Composing the edge gives the later cursor. -/
  comp_eq : earlier.comp edge.toCursor = later

namespace ExtendsByOne

variable {earlier later : Cursor program}

/-- Forget that an extension consists of exactly one edge. -/
def toExtends (extension : ExtendsByOne earlier later) : Extends earlier later where
  continuation := extension.edge.toCursor
  comp_eq := extension.comp_eq

/-- A one-edge extension increases cursor length by exactly one. -/
theorem length_eq_add_one (extension : ExtendsByOne earlier later) :
    later.length = earlier.length + 1 :=
  calc
    later.length = (earlier.comp extension.edge.toCursor).length :=
      congrArg length extension.comp_eq.symm
    _ = earlier.length + extension.edge.toCursor.length :=
      length_comp earlier extension.edge.toCursor
    _ = earlier.length + 1 := by rw [Edge.length_toCursor]

end ExtendsByOne

/-! ## Terminal cursors and complete paths -/

/-- A cursor is terminal when its residual is a leaf. -/
def IsTerminal (cursor : Cursor program) : Prop :=
  ∃ output : α, cursor.residual = FreeM.pure output

/-- The terminal cursor selected by a complete path. -/
def ofPath : (program : FreeM P α) → Path program → Cursor program
  | .pure output, _ => root (FreeM.pure output)
  | .liftBind _ next, ⟨answer, tail⟩ => down answer (ofPath (next answer) tail)

@[simp]
theorem residual_ofPath : (program : FreeM P α) → (path : Path program) →
    (ofPath program path).residual = FreeM.pure (output program path)
  | .pure _, _ => rfl
  | .liftBind _ next, ⟨answer, tail⟩ => residual_ofPath (next answer) tail

@[simp]
theorem ofPath_plug (cursor : Cursor program) (path : Path cursor.residual) :
    ofPath program (cursor.plug path) = cursor.comp (ofPath cursor.residual path) := by
  cases cursor with
  | mk residual spine =>
      induction spine with
      | root => rfl
      | down answer tail ih =>
          change down answer (ofPath _ (tail.plug path)) =
            down answer ((⟨_, tail⟩ : Cursor _).comp (ofPath _ path))
          simpa [plug, comp] using congrArg (down answer) (ih path)

/-- A terminal cursor together with its selected leaf payload. -/
structure Terminal (program : FreeM P α) where
  /-- Complete cursor ending at a leaf. -/
  cursor : Cursor program
  /-- Payload stored at the selected leaf. -/
  output : α
  /-- The selected residual is exactly that leaf. -/
  residual_eq : cursor.residual = FreeM.pure output

namespace Terminal

@[ext]
theorem ext {left right : Terminal program}
    (cursor_eq : left.cursor = right.cursor)
    (output_eq : left.output = right.output) : left = right := by
  cases left
  simp_all

/-- A terminal cursor satisfies `Cursor.IsTerminal`. -/
theorem isTerminal (terminal : Terminal program) : terminal.cursor.IsTerminal :=
  ⟨terminal.output, terminal.residual_eq⟩

/-- The unique path through the selected leaf residual. -/
def residualPath (terminal : Terminal program) : Path terminal.cursor.residual :=
  terminal.residual_eq.symm ▸
    (⟨⟩ : Path (FreeM.pure (P := P) terminal.output))

@[simp]
theorem ofPath_residualPath (terminal : Terminal program) :
    ofPath terminal.cursor.residual terminal.residualPath = root terminal.cursor.residual := by
  cases terminal with
  | mk cursor leaf residual_eq =>
      cases cursor with
      | mk residual spine =>
          dsimp at residual_eq ⊢
          subst residual
          rfl

end Terminal

/-- A cursor is terminal exactly when it is the cursor of a data-bearing
terminal bundle. -/
theorem isTerminal_iff_exists_terminal (cursor : Cursor program) :
    cursor.IsTerminal ↔
      ∃ terminal : Terminal program, terminal.cursor = cursor := by
  constructor
  · rintro ⟨output, residual_eq⟩
    exact ⟨⟨cursor, output, residual_eq⟩, rfl⟩
  · rintro ⟨terminal, rfl⟩
    exact terminal.isTerminal

/-- Convert a complete path to the corresponding terminal cursor. -/
def terminalOfPath : (program : FreeM P α) → Path program → Terminal program
  | .pure output, _ =>
      ⟨root (FreeM.pure output), output, rfl⟩
  | .liftBind _ next, ⟨answer, tail⟩ =>
      let terminal := terminalOfPath (next answer) tail
      ⟨down answer terminal.cursor, terminal.output, terminal.residual_eq⟩

/-- Convert a terminal cursor to its complete path. -/
def pathOfTerminal (terminal : Terminal program) : Path program :=
  terminal.cursor.plug terminal.residualPath

@[simp]
theorem terminalOfPath_cursor : (program : FreeM P α) → (path : Path program) →
    (terminalOfPath program path).cursor = ofPath program path
  | .pure _, _ => rfl
  | .liftBind _ next, ⟨answer, tail⟩ => by
      change down answer (terminalOfPath (next answer) tail).cursor =
        down answer (ofPath (next answer) tail)
      rw [terminalOfPath_cursor]

@[simp]
theorem terminalOfPath_output : (program : FreeM P α) → (path : Path program) →
    (terminalOfPath program path).output = output program path
  | .pure _, _ => rfl
  | .liftBind _ next, ⟨answer, tail⟩ => terminalOfPath_output (next answer) tail

@[simp]
theorem pathOfTerminal_terminalOfPath :
    (program : FreeM P α) → (path : Path program) →
      pathOfTerminal (terminalOfPath program path) = path
  | .pure _, _ => rfl
  | .liftBind a next, ⟨answer, tail⟩ => by
      change (⟨answer, pathOfTerminal (terminalOfPath (next answer) tail)⟩ :
        Path (FreeM.liftBind a next)) = ⟨answer, tail⟩
      rw [pathOfTerminal_terminalOfPath]

theorem Terminal.output_eq_output_pathOfTerminal (terminal : Terminal program) :
    terminal.output = FreeM.output program (pathOfTerminal terminal) := by
  change terminal.output = FreeM.output program (terminal.cursor.plug terminal.residualPath)
  rw [output_plug]
  cases terminal with
  | mk cursor leaf residual_eq =>
      cases cursor with
      | mk residual spine =>
          dsimp at residual_eq ⊢
          subst residual
          rfl

@[simp]
theorem terminalOfPath_pathOfTerminal :
    (terminal : Terminal program) →
      terminalOfPath program (pathOfTerminal terminal) = terminal := by
  intro terminal
  have cursor_eq :
      (terminalOfPath program (pathOfTerminal terminal)).cursor = terminal.cursor := by
    rw [terminalOfPath_cursor]
    change ofPath program (terminal.cursor.plug terminal.residualPath) = terminal.cursor
    rw [ofPath_plug, Terminal.ofPath_residualPath, comp_root]
  have output_eq :
      (terminalOfPath program (pathOfTerminal terminal)).output = terminal.output := by
    rw [terminalOfPath_output]
    exact (Terminal.output_eq_output_pathOfTerminal terminal).symm
  exact Terminal.ext cursor_eq output_eq

/-- Terminal cursors are equivalent to complete paths. -/
def terminalEquivPath (program : FreeM P α) : Terminal program ≃ Path program where
  toFun := pathOfTerminal
  invFun := terminalOfPath program
  left_inv := terminalOfPath_pathOfTerminal
  right_inv := pathOfTerminal_terminalOfPath program

end Cursor

end PFunctor.FreeM
