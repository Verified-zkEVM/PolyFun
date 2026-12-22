/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.M.Vertex
public import PolyFun.PFunctor.Derivative

/-!
# Vertices of possibly infinite trees as contexts

A vertex of a tree `t : M P` is a finite path from the root. This module reads it as a one-hole
context: the list of frames from the root to the vertex, each a layer of the tree with the
direction taken and the subtrees at the other directions. A frame is an element of
`(PFunctor.derivative P).Obj (M P)`, as a frame of a free program is an element of
`(PFunctor.derivative P).Obj (FreeM P α)` (`PFunctor.FreeM.Frame`).

Plugging the subtree at a vertex into its context gives the tree back
(`PFunctor.M.Vertex.plug_toContext`), and a vertex is determined by its context
(`PFunctor.M.Vertex.toContext_injective`). Contexts are lists with no index, so the operations of
vertices become list operations with no transport: the depth is the length, concatenation is
append, and the split at a depth is `take` and `drop`.

## Main definitions

* `PFunctor.M.Context`: one-hole contexts of trees, as lists of frames.
* `PFunctor.M.Context.plug`: put a tree at the hole of a context.
* `PFunctor.M.Vertex.toContext`: the context of a vertex.

## Main statements

* `PFunctor.M.Vertex.plug_toContext`: plugging the subtree at a vertex into its context gives the
  tree.
* `PFunctor.M.Vertex.toContext_injective`: its context determines a vertex.
* `PFunctor.M.Vertex.length_toContext`, `PFunctor.M.Vertex.toContext_append`,
  `PFunctor.M.Vertex.toContext_splitAt_fst`, `PFunctor.M.Vertex.toContext_splitAt_snd`: depth,
  concatenation and splitting are length, append, `take` and `drop`.
* `PFunctor.M.Vertex.IsPrefix.toContext`: a prefix of a vertex has a prefix of its context.
-/

public section

universe uA uB

namespace PFunctor.M

variable {P : PFunctor.{uA, uB}}

/-- A one-hole context of a tree of `M P`: its frames, from the root to the hole. -/
abbrev Context (P : PFunctor.{uA, uB}) : Type (max uA uB) :=
  List ((derivative P).Obj (M P))

namespace Context

variable [∀ a, DecidableEq (P.B a)]

/-- Put the tree `r` at the hole of a context: each frame becomes a node whose child at the
direction taken is the rest of the context plugged with `r`. -/
@[expose] def plug : Context P → M P → M P
  | [], r => r
  | fr :: ctx, r => M.mk (Obj.plug fr (plug ctx r))

@[simp]
theorem plug_nil (r : M P) : plug ([] : Context P) r = r :=
  rfl

theorem plug_cons (fr : (derivative P).Obj (M P)) (ctx : Context P) (r : M P) :
    plug (fr :: ctx) r = M.mk (Obj.plug fr (plug ctx r)) :=
  rfl

/-- Plugging into an appended context plugs into the inner context and then into the outer
one. -/
@[simp]
theorem plug_append (ctx₁ ctx₂ : Context P) (r : M P) :
    plug (ctx₁ ++ ctx₂) r = plug ctx₁ (plug ctx₂ r) := by
  induction ctx₁ with
  | nil => rfl
  | cons fr ctx ih => rw [List.cons_append, plug_cons, plug_cons, ih]

end Context

namespace Vertex

/-- The context of a vertex: at each step, the layer of the tree with the direction taken. -/
@[expose] def toContext : {t : M P} → Vertex t → Context P
  | _, .root _ => []
  | t, .child direction next => (Obj.unplug (M.dest t) direction).1 :: toContext next

@[simp]
theorem toContext_root (t : M P) : (Vertex.root t).toContext = [] :=
  rfl

@[simp]
theorem toContext_child {t : M P} (direction : P.B (M.head t))
    (next : Vertex (M.children t direction)) :
    (Vertex.child direction next).toContext =
      (Obj.unplug (M.dest t) direction).1 :: next.toContext :=
  rfl

/-- The depth of a vertex is the length of its context. -/
@[simp]
theorem length_toContext {t : M P} (vertex : Vertex t) :
    vertex.toContext.length = vertex.depth := by
  induction vertex with
  | root => rfl
  | child direction next ih => simp [ih]

/-- **Plugging the subtree at a vertex into its context gives the tree.** -/
theorem plug_toContext [∀ a, DecidableEq (P.B a)] {t : M P} (vertex : Vertex t) :
    Context.plug vertex.toContext vertex.subtree = t := by
  induction vertex with
  | root => rfl
  | @child t direction next ih =>
      rw [toContext_child, Context.plug_cons, subtree_child, ih]
      exact (congrArg M.mk (Obj.plug_unplug (M.dest t) direction)).trans (M.mk_dest t)

/-- Concatenating vertices appends their contexts. -/
@[simp]
theorem toContext_append {t : M P} (initial : Vertex t) (suffix : Vertex (subtree initial)) :
    (append initial suffix).toContext = initial.toContext ++ suffix.toContext := by
  induction initial with
  | root => rfl
  | child direction next ih => exact congrArg (List.cons _) (ih suffix)

/-- **Its context determines a vertex.** -/
theorem toContext_injective {t : M P} : Function.Injective (toContext (t := t)) := by
  intro vertex vertex' h
  induction vertex with
  | root => cases vertex' with
    | root => rfl
    | child => simp at h
  | @child t direction next ih => cases vertex' with
    | root => simp at h
    | child direction' next' =>
      simp only [toContext_child, List.cons.injEq] at h
      obtain ⟨hfr, hctx⟩ := h
      have hdir : direction = direction' :=
        eq_of_heq (Sigma.mk.inj_iff.1
          (congrArg (fun fr : (derivative P).Obj (M P) => fr.fst) hfr)).2
      subst hdir
      exact congrArg (Vertex.child direction) (ih hctx)

/-- Splitting a vertex at depth `n` takes the first `n` frames of its context. -/
theorem toContext_splitAt_fst (n : ℕ) {t : M P} (vertex : Vertex t) :
    (splitAt n vertex).1.toContext = vertex.toContext.take n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
      cases vertex with
      | root => rfl
      | child direction next =>
          rw [splitAt_succ_child, toContext_child, toContext_child, List.take_succ_cons, ih]

/-- The rest of a vertex split at depth `n` has the frames of its context after the first
`n`. -/
theorem toContext_splitAt_snd (n : ℕ) {t : M P} (vertex : Vertex t) :
    (splitAt n vertex).2.toContext = vertex.toContext.drop n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
      cases vertex with
      | root => rfl
      | child direction next =>
          rw [splitAt_succ_child, toContext_child, List.drop_succ_cons]
          exact ih next

/-- A prefix of a vertex has a prefix of its context. -/
theorem IsPrefix.toContext {t : M P} {initial vertex : Vertex t} (h : IsPrefix initial vertex) :
    initial.toContext <+: vertex.toContext := by
  obtain ⟨suffix, rfl⟩ := h
  exact ⟨suffix.toContext, (toContext_append initial suffix).symm⟩

end Vertex

end PFunctor.M
