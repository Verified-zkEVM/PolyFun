/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Dynamical.Run
public import PolyFun.PFunctor.Dynamical.Trajectory
public import PolyFun.PFunctor.M.Context

/-!
# Orbit prefixes as contexts of the behaviour tree

A prefix of an orbit of a system (`PFunctor.DynSystem.Prefix`) is a finite run that may stop at
any state. This module reads it as a one-hole context of the system's behaviour tree
(`PFunctor.DynSystem.behavior`), as a vertex of a tree of `M P` is one
(`PFunctor.M.Vertex.toContext`): each step is the layer of the tree at the state it leaves, with
the hole at the direction it takes. Plugging the behaviour from the last state into the context
gives the behaviour from the first (`PFunctor.DynSystem.Prefix.plug_toContext`), the number of
frames is the length of the prefix, and the context determines the prefix
(`PFunctor.DynSystem.Prefix.toContext_injective`). The prefixes of an execution of a concurrent
process (`Interaction.Concurrent.ProcessOver.Prefix`) are prefixes of this kind.

## Main definitions

* `PFunctor.DynSystem.frame`: the layer of the behaviour tree at a state, with a hole.
* `PFunctor.DynSystem.Prefix.toContext`: the context of an orbit prefix.

## Main statements

* `PFunctor.DynSystem.Prefix.plug_toContext`: plugging the behaviour from the last state into
  the context of a prefix gives the behaviour from the first.
* `PFunctor.DynSystem.Prefix.length_toContext`: a prefix of length `n` has `n` frames.
* `PFunctor.DynSystem.Prefix.toContext_injective`: its context determines a prefix.
-/

public section

universe u uA uB

namespace PFunctor.DynSystem

variable {S : Type u} {p : PFunctor.{uA, uB}}

/-- The frame of a step from `st` in direction `d`: the layer of the behaviour tree at `st`, with
the hole at `d` and the behaviour from each other successor state at the other directions. -/
@[expose] def frame (s : DynSystem S p) (st : S) (d : p.B (s.expose st)) :
    (derivative p).Obj (M p) :=
  (Obj.unplug (Obj.mk (s.expose st) fun b => s.behavior (s.update st b)) d).1

/-- Plugging the behaviour from the successor state into the frame of a step gives the
behaviour from the state it leaves. -/
theorem mk_plug_frame [∀ a, DecidableEq (p.B a)] (s : DynSystem S p) (st : S)
    (d : p.B (s.expose st)) :
    M.mk (Obj.plug (s.frame st d) (s.behavior (s.update st d))) = s.behavior st := by
  rw [frame, show s.behavior (s.update st d) =
    (Obj.mk (s.expose st) fun b => s.behavior (s.update st b) : p.Obj (M p)).snd d from rfl,
    Obj.plug_unplug, ← dest_behavior, M.mk_dest]

namespace Prefix

variable {s : DynSystem S p}

/-- The context of an orbit prefix: the frame of each step, from the first state. -/
@[expose] def toContext : {st : S} → {n : ℕ} → Prefix s st n → M.Context p
  | _, _, .nil => []
  | st, _, .step d pre => s.frame st d :: toContext pre

@[simp]
theorem toContext_nil {st : S} : (Prefix.nil : Prefix s st 0).toContext = [] :=
  rfl

@[simp]
theorem toContext_step {st : S} {n : ℕ} (d : p.B (s.expose st))
    (pre : Prefix s (s.update st d) n) :
    (Prefix.step d pre).toContext = s.frame st d :: pre.toContext :=
  rfl

/-- A prefix of length `n` has `n` frames. -/
@[simp]
theorem length_toContext {st : S} {n : ℕ} (pre : Prefix s st n) : pre.toContext.length = n := by
  induction pre with
  | nil => rfl
  | step d pre ih => rw [toContext_step, List.length_cons, ih]

/-- **A prefix is a context of the behaviour tree.** Plugging the behaviour from the last state
into the context of a prefix gives the behaviour from the first. -/
theorem plug_toContext [∀ a, DecidableEq (p.B a)] {st : S} {n : ℕ} (pre : Prefix s st n) :
    M.Context.plug pre.toContext (s.behavior pre.last) = s.behavior st := by
  induction pre with
  | nil => rfl
  | step d pre ih =>
    rw [toContext_step, M.Context.plug_cons, last_step, ih]
    exact s.mk_plug_frame _ d

/-- Its context determines a prefix. -/
theorem toContext_injective {st : S} {n : ℕ} :
    Function.Injective (toContext : Prefix s st n → M.Context p) := by
  intro pre pre' h
  induction pre with
  | nil => cases pre'; rfl
  | step d pre ih =>
    cases pre' with
    | step d' pre' =>
      rw [toContext_step, toContext_step, List.cons_eq_cons] at h
      obtain rfl : d = d' :=
        eq_of_heq (Sigma.mk.inj_iff.1 (congrArg (fun fr => fr.fst) h.1)).2
      rw [ih h.2]

end Prefix

end PFunctor.DynSystem
