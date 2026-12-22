/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

import PolyFun.PFunctor.Dynamical.Context

/-!
# Contexts of trees and of orbit prefixes through ordinary imports

The bodies of `PFunctor.M.Context.plug`, `PFunctor.M.Vertex.toContext`,
`PFunctor.DynSystem.frame` and `PFunctor.DynSystem.Prefix.toContext` are public, and the first
examples evaluate them by `rfl`.

The last examples are the uses of a consumer whose interface lives in `Type`: plugging the
subtree at a vertex into its context gives the tree, a vertex is determined by its context, and
plugging the behaviour from the last state of an orbit prefix into its context gives the behaviour
from the first state.
-/

universe u uA uB

namespace PolyFunTest.ModuleAPI.MContext

open PFunctor

/-! ## Public bodies -/

section Bodies

variable {P : PFunctor.{uA, uB}} [∀ a, DecidableEq (P.B a)]

example (r : M P) : M.Context.plug ([] : M.Context P) r = r :=
  rfl

example (fr : (derivative P).Obj (M P)) (ctx : M.Context P) (r : M P) :
    M.Context.plug (fr :: ctx) r = M.mk (Obj.plug fr (M.Context.plug ctx r)) :=
  rfl

example (t : M P) : (M.Vertex.root t).toContext = [] :=
  rfl

variable {S : Type u}

example (s : DynSystem S P) (st : S) (d : P.B (s.expose st)) :
    s.frame st d = (Obj.unplug (Obj.mk (s.expose st) fun b => s.behavior (s.update st b)) d).1 :=
  rfl

example (s : DynSystem S P) (st : S) :
    (DynSystem.Prefix.nil : DynSystem.Prefix s st 0).toContext = [] :=
  rfl

end Bodies

/-! ## An interface in `Type` -/

section Consumer

variable {P : PFunctor.{0, 0}} [∀ a, DecidableEq (P.B a)]

example {t : M P} (vertex : M.Vertex t) : M.Context.plug vertex.toContext vertex.subtree = t :=
  vertex.plug_toContext

example {t : M P} : Function.Injective (M.Vertex.toContext (t := t)) :=
  M.Vertex.toContext_injective

example {S : Type} (s : DynSystem S P) {st : S} {n : ℕ} (pre : DynSystem.Prefix s st n) :
    M.Context.plug pre.toContext (s.behavior pre.last) = s.behavior st :=
  pre.plug_toContext

end Consumer

end PolyFunTest.ModuleAPI.MContext
