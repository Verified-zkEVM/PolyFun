/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

public import Lean.Meta.Tactic.Simp.RegisterCommand
public meta import Lean.Meta.Tactic.Simp.Attr

/-!
# Simp sets for program logic

Use `wp_goal` to turn a judgment into a core triple before running `vcgen`. Use `wp_norm`
on the resulting verification conditions. For an exact calculation, `wp_eval` rewrites
weakest preconditions directly. Import `PolyFun.Control.Do.Normalization` for the generic
equations and `PolyFun.Control.Do.Expectation` for the event rules.
-/

@[expose] public section

/-- Simp set that rewrites the assertion vocabulary of core's `Std.WP` in the verification
conditions of `vcgen` into the vocabulary of the assertion carrier. -/
register_simp_attr wp_norm

/-- Equivalences from external judgments to core triples, for use before `vcgen`. -/
register_simp_attr wp_goal

/-- Equations evaluating exact weakest preconditions, independent of VC generation. -/
register_simp_attr wp_eval
