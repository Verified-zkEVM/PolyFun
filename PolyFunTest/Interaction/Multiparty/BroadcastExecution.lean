/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.Interaction.Multiparty.BroadcastExecution
meta import PolyFun.Interaction.Multiparty.BroadcastExecution

/-! # Running every party of a broadcast protocol -/

open Interaction Multiparty.Broadcast

@[expose] public section

namespace PolyFunTest.BroadcastExecution

/-- Party `false` chooses a bit, then party `true` chooses a bit. -/
abbrev spec : TypeTree := .node Bool fun _ => .node Bool fun _ => .done

/-- The first move belongs to `false`, every second move to `true`. -/
def owners : PartyDecoration Bool spec := ⟨false, fun _ => ⟨true, fun _ => ⟨⟩⟩⟩

/-- Choose `true` first, then copy the first bit. -/
def copy : TypeTree.Sampler Id spec := ⟨true, fun b => ⟨b, fun _ => ⟨⟩⟩⟩

/-- Choose `true` first, then negate the first bit. -/
def negate : TypeTree.Sampler Id spec := ⟨true, fun b => ⟨!b, fun _ => ⟨⟩⟩⟩

/-- The bits of a complete path. -/
def bits (path : TypeTree.Path spec) : Bool × Bool := (path.1, path.2.1)

-- Each party's share of `copy`, run together, plays the path `copy` samples.
/-- info: ((true, true), true, true) -/
#guard_msgs in
#eval (bits (Id.run (InteractionOver.run owners (fun p => project p spec owners copy)
    (fun _ _ => PUnit.unit) deterministic)).1, bits (Id.run (TypeTree.samplePath spec copy)))

-- When party `true` follows its share of a different sampler, the run changes: the play is
-- decided by each party's own share, not by a shared global choice.
/-- info: (true, false) -/
#guard_msgs in
#eval bits (Id.run (InteractionOver.run owners
    (fun p => if p then project p spec owners negate else project p spec owners copy)
    (fun _ _ => PUnit.unit) deterministic)).1

end PolyFunTest.BroadcastExecution

end
