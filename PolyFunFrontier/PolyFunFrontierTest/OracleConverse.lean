/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunFrontier.Realizability.Adequacy.OracleConverse
public import PolyFunFrontierTest.OracleDerivation
import CslibFrontier.Tactic.PolyTime

/-!
# The converse of oracle adequacy, and back

The converse turns an oracle PPT program into a derivation over the clocked interface with the
same law. Forward adequacy along `clockLens` turns that derivation back into an oracle PPT
program (`clockedDerivation_isOraclePPTOn`), so the two directions compose to the identity on the
class (`isOraclePPTOn_roundTrip`).

At the hash chain of `PolyFunFrontierTest.OracleDerivation`, which is oracle PPT from its own
derivation, the converse gives a representative over `wordOracle (Option Unit)` that asks `none`
for its coins (`chain_coinRequests`).

The example fails if the derivation the converse builds stops meeting the premises of forward
adequacy, or if the representative of the chain stops being oracle PPT with the chain's law.
-/

public section

namespace PolyFunFrontierTest.OracleConverse

open PFunctor PFunctor.DynSystem PFunctor.DynSystem.DynComputation Turing.MultiTapeTM
open Cslib Cslib.Probability

variable {Operation α β : Type} [DecidableEq Operation] {input : α ↪ List Bool}
  {output : β ↪ List Bool} {program : α → WordOracleComp Operation β}

/-- The derivation the converse builds meets the premises of forward adequacy along `clockLens`:
relabelled, it is oracle PPT, with the law of the program. -/
theorem clockedDerivation_isOraclePPTOn (operation : Operation ↪ List Bool)
    (h : IsOraclePPTOn input output program) :
    ∃ derived : α → FreeM (clockedOracle Operation) (List Bool),
      IsOraclePPTOn input encBits (fun a => (derived a).mapLens clockLens) ∧
        ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
          ProbOracleComp.runWith oracle ((derived a).mapLens clockLens) s =
            ProbOracleComp.runWith oracle (output <$> program a) s := by
  have : Finite Operation := h.1
  obtain ⟨derived, hderived, hlaw⟩ := exists_clockedDerivation_of_isOraclePPTOn operation h
  have hcap : ComputableInPolyTime
      (fun position : (clockedOracle Operation).A => position.elim (fun _ => 0) Prod.snd)
      (clockPosEncoding operation) encUnary := by
    polytime
  exact ⟨derived, hderived.isOraclePPTOn_mapLens (clockLens_isAdmissible operation input encBits)
    clockAllows_clockLens clockLens_readsReplyPrefix hcap
    (fun a => callsIn_clockLens_fairPositions _), hlaw⟩

/-- The converse followed by forward adequacy gives back the class. -/
theorem isOraclePPTOn_roundTrip (operation : Operation ↪ List Bool)
    (h : IsOraclePPTOn input output program) : IsOraclePPTOn input output program := by
  obtain ⟨_, hderived, hlaw⟩ := clockedDerivation_isOraclePPTOn operation h
  exact IsOraclePPTOn.iff_encoded.2 (hderived.congr hlaw)

open PolyFunFrontierTest.OracleDerivation in
/-- The hash chain has an oracle PPT representative that draws no coins of its own and runs as the
chain once its requests to `none` are answered with fair bits. -/
theorem chain_coinRequests :
    ∃ program' : ℕ × List Bool → WordOracleComp (Option Unit) (List Bool),
      IsOraclePPTOn (encPair encUnary encBits) encBits program' ∧
        (∀ a, (program' a).CallsIn (Set.range Sum.inr)) ∧
        ∀ a (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) s,
          ProbOracleComp.runWith (coinOracle oracle) (program' a) s =
            ProbOracleComp.runWith oracle (encBits <$> chain a) s :=
  exists_coinRequests_of_isOraclePPTOn encUnit chain_isOraclePPTOn

end PolyFunFrontierTest.OracleConverse
