/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFunFrontier.Realizability.Adequacy.Monomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Sampling

/-!
# Calls to a handler of a monomial interface

The interface `Coin` is `monomial Unit Bool`, and its handler `fair` draws a fair bit. The program
`notCoin` flips the coin and negates the bit. Its derivation is one
`isPolyRealizableOn_monomialCall`, with the access from the certificate of a fair bit by
`SigmaAccess.of_isPPTOn_monomial`, and `IsPolyRealizableOn.isPPTOn` concludes `IsPPTOn` of the
handled program. The example fails if the call stops unifying with a program that maps the answer
in `<$>` form, or if the access comes to need more than the certificate of the handler.

The interface `Sampler` has requests that carry a precision `n` and a description `d`, answered by a
number, like an exponent sampler of a group family. Its handler is an arbitrary procedure with an
`IsPPTOn` certificate at the encoding of the pairs `(n, d)`. The program `keygen` maps the result of
the program `exponent`, which draws at `(n, desc n)`, by a map of the precision and the exponent.
Its derivation is `isPolyRealizableOn_monomialLift` followed by `IsPolyRealizableOn.mapWith`, with
the boundary of the call named. The call and the map are also one step,
`isPolyRealizableOn_monomialCall`, which needs no boundary named and holds on every domain. The
examples fail if a rule stops unifying through the definitions of `exponent` and `keygen`, or if
`mapWith` or `isPolyRealizableOn_monomialCall` comes to read the pair in another order than
`(input, answer)`. The one-step example also fails if `isPolyRealizableOn_monomialCall` stops
holding on every domain.
-/

public section

namespace PolyFunFrontierTest.Monomial

open PFunctor PFunctor.DynSystem PFunctor.DynSystem.DynComputation Turing.MultiTapeTM
open Cslib Cslib.Probability

/-! ## One flip of a fair coin -/

/-- One request, answered by a bit. -/
abbrev Coin : PFunctor.{0, 0} := monomial Unit Bool

/-- The handler that answers the request with a fair bit. -/
noncomputable def fair : Handler ProbComp Coin where
  toFun _ := ProbComp.uniform Bool

/-- Flip the coin and negate the bit. -/
def notCoin (_ : Unit) : Coin.FreeM Bool := (!·) <$> FreeM.lift (P := Coin) ()

/-- The negated flip, handled by the fair coin, is strict PPT. -/
theorem notCoin_isPPTOn : IsPPTOn encUnit encBool fun input => (notCoin input).liftM fair := by
  have access := SigmaAccess.of_isPPTOn_monomial (handler := fair) (isPPTOn_uniform_bool encUnit)
  exact IsPolyRealizableOn.isPPTOn (bd := ⟨encUnit, encBool, encUnit,
    encMonomialIdx encUnit encBool⟩) fair access.isPPTOn
      (isPolyRealizableOn_monomialCall access (.const ()) (ComputableInPolyTime.of_finite _))

/-! ## A sampler whose request carries its parameters -/

variable {D : Type} (encDesc : D ↪ List Bool) (encExp : ℕ ↪ List Bool)

/-- A request carries a precision and a description, and its answer is a number. -/
abbrev Sampler (D : Type) : PFunctor.{0, 0} := monomial (ℕ × D) ℕ

variable (sample : ℕ × D → ProbComp ℕ) (desc : ℕ → D) (publicKey : ℕ → ℕ → List Bool)

/-- The handler answers each request with the procedure `sample`. -/
noncomputable def sampler : Handler ProbComp (Sampler D) where
  toFun := sample

/-- Draw a number at the precision `n` and the description `desc n`. -/
def exponent (n : ℕ) : (Sampler D).FreeM ℕ := FreeM.lift (P := Sampler D) (n, desc n)

/-- Draw a number and derive a key from the precision and the number. -/
def keygen (n : ℕ) : (Sampler D).FreeM (List Bool) := publicKey n <$> exponent desc n

/-- Key generation, handled by the sampler, is strict PPT. -/
theorem keygen_isPPTOn (hsample : IsPPTOn (encPair encUnary encDesc) encExp sample)
    (hdesc : ComputableInPolyTime desc encUnary encDesc)
    (hkey : ComputableInPolyTime (fun pair : ℕ × ℕ => publicKey pair.1 pair.2)
      (encPair encUnary encExp) encBits) :
    IsPPTOn encUnary encBits fun n => (keygen desc publicKey n).liftM (sampler sample) := by
  classical
  have access := SigmaAccess.of_isPPTOn_monomial (handler := sampler sample) hsample
  refine IsPolyRealizableOn.isPPTOn (bd := ⟨encUnary, encBits, encPair encUnary encDesc,
    encMonomialIdx (encPair encUnary encDesc) encExp⟩) _ access.isPPTOn ?_
  exact (isPolyRealizableOn_monomialLift (bd := ⟨encUnary, encExp, _, _⟩) access
    (ComputableInPolyTime.id'.prod hdesc)).mapWith hkey

/-- The call and the map of `keygen` are one step, on every domain. The boundary follows from the
access and the maps. -/
example [DecidableEq D] (hsample : IsPPTOn (encPair encUnary encDesc) encExp sample)
    (hdesc : ComputableInPolyTime desc encUnary encDesc)
    (hkey : ComputableInPolyTime (fun pair : ℕ × ℕ => publicKey pair.1 pair.2)
      (encPair encUnary encExp) encBits) {s : Set ℕ} :
    IsPolyRealizableOn StepClass.multiTapePolyTime ⟨encUnary, encBits, encPair encUnary encDesc,
      encMonomialIdx (encPair encUnary encDesc) encExp⟩
      (fun position answer => answer ∈ (ProbComp.eval (sampler sample position)).support) s
      (keygen desc publicKey) :=
  isPolyRealizableOn_monomialCall (SigmaAccess.of_isPPTOn_monomial hsample)
    (ComputableInPolyTime.id'.prod hdesc) hkey

end PolyFunFrontierTest.Monomial
