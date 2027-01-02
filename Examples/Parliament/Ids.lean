/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

/-!
# Typed identifiers

A journal names members, questions, committees and requests for a ruling by number. `Id kind` pairs
the number with the kind of thing it names, so the number of a question is not accepted where the
number of a member is expected.

A numeral elaborates at whichever kind its position expects. The types separate identifiers that
reach a procedure as variables.
-/

@[expose] public section

namespace Parliament

/-- The kinds of thing that a journal names by number. -/
inductive IdKind where
  | member | question | committee | request
  deriving DecidableEq, Repr

/-- A number that names one thing of the given kind. -/
structure Id (kind : IdKind) where
  /-- The number as a journal writes it. -/
  number : Nat
  deriving DecidableEq

namespace Id

variable {kind : IdKind}

instance {n : Nat} : OfNat (Id kind) n := ⟨⟨n⟩⟩
instance : ToString (Id kind) := ⟨fun id => toString id.number⟩
instance : Repr (Id kind) := ⟨fun id precedence => reprPrec id.number precedence⟩

end Id

/-- Identity of a roster member. -/
abbrev MemberId := Id .member
/-- Identity allocated to a proposed question. -/
abbrev QuestionId := Id .question
/-- Identity of a registered committee. -/
abbrev CommitteeId := Id .committee
/-- Identity of a request for a ruling. -/
abbrev RequestId := Id .request

end Parliament
