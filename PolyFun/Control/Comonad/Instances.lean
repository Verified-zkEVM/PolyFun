/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import PolyFun.Control.Comonad.Basic
public import Mathlib.Data.Stream.Init
public import Batteries.Data.List.Basic

/-!
# Instances of Comonads

Comonad, `Coapplicative`, and lawfulness instances for a range of concrete functors,
together with two comonad transformers and an unquotiented Day carrier.

## Main definitions

* `NonEmptyList`: a list with a distinguished head, carrying the non-empty-tails comonad.
* `List.Zipper`: a list with a distinguished focus, carrying the zipper comonad.
* `EnvT`, `StoreT`: the environment and store comonad transformers over a base comonad.
* `Day`: raw Day-convolution data, without the coend quotient or a lawfulness instance.

The identity functor `Id`, products `Prod ε`, and streams `Stream'` also receive their
comonad instances here.
-/

@[expose] public section

universe u v -- Declare universes

namespace Id

instance : Extract Id where
  extract := id

instance : Extend Id where
  extend wx f := f wx

instance : Coseq Id where
  coseq wx wy := (wx, wy)

instance : Coapplicative Id where
  -- Functor instance is already available for Id

instance : Comonad Id where
  -- Relies on default map implementation `extend wa (f ∘ extract)`

-- Lawfulness Proofs for Id

instance : LawfulCoapplicative Id where
  id_map _ := rfl
  comp_map _ _ _ := rfl
  map_const := rfl
  coseqLeft_eq _ _ := rfl
  coseqRight_eq _ _ := rfl
  coseq_assoc _ _ _ := rfl
  map_coseq _ _ _ _ := rfl

instance : LawfulComonad Id where
  map_eq_extend_extract _ _ := rfl
  extend_extract _ := rfl
  extract_extend _ _ := rfl
  extend_assoc _ _ _ := rfl

end Id

namespace Prod

variable {ε : Type u}

instance : Extract (Prod ε) where
  extract := Prod.snd -- Extract the value part

instance : Extend (Prod ε) where
  extend wx f := (wx.1, f wx) -- Keep the environment, compute new value from old context

instance instFunctorProd : Functor (Prod ε) where -- Need Functor explicitly for Coapplicative
  map f wx := (wx.1, f wx.2)

instance : Coseq (Prod ε) where
  coseq wx wy := (wx.1, (wx.2, wy.2)) -- Retain the left environment.
  -- The right environment `wy.1` is discarded.

-- Let Lean synthesize from base instances and defaults
instance : Coapplicative (Prod ε) where
  -- Functor, Extract, Coseq instances are defined above.
  -- coseqLeft and coseqRight will use the defaults from Coapplicative class definition.

-- Let Lean synthesize from base instances
instance : Comonad (Prod ε) where
  -- Functor, Extract, and Extend instances are defined above.
  -- map will use the default from Comonad class definition.

-- Lawfulness Proofs for Prod ε

instance : LawfulFunctor (Prod ε) where
  id_map _ := rfl
  comp_map _ _ _ := rfl
  map_const := rfl

instance : LawfulCoapplicative (Prod ε) where
  -- Inherits LawfulFunctor proofs
  coseqLeft_eq _ _ := rfl
  coseqRight_eq _ _ := rfl
  coseq_assoc _ _ _ := rfl
  map_coseq _ _ _ _ := rfl

instance : LawfulComonad (Prod ε) where
  -- Inherits LawfulFunctor proofs
  map_eq_extend_extract _ _ := rfl
  extend_extract _ := rfl
  extract_extend _ _ := rfl
  extend_assoc _ _ _ := rfl

end Prod

-- Definition of NonEmptyList --

/-- A list guaranteed to have at least one element. -/
structure NonEmptyList (α : Type u) where
  /-- The guaranteed first element. -/
  head : α
  /-- The remaining, possibly empty, elements. -/
  tail : List α

deriving Repr, DecidableEq

namespace NonEmptyList
variable {α β : Type u} -- Declare universes here

/-- Convert a `NonEmptyList` to a `List`. -/
def toList (nel : NonEmptyList α) : List α := nel.head :: nel.tail

/-- Create a `NonEmptyList` from a `List` if it's non-empty. -/
def fromList? : List α → Option (NonEmptyList α)
  | [] => none
  | h :: t => some ⟨h, t⟩

/-- Map a function over a `NonEmptyList`. -/
def map (f : α → β) : NonEmptyList α → NonEmptyList β
  | ⟨h, t⟩ => ⟨f h, List.map f t⟩

/-- Get the head of the `NonEmptyList` (extract). -/
@[simp] def headNel (nel : NonEmptyList α) : α := nel.head

/-- Zip two `NonEmptyList`s. The resulting list length is the minimum of the two input lengths. -/
def zip : NonEmptyList α → NonEmptyList β → NonEmptyList (α × β)
  | ⟨h₁, t₁⟩, ⟨h₂, t₂⟩ => ⟨(h₁, h₂), List.zip t₁ t₂⟩

/-- Generate the non-empty list of non-empty tails of a `NonEmptyList`. -/
def tails : NonEmptyList α → NonEmptyList (NonEmptyList α)
  | nel@⟨_, t⟩ =>
    -- The first element of the tails is always the original list
    let head_tail : NonEmptyList α := nel
    -- The rest are the tails of the tail, mapped via fromList?
    let rest_tails_list : List (NonEmptyList α) :=
      List.filterMap NonEmptyList.fromList? (List.tails t)
    ⟨head_tail, rest_tails_list⟩ -- Construct the NonEmptyList directly

@[simp]
theorem head_tails_eq (s : NonEmptyList α) : (tails s).head = s := by
  cases s; simp [tails] -- Use cases and simp

end NonEmptyList

-- Define instances for Stream
namespace Stream'

instance instFunctorStream : Functor Stream' where
  map := Stream'.map

instance : Extract Stream' where
  extract := Stream'.head

instance : Extend Stream' where
  extend s f := fun n => f (Stream'.drop n s)

instance : Coseq Stream' where
  coseq := Stream'.zip Prod.mk -- Provide Prod.mk

instance : CoseqLeft Stream' where
  coseqLeft s₁ _ := s₁

instance : CoseqRight Stream' where
  coseqRight _ s₂ := s₂

instance : Coapplicative Stream' where

instance : Comonad Stream' where

-- Lawfulness Proofs for Stream'

instance : LawfulFunctor Stream' where
  id_map _ := rfl
  comp_map _ _ _ := rfl
  map_const := rfl

instance : LawfulCoapplicative Stream' where
  coseqLeft_eq _ _ := rfl
  coseqRight_eq _ _ := rfl
  coseq_assoc _ _ _ := rfl
  map_coseq _ _ _ _ := rfl

instance : LawfulComonad Stream' where
  map_eq_extend_extract f s := funext fun n => congrArg f (Stream'.head_drop s n).symm
  extend_extract s := funext (Stream'.head_drop s)
  extract_extend _ _ := rfl
  extend_assoc s f g := by
    ext n
    simp only [extend, Stream'.get, Stream'.drop_drop, Nat.add_comm n]
    rfl

end Stream'

private theorem map_prodAssoc_zip {α β γ : Type u} (as : List α) (bs : List β) (cs : List γ) :
    ((as.zip bs).zip cs).map (Equiv.prodAssoc α β γ) = as.zip (bs.zip cs) := by
  induction as generalizing bs cs with
  | nil => rfl
  | cons a as ih => cases bs <;> cases cs <;> simp [ih]

namespace NonEmptyList
variable {α β γ : Type u}

/-- Mapping twice over a nonempty list composes the payload maps. -/
theorem map_map (g : α → β) (h : β → γ) (nel : NonEmptyList α) :
    map h (map g nel) = map (h ∘ g) nel := by
  cases nel; simp [map, List.map_map]

instance : Functor NonEmptyList where
  map := NonEmptyList.map

instance : Extract NonEmptyList where
  extract := NonEmptyList.headNel -- Use defined head

instance : Extend NonEmptyList where
  extend s f := NonEmptyList.map f (NonEmptyList.tails s) -- Use defined tails

instance : Coseq NonEmptyList where
  coseq := NonEmptyList.zip -- Use defined zip

instance : Coapplicative NonEmptyList where
  -- Uses Functor, Extract, Coseq defined above

instance : Comonad NonEmptyList where
  -- Uses Functor, Extract, and Extend defined above

-- Lawfulness proofs for NonEmptyList

instance : LawfulFunctor NonEmptyList where
  id_map nel := congrArg (mk nel.head) (List.map_id nel.tail)
  comp_map g h nel := (map_map g h nel).symm
  map_const := rfl

instance : LawfulCoapplicative NonEmptyList where
  coseqLeft_eq _ _ := rfl
  coseqRight_eq _ _ := rfl
  coseq_assoc := by
    intro _ _ _ ⟨ha, la⟩ ⟨hb, lb⟩ ⟨hc, lc⟩
    simp only [Functor.map, coseq, zip, NonEmptyList.map, Equiv.prodAssoc_apply]
    exact congrArg (mk _) (map_prodAssoc_zip la lb lc)
  map_coseq f g wa wb := congrArg (mk (f wa.head, g wb.head)) List.zip_map.symm

theorem filterMap_fromList?_tails_map (f : α → β) (l : List α) :
    List.map (fun nel : NonEmptyList α => f nel.head)
      (List.filterMap NonEmptyList.fromList? (List.tails l)) = List.map f l := by
  induction l with
  | nil => rfl
  | cons h t ih => simp [List.tails, fromList?, ih]

theorem filterMap_fromList?_tails_head (l : List α) :
    List.map (fun nel : NonEmptyList α => nel.head)
      (List.filterMap NonEmptyList.fromList? (List.tails l)) = l := by
  simpa using filterMap_fromList?_tails_map id l

theorem filterMap_fromList?_tails_map_list (f : α → β) (l : List α) :
    List.filterMap NonEmptyList.fromList? (List.tails (List.map f l)) =
    List.map (map f) (List.filterMap NonEmptyList.fromList? (List.tails l)) := by
  induction l with
  | nil => rfl
  | cons h t ih => simp [List.tails, fromList?, map, ih]

theorem tails_map (f : α → β) (nel : NonEmptyList α) :
    tails (map f nel) = map (map f) (tails nel) :=
  congrArg (mk (map f nel)) (filterMap_fromList?_tails_map_list f nel.tail)

theorem filterMap_fromList?_tails_tails (l : List α) :
    List.filterMap NonEmptyList.fromList? (List.tails
      (List.filterMap NonEmptyList.fromList? (List.tails l))) =
    List.map tails (List.filterMap NonEmptyList.fromList? (List.tails l)) := by
  induction l with
  | nil => rfl
  | cons h t ih => simp only [List.tails, List.filterMap, fromList?, List.map, tails, ih]

theorem tails_tails (nel : NonEmptyList α) : tails (tails nel) = map tails (tails nel) :=
  congrArg (mk (tails nel)) (filterMap_fromList?_tails_tails nel.tail)

instance : LawfulComonad NonEmptyList where
  map_eq_extend_extract f nel :=
    congrArg (mk (f nel.head)) (filterMap_fromList?_tails_map f nel.tail).symm
  extend_extract nel := congrArg (mk nel.head) (filterMap_fromList?_tails_head nel.tail)
  extract_extend _ _ := rfl
  extend_assoc nel f g := by
    simp only [extend, tails_map, tails_tails, map_map]
    rfl

end NonEmptyList

-- Definition of List.Zipper --

/-- A list with a distinguished element `focus` and the elements to its left and right.
    The list `left` is stored reversed, with the element next to the focus first. -/
structure List.Zipper (α : Type u) where
  /-- Elements to the left of the focus, stored reversed for efficient edits near the focus. -/
  left : List α
  /-- The focused (distinguished) element. -/
  focus : α
  /-- Elements to the right of the focus. -/
  right  : List α

deriving Repr, DecidableEq

-- Define instances for List.Zipper
namespace List.Zipper
variable {α β γ : Type u}

/-- Map a function over the elements of the Zipper. -/
@[simp]
def map (f : α → β) (z : Zipper α) : Zipper β :=
  ⟨ List.map f z.left, f z.focus, List.map f z.right ⟩

/-- Extract the focused element. -/
@[simp]
def extract (z : Zipper α) : α := z.focus

/-- Move the focus one position to the left, if possible. -/
def moveLeft : Zipper α → Option (Zipper α)
  | ⟨[], _, _⟩ => none
  | ⟨l :: ls, f, rs⟩ => some ⟨ls, l, f :: rs⟩

/-- Move the focus one position to the right, if possible. -/
def moveRight : Zipper α → Option (Zipper α)
  | ⟨_, _, []⟩ => none
  | ⟨ls, f, r :: rs⟩ => some ⟨f :: ls, r, rs⟩

/-- Generate all zippers obtained by iterating left moves. -/
def iterateLeft : Zipper α → List (Zipper α)
  | ⟨[], _, _⟩ => []
  | ⟨l :: ls, f, rs⟩ =>
    let z' := ⟨ls, l, f :: rs⟩
    z' :: iterateLeft z'
termination_by z => z.left.length

/-- Generate all zippers obtained by iterating right moves. -/
def iterateRight : Zipper α → List (Zipper α)
  | ⟨_, _, []⟩ => []
  | ⟨ls, f, r :: rs⟩ =>
    let z' := ⟨f :: ls, r, rs⟩
    z' :: iterateRight z'
termination_by z => z.right.length

/-- Duplicate the zipper: create a zipper of zippers, one for each position. -/
@[simp]
def duplicate (z : Zipper α) : Zipper (Zipper α) :=
  ⟨iterateLeft z, z, iterateRight z⟩

theorem map_map (f : α → β) (g : β → γ) (z : Zipper α) :
    map g (map f z) = map (g ∘ f) z := by
  simp

@[deprecated (since := "2026-12-23")] alias map_comp := map_map

/-- Reading the focus of each leftward context recovers the stored left list. -/
theorem iterateLeft_map_extract (ls : List α) (f : α) (rs : List α) :
    List.map Zipper.extract (iterateLeft ⟨ls, f, rs⟩) = ls := by
  induction ls generalizing f rs with
  | nil => simp [iterateLeft]
  | cons l ls' ih => simp [iterateLeft, extract, ih]

/-- Reading the focus of each rightward context recovers the stored right list. -/
theorem iterateRight_map_extract (ls : List α) (f : α) (rs : List α) :
    List.map Zipper.extract (iterateRight ⟨ls, f, rs⟩) = rs := by
  induction rs generalizing ls f with
  | nil => simp [iterateRight]
  | cons r rs' ih => simp [iterateRight, extract, ih]

theorem iterateLeft_map (f : α → β) (ls : List α) (c : α) (rs : List α) :
    iterateLeft (map f ⟨ls, c, rs⟩) = List.map (map f) (iterateLeft ⟨ls, c, rs⟩) := by
  induction ls generalizing c rs with
  | nil => simp [iterateLeft]
  | cons l ls' ih => simpa [iterateLeft] using ih l (c :: rs)

theorem iterateRight_map (f : α → β) (ls : List α) (c : α) (rs : List α) :
    iterateRight (map f ⟨ls, c, rs⟩) = List.map (map f) (iterateRight ⟨ls, c, rs⟩) := by
  induction rs generalizing ls c with
  | nil => simp [iterateRight]
  | cons r rs' ih => simpa [iterateRight] using ih (c :: ls) r

theorem duplicate_map (f : α → β) (l : List α) (c : α) (r : List α) :
    duplicate (map f ⟨l, c, r⟩) = map (map f) (duplicate ⟨l, c, r⟩) := by
  simp only [duplicate, map]
  congr 1
  · exact iterateLeft_map f l c r
  · exact iterateRight_map f l c r

theorem iterateLeft_duplicate (ls : List α) (c : α) (rs : List α) :
    iterateLeft ⟨iterateLeft ⟨ls, c, rs⟩, ⟨ls, c, rs⟩, iterateRight ⟨ls, c, rs⟩⟩ =
    List.map duplicate (iterateLeft ⟨ls, c, rs⟩) := by
  induction ls generalizing c rs with
  | nil => simp [iterateLeft]
  | cons l ls' ih => simpa [iterateLeft, iterateRight] using ih l (c :: rs)

theorem iterateRight_duplicate (ls : List α) (c : α) (rs : List α) :
    iterateRight ⟨iterateLeft ⟨ls, c, rs⟩, ⟨ls, c, rs⟩, iterateRight ⟨ls, c, rs⟩⟩ =
    List.map duplicate (iterateRight ⟨ls, c, rs⟩) := by
  induction rs generalizing ls c with
  | nil => simp [iterateRight]
  | cons r rs' ih => simpa [iterateLeft, iterateRight] using ih (c :: ls) r

theorem duplicate_duplicate (l : List α) (c : α) (r : List α) :
    duplicate (duplicate ⟨l, c, r⟩) = map duplicate (duplicate ⟨l, c, r⟩) := by
  simp only [duplicate, map]
  congr 1
  · exact iterateLeft_duplicate l c r
  · exact iterateRight_duplicate l c r

/-- Mapping a zipper maps every context in its duplication. -/
theorem duplicate_map' (f : α → β) (z : Zipper α) :
    duplicate (map f z) = map (map f) (duplicate z) :=
  duplicate_map f z.left z.focus z.right

/-- Duplicating contexts twice agrees with duplicating each individual context. -/
theorem duplicate_duplicate' (z : Zipper α) :
    duplicate (duplicate z) = map duplicate (duplicate z) :=
  duplicate_duplicate z.left z.focus z.right

/-- Pair two zippers element-wise, truncating to the shorter side. -/
def coseq (za : Zipper α) (zb : Zipper β) : Zipper (α × β) :=
  ⟨List.zip za.left zb.left, (za.focus, zb.focus), List.zip za.right zb.right⟩

-- Instances (referencing the definitions above)

instance : Functor Zipper where
  map := map

instance : Extract Zipper where
  extract := extract

instance : Extend Zipper where
  extend z f := map f (duplicate z)

instance : Coapplicative Zipper where
  coseq := coseq

instance : Comonad Zipper where
  -- Uses Functor, Extract, and Extend defined above

-- Lawfulness proofs for List.Zipper

instance : LawfulFunctor Zipper where
  id_map := by intro _ ⟨l, f, r⟩; simp [Functor.map, map]
  comp_map := by intro _ _ _ g h ⟨l, f, r⟩; simp [Functor.map, map, List.map_map]
  map_const := rfl

instance : LawfulCoapplicative Zipper where
  coseqLeft_eq _ _ := rfl
  coseqRight_eq _ _ := rfl
  coseq_assoc := by
    intro _ _ _ ⟨la, fa, ra⟩ ⟨lb, fb, rb⟩ ⟨lc, fc, rc⟩
    simp only [Functor.map, Coseq.coseq, coseq, map, Equiv.prodAssoc_apply]
    congr 1 <;> apply map_prodAssoc_zip
  map_coseq := by
    intro _ _ _ _ f g ⟨la, fa, ra⟩ ⟨lb, fb, rb⟩
    simp only [Functor.map, Coseq.coseq, coseq, map, List.zip_map]
    rfl

instance : LawfulComonad Zipper where
  map_eq_extend_extract := by
    intro _ _ f ⟨l, c, r⟩
    simp [Functor.map, Extend.extend, Extract.extract, ← List.map_map, iterateLeft_map_extract,
      iterateRight_map_extract]
  extend_extract := by
    intro _ ⟨l, c, r⟩
    simp [Extend.extend, Extract.extract, iterateLeft_map_extract, iterateRight_map_extract]
  extract_extend _ _ := rfl
  extend_assoc z f g := by
    simp only [Extend.extend, duplicate_map', duplicate_duplicate', map_map]
    rfl

end List.Zipper

/-! ## Comonad Transformers -/

-- Declare universes such that the arguments to w fit its expected input type
universe u₁ u₂ v₂

/-- The Environment Comonad Transformer `EnvT`.
    Adds a static environment `e` to a base comonad `w`. -/
-- Here, `a` must fit into w's input universe `u₂`.
structure EnvT (e : Type u₁) (w : Type u₂ → Type v₂) (a : Type u₂) where
  /-- The value in the base comonad `w`. The environment is stored separately in `env`. -/
  runEnvT : w a
  /-- The environment value. Stored alongside, but conceptually outside the base comonad `w`. -/
  env : e

namespace EnvT

variable {e : Type u₁} {w : Type u₂ → Type v₂}

-- Functor instance
instance instFunctor [Functor w] : Functor (EnvT e w) where
  map f envt := { runEnvT := Functor.map f envt.runEnvT, env := envt.env }

-- Extract instance
instance instExtract [Extract w] : Extract (EnvT e w) where
  extract envt := Extract.extract envt.runEnvT

-- Extend instance
instance instExtend [Extend w] : Extend (EnvT e w) where
  extend envt k := {
    runEnvT := Extend.extend envt.runEnvT (fun w'a => k { runEnvT := w'a, env := envt.env })
    env := envt.env
  }

-- Duplicate definition (derived from extend)
-- def duplicate [Extend w] {a : Type u₂} (envt : EnvT e w a) : EnvT e w (EnvT e w a) :=
--   extend envt id

-- Coseq instance (Requires Coseq w)
-- The chosen pairing retains the left environment.
instance instCoseq [Coseq w] : Coseq (EnvT e w) where
  coseq envt_a envt_b := { runEnvT := Coseq.coseq envt_a.runEnvT envt_b.runEnvT, env := envt_a.env }

-- Coapplicative instance
instance instCoapplicative [Coapplicative w] : Coapplicative (EnvT e w) where
  -- Uses instFunctor, instExtract, instCoseq defined above
  -- coseqLeft and coseqRight use default implementations

-- Comonad instance
instance instComonad [Comonad w] : Comonad (EnvT e w) where
  -- Uses the functor, extraction, and extension instances above.
  -- map uses default implementation: extend envt (fun wa => f (extract wa))

-- Lawfulness proofs, derived from the base comonad `w`

instance instLawfulFunctor [Functor w] [LawfulFunctor w] : LawfulFunctor (EnvT e w) where
  id_map wa := congrArg (mk · wa.env) (id_map wa.runEnvT)
  comp_map g h wa := congrArg (mk · wa.env) (comp_map g h wa.runEnvT)
  map_const := rfl

instance instLawfulCoapplicative [Coapplicative w] [LawfulCoapplicative w] :
    LawfulCoapplicative (EnvT e w) where
  -- Requires LawfulFunctor w
  coseqLeft_eq _ _ := rfl
  coseqRight_eq _ _ := rfl
  coseq_assoc wa wb wc :=
    congrArg (mk · wa.env) (coseq_assoc wa.runEnvT wb.runEnvT wc.runEnvT)
  map_coseq f g wa wb := congrArg (mk · wa.env) (map_coseq f g wa.runEnvT wb.runEnvT)

instance instLawfulComonad [Comonad w] [LawfulComonad w] : LawfulComonad (EnvT e w) where
  map_eq_extend_extract f wa := congrArg (mk · wa.env) (map_eq_extend_extract f wa.runEnvT)
  extend_extract wa := congrArg (mk · wa.env) (extend_extract wa.runEnvT)
  extract_extend wa _ := extract_extend wa.runEnvT _
  extend_assoc wa _ _ := congrArg (mk · wa.env) (extend_assoc wa.runEnvT _ _)

end EnvT

/-- The Store Comonad Transformer `StoreT`.
    Adds a positional state `s` to a base comonad `w`, where `w` contains a function
    that depends on the state `s` to produce the value `a`. -/
-- Here, `s → a` must fit into w's input universe `u₂`. This requires both `s`
-- and `a` to be in `u₂`.
structure StoreT (s : Type u₂) (w : Type u₂ → Type v₂) (a : Type u₂) where
  /-- The underlying comonadic value, which contains the function to produce `a` from `s`. -/
  runStoreT : w (s → a)
  /-- The current state or position. -/
  pos : s

namespace StoreT

variable {s : Type u₂} {w : Type u₂ → Type v₂}

-- Functor instance
instance instFunctor [Functor w] : Functor (StoreT s w) where
  map f storet := { runStoreT := Functor.map (fun g => f ∘ g) storet.runStoreT, pos := storet.pos }

-- Extract instance
instance instExtract [Extract w] : Extract (StoreT s w) where
  extract storet := Extract.extract storet.runStoreT storet.pos

-- Extend instance
instance instExtend [Extend w] : Extend (StoreT s w) where
  extend storet k := {
    runStoreT := Extend.extend storet.runStoreT (fun w'sa s' => k { runStoreT := w'sa, pos := s' })
    pos := storet.pos
  }

-- Duplicate definition (derived from extend)
-- def duplicate [Comonad w] {a : Type u₂} (storet : StoreT s w a) : StoreT s w (StoreT s w a) :=
--   extend storet id

-- Pairing requires only mapping and a chosen pairing of the base functor.
instance instCoseq [Functor w] [Coseq w] : Coseq (StoreT s w) where
  coseq storet_a storet_b :=
    let run_ab := Coseq.coseq storet_a.runStoreT storet_b.runStoreT -- w ((s → a) × (s → b))
    let run_prod_s := Functor.map (fun (f, g) s' => (f s', g s')) run_ab -- w (s → a × b)
    { runStoreT := run_prod_s, pos := storet_a.pos }
    -- The chosen pairing retains the left position.

-- Coapplicative instance
instance instCoapplicative [Coapplicative w] : Coapplicative (StoreT s w) where
  -- Uses instFunctor, instExtract, instCoseq defined above

-- Comonad instance
instance instComonad [Comonad w] : Comonad (StoreT s w) where
  -- Uses the functor, extraction, and extension instances above.

-- Lawfulness proofs, derived from the base comonad `w`

instance instLawfulFunctor [Functor w] [LawfulFunctor w] : LawfulFunctor (StoreT s w) where
  id_map wa := congrArg (mk · wa.pos) (id_map wa.runStoreT)
  comp_map g h wa := congrArg (mk · wa.pos) (comp_map (g ∘ ·) (h ∘ ·) wa.runStoreT)
  map_const := rfl

instance instLawfulCoapplicative [Coapplicative w] [LawfulCoapplicative w] :
    LawfulCoapplicative (StoreT s w) where
  coseqLeft_eq _ _ := rfl
  coseqRight_eq _ _ := rfl
  coseq_assoc := by
    intro α β γ ⟨ra, pa⟩ ⟨rb, pb⟩ ⟨rc, pc⟩
    simp only [Functor.map, Coseq.coseq]
    have hLeft := map_coseq (fun (x : (s → α) × (s → β)) s' => (x.1 s', x.2 s')) id
      (Coseq.coseq ra rb) rc
    have hRight := map_coseq id (fun (x : (s → β) × (s → γ)) s' => (x.1 s', x.2 s'))
      ra (Coseq.coseq rb rc)
    rw [id_map] at hLeft hRight
    rw [← hLeft, ← hRight, ← coseq_assoc ra rb rc]
    simp only [← comp_map]
    rfl
  map_coseq := by
    intro α β α' β' f g ⟨ra, pa⟩ ⟨rb, pb⟩
    simp only [Functor.map, Coseq.coseq]
    rw [← map_coseq (fun h : s → α => f ∘ h) (fun h : s → β => g ∘ h) ra rb]
    simp only [← comp_map]
    rfl

instance instLawfulComonad [Comonad w] [LawfulComonad w] : LawfulComonad (StoreT s w) where
  map_eq_extend_extract f wa :=
    congrArg (mk · wa.pos) (map_eq_extend_extract (f ∘ ·) wa.runStoreT)
  extend_extract wa := congrArg (mk · wa.pos) (extend_extract wa.runStoreT)
  extract_extend wa _ := congrFun (extract_extend wa.runStoreT _) wa.pos
  extend_assoc wa _ _ := congrArg (mk · wa.pos) (extend_assoc wa.runStoreT _ _)

end StoreT

/-! ## Day convolution -/

universe u₃

/--
Raw Day-convolution data for two endofunctors.

This carrier retains the existential witness types and does not quotient by the
coend relation. It is not Mathlib's categorical Day convolution; no
`LawfulComonad` instance is supplied for this representation.

The endofunctor restriction is intentional: the comonadic `extend` for Day
uses `extend` on the component functors, producing values in `f (f α)` and
`g (g β)`. Those must again be valid input types for `f` and `g`.
-/
structure Day (f : Type u₁ → Type u₁) (g : Type u₂ → Type u₂) (a : Type u₃) where
  /-- The underlying type for the first functor component. -/
  {α : Type u₁}
  /-- The underlying type for the second functor component. -/
  {β : Type u₂}
  /-- The function combining elements from the underlying types. -/
  map' : α → β → a
  /-- The value from the first functor. -/
  fa : f α
  /-- The value from the second functor. -/
  gb : g β

namespace Day

variable {f : Type u₁ → Type u₁} {g : Type u₂ → Type u₂}

instance instFunctor : Functor (Day f g) where
  map {a b : Type u₃} (k : a → b) (day : Day f g a) : Day f g b :=
    ⟨fun (x : day.α) (y : day.β) => k (day.map' x y), day.fa, day.gb⟩

@[simp]
theorem map_mk {α : Type u₁} {β : Type u₂} {a b : Type u₃}
    (k : a → b) (map' : α → β → a) (fa : f α) (gb : g β) :
  k <$> (⟨map', fa, gb⟩ : Day f g a) = ⟨fun x y => k (map' x y), fa, gb⟩ := rfl

/-- Extract the focused value from a Day convolution. -/
def extract [Extract f] [Extract g] {a : Type u₃} (day : Day f g a) : a :=
  day.map' (Extract.extract day.fa) (Extract.extract day.gb)

/-- Extend over a Day convolution by extending both component comonads. -/
def extend [Comonad f] [Comonad g] {a b : Type u₃}
    (day : Day f g a) (k : Day f g a → b) : Day f g b :=
  ⟨fun fa gb => k ⟨day.map', fa, gb⟩, Extend.extend day.fa id, Extend.extend day.gb id⟩

/-- Duplicate a Day convolution. -/
def duplicate [Comonad f] [Comonad g] {a : Type u₃} (day : Day f g a) :
    Day f g (Day f g a) :=
  ⟨fun fa gb => ⟨day.map', fa, gb⟩, Extend.extend day.fa id, Extend.extend day.gb id⟩

/-- Pair two Day convolutions componentwise. -/
def coseq [Coseq f] [Coseq g] {a b : Type u₃} (day_a : Day f g a)
    (day_b : Day f g b) : Day f g (a × b) :=
  let map_c := fun (x : day_a.α × day_b.α) (y : day_a.β × day_b.β) =>
    (day_a.map' x.1 y.1, day_b.map' x.2 y.2)
  ⟨map_c, Coseq.coseq day_a.fa day_b.fa, Coseq.coseq day_a.gb day_b.gb⟩

instance instCoseq [Coseq f] [Coseq g] : Coseq (Day f g) where
  coseq := coseq

instance [Coapplicative f] [Coapplicative g] : Coapplicative (Day f g) where
  extract := extract

instance [Comonad f] [Comonad g] : Comonad (Day f g) where
  extract := extract
  extend := extend

end Day
