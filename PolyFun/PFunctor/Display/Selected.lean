/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import PolyFun.PFunctor.Display.Free
public import PolyFun.PFunctor.Display.Marks
public import PolyFun.PFunctor.Free.Cursor
public import PolyFun.PFunctor.Free.Path.Execution
public import ToCslib.Data.PFunctor.Free.Basic
public import ToCslib.Logic.Equiv.PLiftEq

/-!
# Selected trees: a family of runs of one program

A display `S` over `P` gives, at each position, a type of configurations and the directions each
configuration marks. Evaluating it down a program `t` gives a tree of runs of `t`: a
configuration at each node that is reached, and a subtree below each mark. This is the selected
tree `PFunctor.Display.Selected S F t`, with a value of `F x` at each leaf that returns `x`. It
is `PFunctor.FreeM.Displayed` at the algebra `PFunctor.Display.toDisplayedAlgebra`, so it has the
induction, the maps and the substitution of displayed programs.

Each leaf of a selected tree follows a path of the program
(`PFunctor.Display.Selected.Leaf.path`). The forms of position in a program are the selected
trees of the named displays:

* one mark at every node is a path (`PFunctor.Display.Selected.pathEquiv`);
* at most one mark at every node is a cursor (`PFunctor.Display.Selected.cursorEquiv`);
* every direction marked is a value for every path (`PFunctor.Display.Selected.allEquiv`).

Two programs in sequence put the selected trees of the second at the leaves of the first. This
holds for `FreeM.bind` (`PFunctor.Display.Selected.bindEquiv`) and for the dependent
`FreeM.append`, whose second program reads the path of the first
(`PFunctor.Display.Selected.appendEquiv`).

## Main definitions

* `PFunctor.Display.Selected`: the selected tree of a display over a program.
* `PFunctor.Display.Selected.Leaf`, `PFunctor.Display.Selected.Leaf.path`,
  `PFunctor.Display.Selected.Leaf.value`: the leaves of a selected tree, the path of the program
  each follows, and the value it holds.
* `PFunctor.Display.Selected.pathSigmaEquiv`, `PFunctor.Display.Selected.pathEquiv`,
  `PFunctor.Display.Selected.cursorEquiv`, `PFunctor.Display.Selected.allEquiv`: the selected
  trees of `single`, `atMostOne` and `all`.
* `PFunctor.Display.Selected.mapEquiv`, `PFunctor.Display.Selected.bindEquiv`,
  `PFunctor.Display.Selected.appendEquiv`: the selected trees of `FreeM.map`, `FreeM.bind` and
  `FreeM.append`.
* `PFunctor.Display.Selected.Leaf.bindEquiv`: a leaf of a selected tree of `t.bind g` is a leaf
  over `t` together with a leaf of the tree it holds.
* `PFunctor.Display.Selected.Leaf.sampleEquiv`: below a node with a list of `n` directions, the
  leaves are indexed by `Fin n`.

## Main statements

* `PFunctor.Display.Selected.path_eq_fst_pathSigmaEquiv`: a selected tree with one mark at every
  node has the path of `pathSigmaEquiv` at each of its leaves.
* `PFunctor.Display.Selected.bindEquiv_symm_apply`: the inverse of `bindEquiv` is
  `PFunctor.Display.bind`.
* `PFunctor.Display.Selected.Leaf.output_path_bindEquiv`: the output at a leaf of a selected tree
  of `t.bind g` is the output at its second part.

## Implementation notes

`Selected` is a reducible abbreviation. At a node, a selected tree is a pair of a configuration
and a function on marks, and at a leaf it is a `ULift` of the leaf value, as
`PFunctor.Display.toDisplayedAlgebra` computes.

A family over the paths of `t` is a family over the outputs of `FreeM.withPath t`. The statement
for `FreeM.append` uses this, and takes no second form of the leaf family.
-/

@[expose] public section

universe uA uB uC uD uF uG v v' w

namespace PFunctor

namespace Display

variable {P : PFunctor.{uA, uB}} {α : Type v}

/-- The selected tree of the display `S` over the program `t`: a configuration at each node that
is reached, a subtree below each mark, and a value of `F x` at each leaf that returns `x`. -/
abbrev Selected (S : Display.{uA, uB, uC, uD} P) (F : α → Type uF) (t : FreeM P α) :
    Type (max uC uB uD uF) :=
  FreeM.Displayed (S.toDisplayedAlgebra F) t

namespace Selected

/-! ## Leaves and their paths -/

section Leaf

variable (S : Display.{uA, uB, uC, uD} P) (F : α → Type uF)

/-- The leaves of a selected tree: at each node, a direction and one of its marks. -/
def Leaf : (t : FreeM P α) → Selected S F t → Type (max uB uD)
  | .pure _, _ => PUnit
  | .liftBind a rest, ⟨c, k⟩ => Σ b : P.B a, Σ d : S.direction a c b, Leaf (rest b) (k b d)

/-- The path of the program that a leaf follows. -/
def Leaf.path : (t : FreeM P α) → (s : Selected S F t) → Leaf S F t s → FreeM.Path t
  | .pure _, _, _ => ⟨⟩
  | .liftBind _ rest, ⟨_, k⟩, ⟨b, d, l⟩ => ⟨b, Leaf.path (rest b) (k b d) l⟩

/-- The value at a leaf, over the output of its path. -/
def Leaf.value : (t : FreeM P α) → (s : Selected S F t) → (l : Leaf S F t s) →
    F (FreeM.output t (Leaf.path S F t s l))
  | .pure _, s, _ => ULift.down s
  | .liftBind _ rest, ⟨_, k⟩, ⟨b, d, l⟩ => Leaf.value (rest b) (k b d) l

end Leaf

/-! ## One mark at every node: a path -/

/-- A selected tree with one mark at every node is a path with a value at its end. -/
def pathSigmaEquiv (F : α → Type uF) : (t : FreeM P α) →
    Selected (single P) F t ≃ Σ p : FreeM.Path t, F (FreeM.output t p)
  | .pure x =>
    _root_.Equiv.ulift.trans (_root_.Equiv.uniqueSigma fun _ : PUnit.{uB + 1} => F x).symm
  | .liftBind a rest =>
    show (Σ c : P.B a, (b : P.B a) → PLift (b = c) → Selected (single P) F (rest b)) ≃
        Σ p : (Σ b : P.B a, FreeM.Path (rest b)), F (FreeM.output (rest p.1) p.2) from
    (_root_.Equiv.sigmaCongrRight fun c =>
      (_root_.Equiv.piPLiftEqEquiv c _).trans (pathSigmaEquiv F (rest c))).trans
      (_root_.Equiv.sigmaAssoc fun c (p : FreeM.Path (rest c)) =>
        F (FreeM.output (rest c) p)).symm

/-- With no value at the leaves, a selected tree with one mark at every node is a path. -/
def pathEquiv (t : FreeM P α) :
    Selected (single P) (fun _ : α => PUnit.{1}) t ≃ FreeM.Path t :=
  (pathSigmaEquiv _ t).trans (_root_.Equiv.sigmaUnique _ _)

/-- Each leaf of a selected tree with one mark at every node follows the path of the tree. -/
theorem path_eq_fst_pathSigmaEquiv (F : α → Type uF) : (t : FreeM P α) →
    (s : Selected (single P) F t) → (l : Leaf (single P) F t s) →
    Leaf.path (single P) F t s l = (pathSigmaEquiv F t s).1
  | .pure _, _, _ => rfl
  | .liftBind _ rest, ⟨b, k⟩, ⟨_, ⟨rfl⟩, l⟩ =>
    congrArg (Sigma.mk b) (path_eq_fst_pathSigmaEquiv F (rest b) (k b ⟨rfl⟩) l)

/-! ## At most one mark at every node: a cursor -/

/-- A selected tree with at most one mark at every node is a cursor. -/
def cursorEquiv : (t : FreeM P α) →
    Selected (atMostOne P) (fun _ : α => PUnit.{1}) t ≃ FreeM.Cursor t
  | .pure x => _root_.Equiv.ulift.trans (FreeM.Cursor.pureEquiv x).symm
  | .liftBind a rest =>
    (show (Σ c : Option (P.B a), (b : P.B a) → PLift (c = some b) →
        Selected (atMostOne P) (fun _ : α => PUnit.{1}) (rest b)) ≃ _ from
      _root_.Equiv.sigmaOptionPiPLiftEquiv _).trans
      ((_root_.Equiv.optionCongr
        (_root_.Equiv.sigmaCongrRight fun b => cursorEquiv (rest b))).trans
        (FreeM.Cursor.liftBindEquiv a rest).symm)

/-! ## Every direction marked: a value for every path -/

/-- A selected tree with every direction marked is a value for every path. -/
def allEquiv (F : α → Type uF) : (t : FreeM P α) →
    Selected (all P) F t ≃ ((p : FreeM.Path t) → F (FreeM.output t p))
  | .pure x => _root_.Equiv.ulift.trans (_root_.Equiv.punitArrowEquiv (F x)).symm
  | .liftBind a rest =>
    show (Σ _ : PUnit.{1}, (b : P.B a) → PUnit.{1} → Selected (all P) F (rest b)) ≃
        ((p : Σ b : P.B a, FreeM.Path (rest b)) → F (FreeM.output (rest p.1) p.2)) from
    (_root_.Equiv.uniqueSigma _).trans
      ((_root_.Equiv.piCongrRight fun b =>
        (_root_.Equiv.punitArrowEquiv _).trans (allEquiv F (rest b))).trans
        (_root_.Equiv.piCurry fun b (p : FreeM.Path (rest b)) =>
          F (FreeM.output (rest b) p)).symm)

/-! ## Programs in sequence -/

section Sequence

variable (S : Display.{uA, uB, uC, uD} P) {β : Type v'} (G : β → Type uG)

/-- A selected tree of `t.map f` is a selected tree of `t` with the leaf family read through
`f`. -/
def mapEquiv (f : α → β) : (t : FreeM P α) →
    Selected S G (FreeM.map f t) ≃ Selected S (fun x => G (f x)) t
  | .pure _ => _root_.Equiv.refl _
  | .liftBind a rest =>
    show (Σ c : S.position a, (b : P.B a) → S.direction a c b →
        Selected S G (FreeM.map f (rest b))) ≃
      (Σ c : S.position a, (b : P.B a) → S.direction a c b →
        Selected S (fun x => G (f x)) (rest b)) from
    _root_.Equiv.sigmaCongrRight fun _ => _root_.Equiv.piCongrRight fun b =>
      _root_.Equiv.piCongrRight fun _ => mapEquiv f (rest b)

/-- A selected tree of `t.bind g` is a selected tree of `t` whose leaves hold selected trees of
the continuations. -/
def bindEquiv (g : α → FreeM P β) : (t : FreeM P α) →
    Selected S G (t.bind g) ≃ Selected S (fun x => Selected S G (g x)) t
  | .pure _ => _root_.Equiv.ulift.symm
  | .liftBind a rest =>
    show (Σ c : S.position a, (b : P.B a) → S.direction a c b →
        Selected S G ((rest b).bind g)) ≃
      (Σ c : S.position a, (b : P.B a) → S.direction a c b →
        Selected S (fun x => Selected S G (g x)) (rest b)) from
    _root_.Equiv.sigmaCongrRight fun _ => _root_.Equiv.piCongrRight fun b =>
      _root_.Equiv.piCongrRight fun _ => bindEquiv g (rest b)

/-- The inverse of `bindEquiv` is the substitution `Display.bind`. -/
theorem bindEquiv_symm_apply (g : α → FreeM P β) : (t : FreeM P α) →
    (s : Selected S (fun x => Selected S G (g x)) t) →
    (bindEquiv S G g t).symm s = S.bind t s g fun _ d => d
  | .pure _, _ => rfl
  | .liftBind _ rest, ⟨c, k⟩ =>
    congrArg (Sigma.mk c) (funext fun b => funext fun d =>
      bindEquiv_symm_apply g (rest b) (k b d))

/-- A leaf of a selected tree of `t.bind g` is a leaf over `t` together with a leaf of the
selected tree that it holds. -/
def Leaf.bindEquiv (g : α → FreeM P β) : (t : FreeM P α) → (s : Selected S G (t.bind g)) →
    Leaf S G (t.bind g) s ≃
      Σ l : Leaf S (fun x => Selected S G (g x)) t (Selected.bindEquiv S G g t s),
        Leaf S G (g (FreeM.output t (Leaf.path S _ t _ l))) (Leaf.value S _ t _ l)
  | .pure x, s =>
    (_root_.Equiv.uniqueSigma fun _ : PUnit.{max uB uD + 1} => Leaf S G (g x) s).symm
  | .liftBind a rest, ⟨c, k⟩ =>
    show (Σ b : P.B a, Σ d : S.direction a c b, Leaf S G ((rest b).bind g) (k b d)) ≃
      Σ l : (Σ b : P.B a, Σ d : S.direction a c b,
          Leaf S (fun x => Selected S G (g x)) (rest b)
            (Selected.bindEquiv S G g (rest b) (k b d))),
        Leaf S G (g (FreeM.output (rest l.1) (Leaf.path S _ (rest l.1) _ l.2.2)))
          (Leaf.value S _ (rest l.1) _ l.2.2) from
    (_root_.Equiv.sigmaCongrRight fun b => _root_.Equiv.sigmaCongrRight fun d =>
      Leaf.bindEquiv g (rest b) (k b d)).trans
      ⟨fun x => ⟨⟨x.1, x.2.1, x.2.2.1⟩, x.2.2.2⟩, fun y => ⟨y.1.1, y.1.2.1, y.1.2.2, y.2⟩,
        fun _ => rfl, fun _ => rfl⟩

/-- The output at a leaf of a selected tree of `t.bind g` is the output at its second part. -/
theorem Leaf.output_path_bindEquiv (g : α → FreeM P β) : (t : FreeM P α) →
    (s : Selected S G (t.bind g)) → (l : Leaf S G (t.bind g) s) →
    FreeM.output (t.bind g) (Leaf.path S G (t.bind g) s l) =
      FreeM.output _ (Leaf.path S G _ _ (Leaf.bindEquiv S G g t s l).2)
  | .pure _, _, _ => by rfl
  | .liftBind a rest, ⟨c, k⟩, ⟨b, d, l⟩ => by
    have h : Leaf.bindEquiv S G g (.liftBind a rest) ⟨c, k⟩ ⟨b, d, l⟩ =
        ⟨⟨b, d, (Leaf.bindEquiv S G g (rest b) (k b d) l).1⟩,
          (Leaf.bindEquiv S G g (rest b) (k b d) l).2⟩ := by rfl
    rw [h]
    exact Leaf.output_path_bindEquiv g (rest b) (k b d) l

/-- A selected tree of `FreeM.append s₁ s₂` is a selected tree of `s₁` whose leaves hold selected
trees of `s₂` at the path of the leaf. The family over the paths of `s₁` is a family over the
outputs of `FreeM.withPath s₁`. -/
def appendEquiv : (s₁ : FreeM P α) → (s₂ : FreeM.Path s₁ → FreeM P β) →
    Selected S G (FreeM.append s₁ s₂) ≃
      Selected S (fun p : FreeM.Path s₁ => Selected S G (s₂ p)) (FreeM.withPath s₁)
  | .pure _, _ => _root_.Equiv.ulift.symm
  | .liftBind a rest, s₂ =>
    show (Σ c : S.position a, (b : P.B a) → S.direction a c b →
        Selected S G (FreeM.append (rest b) fun p => s₂ ⟨b, p⟩)) ≃
      (Σ c : S.position a, (b : P.B a) → S.direction a c b →
        Selected S (fun p : FreeM.Path (FreeM.liftBind a rest) => Selected S G (s₂ p))
          (FreeM.map (fun p : FreeM.Path (rest b) =>
            (⟨b, p⟩ : FreeM.Path (FreeM.liftBind a rest))) (FreeM.withPath (rest b)))) from
    _root_.Equiv.sigmaCongrRight fun _ => _root_.Equiv.piCongrRight fun b =>
      _root_.Equiv.piCongrRight fun _ =>
        (appendEquiv (rest b) fun p => s₂ ⟨b, p⟩).trans
          (mapEquiv S (fun p : FreeM.Path (FreeM.liftBind a rest) => Selected S G (s₂ p))
            (fun p : FreeM.Path (rest b) => (⟨b, p⟩ : FreeM.Path (FreeM.liftBind a rest)))
            (FreeM.withPath (rest b))).symm

end Sequence

/-! ## A list of directions with repetition -/

/-- Below a node with a list of `n` directions, the leaves are indexed by `Fin n` and a leaf of
the subtree at that index. A direction that occurs twice in the list has two subtrees. -/
def Leaf.sampleEquiv (F : α → Type uF) (a : P.A) (rest : P.B a → FreeM P α) (n : ℕ)
    (f : Fin n → P.B a)
    (k : (b : P.B a) → {i : Fin n // f i = b} → Selected (sample P) F (rest b)) :
    Leaf (sample P) F (FreeM.liftBind a rest) ⟨⟨n, f⟩, k⟩ ≃
      Σ i : Fin n, Leaf (sample P) F (rest (f i)) (k (f i) ⟨i, rfl⟩) where
  toFun := fun ⟨_, ⟨i, h⟩, l⟩ => ⟨i, by subst h; exact l⟩
  invFun := fun ⟨i, l⟩ => ⟨f i, ⟨i, rfl⟩, l⟩
  left_inv := by rintro ⟨_, ⟨_, rfl⟩, _⟩; rfl
  right_inv _ := rfl

end Selected

end Display

end PFunctor
