# PolyFun for functional programmers

This page is for a reader who knows effect systems from Haskell: free and freer monads,
interpreters, and effect signatures that are summed. It names the PolyFun definition
behind each practice and shows where the
[Parliament case study](../../Examples/Parliament/README.md) uses it. Parliament is a
terminal program that keeps the minutes of a meeting, so each row below is code that
runs.

## The dictionary

A polynomial functor `P` is an effect signature. A position `a : P.A` is an operation
with its arguments, and the direction type `P.B a` is the type of its answer.
`PFunctor.FreeM P α` is the freer monad over that signature
([KI15](../../REFERENCES.md#ki15--kiselyov-and-ishii-freer-monads-more-extensible-effects)). A
`PFunctor.Handler m P` answers each operation in a monad `m`, and `FreeM.liftM` runs a
program through it.

| Practice | In PolyFun | In Parliament |
|---|---|---|
| A program over an effect signature | `PFunctor`, `PFunctor.FreeM`, `FreeM.lift` | `RuleSig` has two operations, and a rule of order is a `RuleProgram` ([Rulebook](../../Examples/Parliament/Rulebook.lean)) |
| One program, several interpreters | `PFunctor.Handler`, `FreeM.liftM` | `strict` reads a rule program into `Except`. `lenient policy` reads the same program and records the rules that it breaches ([Policy](../../Examples/Parliament/Policy.lean)) |
| An interpreter back into programs | A handler whose monad is `FreeM Q` | `inForce` rewrites a rule program for an assembly that does not apply every rule |
| Signatures as a sum, with a handler for each ([Swi08](../../REFERENCES.md#swi08--swierstra-data-types-à-la-carte)) | `P + Q`, `Handler.sum` and its `+`, `Lens.inl`, `Lens.inr`, `FreeM.mapLens`, `Handler.comapLens` | `Effects` is `ConsoleSig + ClockSig + StoreSig config`, and each backend is a sum of three handlers ([Effects](../../Examples/Parliament/App/Effects.lean)) |
| A mock interpreter for tests | A handler into `StateM σ` | `memoryHandler` scripts the operator and injects storage failures ([Memory](../../Examples/Parliament/App/Memory.lean)) |
| An interpreter that logs | `Handler.withTraceAppend`, `Handler.mapTarget`, `WriterT.eraseHom` | `loggedHandler`, and `forget_logged_run` erases its log ([Handlers](../../Examples/Parliament/Walkthrough/Handlers.lean)) |
| A specification as an algebra of the signature | `OpSpec`, `FreeM.wpFold` | `inOrder` says when a rule program is in order, with no interpreter run |
| A state machine at the edge of the program | `DynSystem.DynComputation`, `runChunk`, `runIO` | `application` exposes one effect at a time, and `machineStep_safe` holds for every answer ([Machine](../../Examples/Parliament/App/Machine.lean)) |
| An indexed monad for a protocol | `IPFunctor`, `IFreeM` | `Script` is a program whose type follows the state of the assembly ([Interaction](../../Examples/Parliament/Interaction.lean)) |
| Evidence kept with the value that it is about | A structure with proof fields | `EnabledInput` carries the proof that the rules accept an input, and `Journal` carries the proof that its history replays |

## Three things the example relies on

**The rules are data.** A rule of order is a free program, so the example reads it in
more than one way. The strict reading rejects at the first breach. The lenient reading
records the breach and goes on, which is how a meeting that departed from the rules is
still recorded. The specification `inOrder` folds the same program into a proposition,
and `wpFold_inOrder_iff` proves that the fold holds at a postcondition exactly when the
strict reading returns a result that satisfies it.

**A record survives a rejection only below `ExceptT`.** `lenient` runs in
`ExceptT Rejection (StateM (List RuleCode))`. The list is under the exception, so the
breaches recorded before a rejection are still there. `Handler.withTraceAppend` puts its
writer above the handler's monad. With a handler into `Except`, that log is lost when
the handler throws.

**A dry run needs no mock.** The rules are pure, and the effects are at the edge. Asking
whether a line would be accepted is the same function call as entering it, with the
result dropped ([Options](../../Examples/Parliament/App/Options.lean)).

## Laws of handlers, by purpose

| To prove | Use |
|---|---|
| Running a bind runs its parts | `FreeM.liftM_bind` |
| Running one operation and its continuation | `FreeM.liftM_lift_bind'`, a `simp` lemma, and `FreeM.liftM_lift'` |
| The handler `FreeM.lift` changes nothing | `FreeM.liftM_lift_eq_self` |
| Two handlers that agree on the positions a program calls run it the same way | `FreeM.liftM_congr_of_callsIn`, with `FreeM.CallsIn` |
| Running a relabelled program is running it through the pulled-back handler | `Handler.liftM_mapLens` |
| A sum of handlers answers a summand with that summand's handler | `Handler.sum_inl`, `Handler.sum_inr`, `Handler.sum_comapLens_inl`, `Handler.sum_comapLens_inr` |
| Changing the monad of a sum changes each summand | `Handler.mapTarget_sum` |
| A specification of a bind | `FreeM.wpFold_bind` |
| A specification of a program run through a handler into programs | `OpSpec.pullback`, `FreeM.wpFold_liftM` |
| A handler into `ExceptT ε m` as a handler into `m` with `Except` answers | `Handler.exceptAnswers`, `FreeM.withExcept`, `FreeM.liftM_withExcept` |
| A machine run through a handler, after a monad morphism | `DynComputation.runChunk_natural` |

These lemmas live in `PolyFun/PFunctor/Handler/`, `PolyFun/PFunctor/Free/`,
`PolyFun/PFunctor/Dynamical/DynComputation/`, CSLib and `ToCslib/`.

## What the example writes by hand

- **The injections into a sum.** `Effects.read` is
  `Sum.inl (Sum.inl (Ask.read state))`. PolyFun gives `Lens.inl` and `Lens.inr`. It has
  no class that finds the injection of a summand, as `:<:` does in
  [Swi08](../../REFERENCES.md#swi08--swierstra-data-types-à-la-carte).
- **The equations of a handler.** The `handlerApply` linter asks for an application
  lemma for each handler that is built with the constructor. `@[simps]` gives one, with
  a `match` on its right side when the handler matches on positions. The example states
  `strict_require` and `strict_reject` by hand for that reason.
- **One description of a command line.** The shorthand has a table of verbs. The reader,
  the help text and the writer are three functions over it, and a test ties them
  together. A free applicative would give all three from one description. PolyFun has
  free monads and no free applicative.
- **A named sum must be reducible.** `Effects` is an `abbrev`. With a `def`, `rw` and
  `simp` do not see the sum under the name, and the lemmas for `Handler.sum` do not
  apply.

## Where to go next

- [Polynomial functors](pfunctor.md) for positions, directions and lenses.
- [Computation models](computation-models.md) to choose between `FreeM`, `ITree`,
  `Resumption` and `DynSystem`.
- [Program logic](program-logic.md) for `OpSpec` and `wpFold`.
- [Execution](execution.md) for machines, handlers and chunks.
- The [Parliament walkthrough](../../Examples/Parliament/Docs/walkthrough.md) for the
  proofs that connect these in one program.
