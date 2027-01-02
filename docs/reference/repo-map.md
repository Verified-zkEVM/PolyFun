# Repository map

The repository contains several Lake libraries. Dependencies flow from shared
foundations into specialized interpretations. Choose an import by the concept
it provides, rather than importing the whole project while developing a module.

## Library targets

| Target | Purpose | Build or import |
|---|---|---|
| `PolyFun` | Generic polynomial, interaction, logic, and realizability library, with measure interpretations of its constructions | Default `lake build`; `import PolyFun` or a specific module |
| `ToCslib` | Upstream staging: free-monad and loop laws, order bridge, omega-CPO fixed points, finite case compilation, `Fin`-indexed monadic sequencing, bitvector, polynomial, measure and kernel lemmas, polynomial bounds of natural-valued functions, complements of a point in sum and sigma types, one term of an infinite sum | `lake build ToCslib`; specific `ToCslib.*` imports |
| `PolyFunExamples` | Checked tutorials, the Parliament application, and typed console forms and checked filesystem operations (`Examples/IO/`) under `Examples/` | `lake build PolyFunExamples`; `import Examples.Tutorials.Requests` |
| `PolyFunTest` | Regression tests, adversarial cases, and ordinary-import consumers | `lake test` |
| `PolyFunFrontier` (nested package) | The parts of PolyFun that need cslib-frontier, at the paths they would have in PolyFun; see [its README](../../PolyFunFrontier/README.md) | `cd PolyFunFrontier && lake build PolyFunFrontier`; never imported by the libraries above |

`PolyFun.lean` and `ToCslib.lean` are generated import
indexes. The optional examples are outside the `PolyFun` umbrella.
`PolyFunTest` can consume examples, but production never depends on examples or tests.

`PolyFunExamples` combines tutorial globs with the generated `Examples.Parliament`
root; there is no generic `Examples` umbrella to collide with a downstream target.
`polyfun-parliament` uses the separate `PolyFunParliamentMain` executable entry point.
Example and test imports never flow back into production.

## Find the right module

| Subject | Entry point | Guide |
|---|---|---|
| Polynomial interfaces and morphisms | [PFunctor basics](../../PolyFun/PFunctor/Basic.lean), [lens laws](../../PolyFun/PFunctor/Lens/Basic.lean), [Yoneda and natural transformations](../../PolyFun/PFunctor/Lens/Yoneda.lean), [special classes](../../PolyFun/PFunctor/Equiv/Special.lean), [universal properties](../../PolyFun/PFunctor/Lens/Universal.lean), [monoidal structures](../../PolyFun/PFunctor/Category/Monoidal.lean), [factorization as morphism properties](../../PolyFun/PFunctor/Category/Factorization.lean), [cancellable lenses](../../PolyFun/PFunctor/Lens/MonoEpi.lean), [monomorphisms and epimorphisms](../../PolyFun/PFunctor/Category/MonoEpi.lean), [the left coclosure of `◃`](../../PolyFun/PFunctor/Lens/Coclosure.lean), [its adjunction and limit preservation](../../PolyFun/PFunctor/Category/Coclosure.lean), [Euclidean derivatives of reindexing](../../PolyFun/PFunctor/Lens/BangW/Euclidean.lean), [derivatives and one-hole contexts](../../PolyFun/PFunctor/Derivative.lean), [its universal property](../../PolyFun/PFunctor/Derivative/Universal.lean), [counts and partial derivatives](../../PolyFun/PFunctor/Derivative/Count.lean), [marks on directions](../../PolyFun/PFunctor/Display/Marks.lean), [selected trees](../../PolyFun/PFunctor/Display/Selected.lean), [the game reading of a display](../../PolyFun/PFunctor/Free/WP/Selected.lean) | [Polynomial functors](../guides/pfunctor.md), [tree tensor reshaping](../../Examples/Tutorials/TreeTensorReshape.lean), [Euclidean tree tensor derivatives](../../Examples/Tutorials/TreeTensorEuclidean.lean) |
| Free programs and handlers | [Free basics](../../PolyFun/PFunctor/Free/Basic.lean), [one-hole contexts of programs](../../PolyFun/PFunctor/Free/Context.lean), [handlers](../../PolyFun/PFunctor/Handler.lean), [handler sums](../../PolyFun/PFunctor/Handler/Sum.lean), [silent calls](../../PolyFun/PFunctor/Handler/Silent.lean), [exceptional answers](../../PolyFun/PFunctor/Free/Except.lean), [handler composition](../../PolyFun/PFunctor/Handler/Free.lean), [substitution as a functor of Kleisli categories](../../PolyFun/PFunctor/Handler/Kleisli.lean), [words of bits drawn by a bit program](../../PolyFun/PFunctor/Free/SampleBits.lean), [settled runs of partial handlers](../../PolyFun/PFunctor/Handler/Settled.lean), [decoding partial handlers from hints](../../PolyFun/PFunctor/Handler/Hint.lean), [stateful combinators](../../PolyFun/PFunctor/Handler/Stateful/Combinators.lean), [stateful projections](../../PolyFun/PFunctor/Handler/Stateful/Projection.lean), [stateful packages](../../PolyFun/PFunctor/Handler/Stateful/Link.lean), [stateful lenses](../../PolyFun/PFunctor/Handler/StateLens.lean), [frame rules for stateful sums](../../PolyFun/PFunctor/Free/WP/StatefulFrame.lean) | [First program](../tutorials/first-program.md), [state in handler runs](../guides/execution.md#which-state-does-a-request-see), [program logic](../guides/program-logic.md#frame-rules-for-sums-of-stateful-handlers) |
| Program-type signatures, codes, and relational lifts | [Signature derivation](../../PolyFun/PFunctor/Free/DeriveSig.lean), [codes](../../PolyFun/PFunctor/Free/Code.lean), [relations between codes](../../PolyFun/PFunctor/Free/CodeRel.lean), [cost over codes](../../PolyFun/PFunctor/Free/WP/Cost.lean), [quotients by equations](../../PolyFun/PFunctor/Free/Quotient.lean) | [Polynomial functors](../guides/pfunctor.md#signatures-of-program-types) |
| Positions in a run | [Paths](../../PolyFun/PFunctor/Free/Path.lean), [executing paths](../../PolyFun/PFunctor/Free/Path/Execution.lean), [the sections that select a path](../../PolyFun/PFunctor/Free/Path/Observation.lean), [cursors](../../PolyFun/PFunctor/Free/Cursor.lean), [stopping rules](../../PolyFun/PFunctor/Free/Cursor/Stopping.lean), [sums over cursors](../../PolyFun/PFunctor/Free/Cursor/Sum.lean), [calls of a set of operations](../../PolyFun/PFunctor/Free/Cursor/Calls.lean), [cuts of sequences and handled programs](../../PolyFun/PFunctor/Free/Cursor/Subst.lean) | [Polynomial functors](../guides/pfunctor.md#where-to-start), [stopping a run](../guides/execution.md#stopping-a-run-at-a-rule) |
| Σ, Π and pullback along maps; natural models | [Slices](../../PolyFun/PFunctor/Slice.lean), [natural models](../../PolyFun/PFunctor/NaturalModel.lean) | [Polynomial functors](../guides/pfunctor.md#signatures-of-program-types) |
| Binding syntax and type-changing IR translations | [Scoped signatures and environments](../../PolyFun/IPFunctor/Scoped/Basic.lean), [environment relations](../../PolyFun/IPFunctor/Scoped/EnvRelation.lean), [interpretations](../../PolyFun/IPFunctor/Scoped/Interpretation.lean), [the constructors a term uses](../../PolyFun/IPFunctor/Scoped/Uses.lean) and [their finiteness](../../PolyFun/IPFunctor/Scoped/UsesFinite.lean), [sums of signatures](../../PolyFun/IPFunctor/Scoped/Sum.lean), [continuous interpretations](../../PolyFun/IPFunctor/Scoped/DomainInterpretation.lean), [call-by-value interpretations](../../PolyFun/IPFunctor/Scoped/CBVInterpretation.lean), [the cost language D](../../PolyFun/IPFunctor/Scoped/CostD/Syntax.lean) with its [ticked programs](../../PolyFun/IPFunctor/Scoped/CostD/Tree.lean), [evaluator](../../PolyFun/IPFunctor/Scoped/CostD/Semantics.lean), [cost](../../PolyFun/IPFunctor/Scoped/CostD/Cost.lean), [tick erasure](../../PolyFun/IPFunctor/Scoped/CostD/Erasure.lean), [unfolding lemmas](../../PolyFun/IPFunctor/Scoped/CostD/Unfold.lean), [the operations and primitives a term uses](../../PolyFun/IPFunctor/Scoped/CostD/Uses.lean), [first-order values](../../PolyFun/IPFunctor/Scoped/CostD/FirstOrderValue.lean), [the bridge from the evaluator to the denotation](../../PolyFun/IPFunctor/Scoped/CostD/CompileBridge.lean), [leaf bounds](../../PolyFun/IPFunctor/Scoped/CostD/LeafBound.lean), [restriction to the operations a term calls](../../PolyFun/IPFunctor/Scoped/CostD/Restrict.lean), [compilation to polynomial runs](../../PolyFun/IPFunctor/Scoped/CostD/Compile.lean), [time admissibility](../../PolyFun/IPFunctor/Scoped/CostD/TimeAdm.lean), [its cost gradings](../../PolyFun/IPFunctor/Scoped/CostD/TimeAdmGrading.lean), [timed simulation of ticked programs](../../PolyFun/IPFunctor/Scoped/CostD/TimedSim.lean) and [time admissibility at grades in the size of the input](../../PolyFun/IPFunctor/Scoped/CostD/GradedTimeAdm.lean), [certified meanings](../../PolyFun/IPFunctor/Scoped/Certificate.lean), [syntactic logical relations](../../PolyFun/IPFunctor/Scoped/Adequacy.lean), [reindexing](../../PolyFun/IPFunctor/Scoped/Reindex.lean), [terms as a relative monad](../../PolyFun/IPFunctor/Scoped/Relative.lean) | [Scoped programs](../guides/ipfunctor.md#binding-signatures-and-native-ir) |
| Binding families over parameter contexts | [Families](../../PolyFun/IPFunctor/Scoped/Family.lean), [family maps](../../PolyFun/IPFunctor/Scoped/FamilyMap.lean), [substitution](../../PolyFun/IPFunctor/Scoped/FamilySubstitution.lean), [translation/substitution laws](../../PolyFun/IPFunctor/Scoped/FamilyMapSubstitution.lean), [indexed traversals](../../PolyFun/IPFunctor/Free/Traversal.lean), [continuous environments](../../PolyFun/IPFunctor/Scoped/Domain.lean), [continuous environment relations](../../PolyFun/IPFunctor/Scoped/DomainRelation.lean) | [Parameter-context binders](../guides/ipfunctor.md#binders-that-change-parameter-contexts) |
| Two-level binding families | [Stacked families](../../PolyFun/IPFunctor/Scoped/Stacked.lean), [their interpretations](../../PolyFun/IPFunctor/Scoped/StackedInterpretation.lean) | [Two-level binding families](../guides/ipfunctor.md#two-level-binding-families) |
| Importing typed syntax with kernel acceptance | [Quotation](../../PolyFun/IPFunctor/Scoped/Import/Quote.lean), [kernel submission](../../PolyFun/IPFunctor/Scoped/Import/Submit.lean), [the import driver](../../PolyFun/IPFunctor/Scoped/Import/Driver.lean), [located errors and JSON decoding](../../PolyFun/IPFunctor/Scoped/Import/Json.lean), [the import registry](../../PolyFun/IPFunctor/Scoped/Import/Registry.lean), [environments of imported declarations](../../PolyFun/IPFunctor/Scoped/Import/Env.lean), [application equations](../../PolyFun/IPFunctor/Scoped/Import/Apply.lean) | [Importing typed syntax](../guides/ipfunctor.md#importing-typed-syntax) |
| Represented-data contracts | [Correspondence and decoded certificates](../../PolyFun/Control/Semantics/Correspondence.lean), [certificates for scoped syntax](../../PolyFun/IPFunctor/Scoped/Certificate.lean), [measure pushforwards](../../PolyFun/Control/Semantics/Measure.lean) | [Computation models](../guides/computation-models.md#connections-and-their-proof-boundaries), [probability](../guides/probability.md) |
| Deterministic transitions | [Transitions](../../PolyFun/Control/Transition.lean), [tree and machine adapters](../../PolyFun/ITree/Transition.lean) | [Computation models](../guides/computation-models.md#connections-and-their-proof-boundaries) |
| State-dependent interfaces | [Indexed basics](../../PolyFun/IPFunctor/Basic.lean), [nested inductives as indexed W-types](../../PolyFun/IPFunctor/Nested.lean), [indexed roll bounds](../../PolyFun/IPFunctor/Free/Bound.lean), [bound transport](../../PolyFun/IPFunctor/Free/Bound/Reindex.lean), [bounds under traversals](../../PolyFun/IPFunctor/Free/Bound/Traversal.lean), [loop bounds](../../PolyFun/IPFunctor/Free/Bound/Loops.lean), [dependent tuples](../../PolyFun/IPFunctor/Free/Tuple.lean), [transport along lenses](../../PolyFun/IPFunctor/Free/Lens.lean) | [Indexed polynomials](../guides/ipfunctor.md) |
| Indexed folds, reindexing, and traversals | [Folds](../../PolyFun/IPFunctor/Free/Fold.lean), [reindexing](../../PolyFun/IPFunctor/Free/Reindex.lean), [traversals](../../PolyFun/IPFunctor/Free/Traversal.lean) | [Indexed polynomials](../guides/ipfunctor.md#folds-reindexing-and-traversals) |
| Behaviors and explicit-state machines | [Resumptions](../../PolyFun/PFunctor/Resumption.lean), [dynamical systems](../../PolyFun/PFunctor/Dynamical/Basic.lean), [automata bridges](../../PolyFun/PFunctor/Dynamical/Automata.lean), [orbits](../../PolyFun/PFunctor/Dynamical/Run.lean) and [labeled traces](../../PolyFun/PFunctor/Dynamical/Trace.lean), [contexts of trees](../../PolyFun/PFunctor/M/Context.lean), [orbit prefixes as contexts](../../PolyFun/PFunctor/Dynamical/Context.lean) | [Computation models](../guides/computation-models.md) |
| Interaction trees and recursion | [ITree basics](../../PolyFun/ITree/Basic.lean) | [Interaction trees](../guides/itree.md) |
| Partial result domains | [Pointed domains](../../PolyFun/Control/Domain/Pointed.lean), [lifted results, their sequencing and transfer along decoders](../../PolyFun/Control/Domain/Result.lean), [relations and approximations between results](../../PolyFun/Control/Domain/ResultRel.lean), [lazy sequences of static length](../../PolyFun/Control/Domain/LazySeq.lean), [prefix recurrences and productive streams](../../PolyFun/Control/Domain/PrefixRecursion.lean), [lazy-language tutorial](../../Examples/Tutorials/LazyLanguages.lean), [a fuel-bounded evaluator approximating a lazy meaning](../../Examples/Tutorials/ScopedDomains.lean), [measurable results](../../PolyFun/Control/Domain/Measure/Measurable.lean), [success and failure mass](../../PolyFun/Control/Domain/Measure.lean) | [Continuous interpretations](../guides/itree.md#continuous-domain-interpretations), [probability](../guides/probability.md) |
| Continuous tree interpretations | [Resumption domains](../../PolyFun/PFunctor/Resumption/Domain.lean), [finite approximations](../../PolyFun/PFunctor/Resumption/DomainTruncate.lean), [ITree domains](../../PolyFun/ITree/Domain.lean), [sequencing and iteration](../../PolyFun/ITree/DomainLaws.lean) | [Continuous interpretations](../guides/itree.md#continuous-domain-interpretations) |
| Finite partitions by number of parts | [Enumeration and Stirling count](../../ToCslib/Order/Finpartition.lean) | [Mathlib partition API](../development/upstream.md#finite-partitions) |
| Least fixed points and admissible predicates | [Omega-CPO fixed points](../../ToCslib/Order/OmegaCompletePartialOrder.lean), [admissibility](../../ToCslib/Order/Admissible.lean), [prefix recursion](../../ToCslib/Order/PrefixRecursion.lean) | [Upstream ownership](../development/upstream.md#omega-cpo-fixed-points) |
| Interpreting trees into monads | [Interpretation](../../PolyFun/ITree/Interp/Defs.lean), [laws](../../PolyFun/ITree/Interp/Laws.lean), [exact stateful equations](../../PolyFun/ITree/Interp/Stateful.lean) | [Interaction trees](../guides/itree.md#interpreting-into-a-monad) |
| Running trees as machines, with silent-step handlers | [Machine](../../PolyFun/ITree/Machine.lean) | [Interaction trees](../guides/itree.md#running-a-tree-as-a-machine) |
| Iterative monads and transformer loops | [Iteration](../../PolyFun/Control/Monad/Iter.lean), [transformer instances](../../PolyFun/Control/Monad/Iter/Instances.lean) | [Interaction trees](../guides/itree.md#iterative-monads) |
| Protocol shapes and strategies | [TypeTree](../../PolyFun/Interaction/Basic/TypeTree.lean), [sequential games and backward induction](../../Examples/Tutorials/SequentialGames.lean) | [Interaction](../guides/interaction.md) |
| Lens-based two-party interaction | [Signature](../../PolyFun/Interaction/TwoParty/Lens/Signature.lean), [strategies](../../PolyFun/Interaction/TwoParty/Lens/Strategy.lean), [composition](../../PolyFun/Interaction/TwoParty/Lens/Compose.lean) | [Lens interaction](../guides/interaction.md#lens-based-two-party-protocols-twopartylens) |
| Coalgebras on types | [Structure maps and morphisms](../../PolyFun/Control/Coalgebra.lean), [Mathlib coalgebras](../../PolyFun/Control/Coalgebra/Category.lean) | [Interaction](../guides/interaction.md) |
| Two-party, multiparty, concurrent interaction | `Interaction/TwoParty`, `Multiparty`, `Concurrent`; [running every party of a broadcast protocol](../../PolyFun/Interaction/Multiparty/BroadcastExecution.lean) | [Interaction](../guides/interaction.md) |
| General interfaces and directed boundaries | [Interface](../../PolyFun/Interaction/Interface.lean) | [Execution](../guides/execution.md) |
| Executable reactive/request networks | `Interaction/Execution` | [Execution](../guides/execution.md) |
| Resumable handled execution | [Chunks](../../PolyFun/PFunctor/Dynamical/DynComputation/Resumable.lean), [handled diagrams](../../PolyFun/Interaction/Execution/ReactiveNetwork/HandledDiagram.lean), [pausing a bounded machine where a rule holds](../../PolyFun/PFunctor/Dynamical/DynComputation/Pause.lean) | [Execution](../guides/execution.md#resumable-execution), [networks](../guides/execution.md#typed-execution-networks) |
| Activation budgets and work conservation | [Budget](../../PolyFun/Interaction/Execution/ReactiveNetwork/Budget.lean), [conservation](../../PolyFun/Interaction/Execution/ReactiveNetwork/Conserving.lean), [charged folds](../../PolyFun/Control/Monad/Support/Charged.lean), [process certificates](../../PolyFun/Interaction/Execution/ReactiveProcess/Conserving.lean), [import ledgers](../../PolyFun/Interaction/Execution/ReactiveNetwork/Import.lean), [input-relative bounds](../../PolyFun/Interaction/Execution/ReactiveNetwork/InputRelative.lean) | [Open systems](../guides/open-systems.md#reactive-execution-and-exact-behavior), [program logic](../guides/program-logic.md#charges-and-budgets) |
| Open composition, contextual emulation, and observations | [OpenTheory](../../PolyFun/Interaction/Open/OpenTheory.lean), [OpenProcess](../../PolyFun/Interaction/Open/OpenProcess.lean), [graded indistinguishability](../../PolyFun/Interaction/Open/Indist.lean), [converter emulation](../../PolyFun/Interaction/Open/Converter.lean), [contexts of open systems](../../PolyFun/Interaction/Open/OpenTheory/Context.lean) | [Open systems](../guides/open-systems.md), [converter emulation](../guides/open-systems.md#converter-emulation) |
| Categorical UC core over a monoidal category | [backdoored morphisms and `C_bd`](../../PolyFun/Interaction/Open/Categorical/Backdoor.lean), [indistinguishability and secure emulation](../../PolyFun/Interaction/Open/Categorical/SecureEmulation.lean) | [Open systems](../guides/open-systems.md#paper-to-code-ledger) |
| Transformer runs | [State and reader equations](../../PolyFun/Control/Do/Run.lean) | [Program logic](../guides/program-logic.md#transformer-runs) |
| Imperative loops as folds and invariants | [Loops as folds](../../ToCslib/Control/Loop/Basic.lean), [array fills and builders](../../ToCslib/Control/Loop/Array.lean), [`while` loops](../../ToCslib/Control/Loop/While.lean), [bounded monadic iteration](../../ToCslib/Control/Monad/Iterate.lean), [array reads](../../ToCslib/Data/Array.lean), [byte arrays](../../ToCslib/Data/ByteArray.lean), [invariant rules in `Id`](../../PolyFun/Control/Monad/Support/IdLoops.lean) | [Program logic](../guides/program-logic.md#loops-in-idrun-do-code) |
| Support and weakest preconditions | [Ordered algebras](../../PolyFun/Control/Monad/Algebra.lean), [support](../../PolyFun/Control/Monad/Support.lean), [exact interpretations](../../PolyFun/Control/Monad/ExactWP.lean), [`vcgen` rules](../../PolyFun/Control/Do/Spec.lean), [opaque program specifications](../../PolyFun/Control/Do/Support.lean), [verification-condition normalization](../../PolyFun/Control/Do/Normalization.lean) | [Program logic](../guides/program-logic.md#exact-interpretations) |
| Worst-case cost and query budgets | [Stateful count matrices](../../PolyFun/PFunctor/Handler/Stateful/CountMat.lean), [Interface charges](../../PolyFun/PFunctor/Charge.lean), [charge bounds](../../PolyFun/PFunctor/Free/Cost.lean), [restricted answers](../../PolyFun/PFunctor/Free/Restrict.lean), [worst-case costs](../../PolyFun/PFunctor/Free/Cost/Value.lean), [budgets read demonically](../../PolyFun/PFunctor/Free/Cost/Demonic.lean), [loops](../../PolyFun/PFunctor/Free/Cost/Loops.lean), [reachable results](../../PolyFun/PFunctor/Free/Cost/Support.lean), [`cost_bound`](../../PolyFun/PFunctor/Free/Cost/Tactic.lean), [path charges](../../PolyFun/PFunctor/Free/Path/Charge.lean), [deterministic query counts](../../PolyFun/PFunctor/Free/Query.lean), [handlers](../../PolyFun/PFunctor/Handler/Charge.lean), [meters](../../PolyFun/PFunctor/Handler/Meter.lean), [costed handlers](../../PolyFun/PFunctor/Handler/Costed.lean), [costed handlers as changes of cost model](../../PolyFun/PFunctor/Handler/CostGrading.lean), [vector charges and demands](../../PolyFun/PFunctor/Handler/Demand.lean), [costed handlers over allowed answers](../../PolyFun/PFunctor/Handler/CostedOn.lean), [stateful certificates](../../PolyFun/PFunctor/Handler/Stateful/Charge.lean), [measured programs](../../PolyFun/PFunctor/Free/Cost/Measured.lean), [charge folds](../../PolyFun/PFunctor/Free/WP/Charge.lean), [`vcgen` readings of charges](../../PolyFun/PFunctor/Free/WP/Budget.lean), [roll bounds](../../PolyFun/PFunctor/Bound.lean); [resumptions](../../PolyFun/PFunctor/Resumption/Charge.lean), [dynamical computations](../../PolyFun/PFunctor/Dynamical/DynComputation/Charge.lean), [interaction trees](../../PolyFun/ITree/Charge.lean); support-level [charged folds](../../PolyFun/Control/Monad/Support/Charged.lean); state-dependent [indexed charge bounds](../../PolyFun/IPFunctor/Free/Bound.lean) and [their erasure](../../PolyFun/IPFunctor/Free/Bound/Charge.lean), [counts of calls](../../PolyFun/PFunctor/Free/Cursor/Counts.lean) | [Interaction cost](../guides/cost.md), [program logic](../guides/program-logic.md#charges-and-budgets) |
| Counting contracts for interface use | [Counting cost types and contracts](../../PolyFun/PFunctor/Free/Cost/Count.lean) | [Interaction cost](../guides/cost.md#counting-contracts) |
| Size-indexed cost and output bounds | [Sized contracts](../../PolyFun/PFunctor/Free/Cost/Sized.lean), [growth lemmas](../../PolyFun/PFunctor/Free/Cost/Sized/Growth.lean) | [Interaction cost](../guides/cost.md) |
| Cost gradings of categories and changes of cost model | [Cost gradings and changes of model](../../PolyFun/Complexity/CostGrading/Basic.lean), [paths of graded arrows, squares and their double category](../../PolyFun/Complexity/CostGrading/Double.lean), [size-relative grades](../../PolyFun/Complexity/CostGrading/SizeGrade.lean), [thin double categories](../../ToCslib/CategoryTheory/DoubleCategory/Thin.lean) | [Upstream ownership](../development/upstream.md#integration-contracts) |
| Subprobability measures and kernels | [Subprobability measures](../../ToCslib/MeasureTheory/Measure/Subprobability.lean), [subprobability kernels](../../ToCslib/Probability/Kernel/Subprobability.lean) | [Probability](../guides/probability.md) |
| Event bounds and expectations | [Expectation reading](../../PolyFun/Control/Do/Expectation.lean) | [Program logic](../guides/program-logic.md#event-bounds-through-core) |
| The measure fold of free programs | [Answer measures](../../PolyFun/PFunctor/Measure.lean), [the measure fold](../../PolyFun/PFunctor/Free/Measure.lean), [path measures](../../PolyFun/PFunctor/Free/Measure/Path.lean), [possible outputs and positive mass](../../PolyFun/PFunctor/Free/Measure/Support.lean), [the finder inequality for selected trees](../../PolyFun/PFunctor/Free/Measure/Selected.lean), [the finder as a program](../../PolyFun/PFunctor/Free/Measure/Finder.lean) | [Probability](../guides/probability.md) |
| Measure semantics of resumptions | [Cutoff and returned-output measures](../../PolyFun/PFunctor/Resumption/Measure.lean), [monotone binds and suprema of measures](../../ToCslib/MeasureTheory/Measure/Monotone.lean) | [Probability](../guides/probability.md) |
| Kernel handlers | [Kernel semantics of free programs](../../PolyFun/PFunctor/Free/Measure/Kernel.lean), [terminal observations](../../PolyFun/Interaction/Multiparty/Measure.lean), [state invariants and projections](../../PolyFun/PFunctor/Free/Measure/Kernel/Transport.lean), [handler constructions](../../PolyFun/PFunctor/Free/Measure/Kernel/Handler.lean), [polynomial wiring](../../PolyFun/PFunctor/Wiring/Measure.lean) | [Probability](../guides/probability.md) |
| Measure semantics of monads | [Output measures (`evalDist`)](../../PolyFun/Control/Monad/Measure.lean), [events](../../PolyFun/Control/Monad/Measure/Event.lean), [failure](../../PolyFun/Control/Monad/Measure/Failure.lean), [equality in distribution](../../PolyFun/Control/Monad/Measure/EvalDistEq.lean), [deterministic monads](../../PolyFun/Control/Monad/Measure/Deterministic.lean), [partial results](../../PolyFun/Control/Domain/Measure/EvalDist.lean), [free programs](../../PolyFun/PFunctor/Free/Measure/EvalDist.lean), [`OptionT`](../../PolyFun/Control/Monad/Measure/OptionT.lean), [`ExceptT`](../../PolyFun/Control/Monad/Measure/ExceptT.lean), [bundled semantics](../../PolyFun/Control/Monad/Measure/SemanticsVia.lean) | [Probability](../guides/probability.md) |
| Couplings and relational program logic | [Couplings](../../ToCslib/MeasureTheory/Measure/Coupling.lean), [their composition](../../ToCslib/MeasureTheory/Measure/Coupling/Bind.lean), [relational judgments](../../PolyFun/Control/Monad/Measure/Relational.lean), [bind rules](../../PolyFun/Control/Monad/Measure/Relational/Bind.lean), [the coupling algebra](../../PolyFun/Control/Monad/Measure/Relational/Algebra.lean), [countable support](../../PolyFun/Control/Monad/Measure/Countable.lean), [stateful runs up to a bad event](../../PolyFun/PFunctor/Handler/Stateful/Relational.lean), [stateful runs past a shared prefix or context](../../PolyFun/PFunctor/Handler/Stateful/Relational/Context.lean), [their coupling reading](../../PolyFun/PFunctor/Handler/Stateful/Relational/Measure.lean), [weakest preconditions of lockstep runs](../../PolyFun/PFunctor/Free/Parallel/WP.lean), [couplings from lockstep runs](../../PolyFun/PFunctor/Free/Measure/Parallel.lean) | [Probability](../guides/probability.md), [program logic](../guides/program-logic.md) |
| Expectations and expected charges | [Expectation algebras of free programs](../../PolyFun/PFunctor/Free/Measure/Expectation.lean), [their weakest-precondition readings](../../PolyFun/PFunctor/Free/Measure/WP.lean), [integration through the fold](../../PolyFun/PFunctor/Free/Measure/Lintegral.lean), [the fold through a one-hole context](../../PolyFun/PFunctor/Free/WP/Context.lean), [the integral through a one-hole context](../../PolyFun/PFunctor/Free/Measure/Context.lean), [expectation algebras of monads](../../PolyFun/Control/Monad/Measure/Expectation.lean), [expected charges](../../PolyFun/PFunctor/Free/Measure/ExpectedCharge.lean), [stateful expected charges](../../PolyFun/PFunctor/Free/Measure/StatefulExpectedCharge.lean), [weakest preconditions through stateful handlers](../../PolyFun/PFunctor/Free/WP/Upstream.lean), [a lazily sampled random oracle](../../Examples/Tutorials/LazyRandomOracle.lean), [finite expected-cost simplification](../../PolyFun/PFunctor/Free/Measure/FiniteKernel.lean), [expected charges of resumptions](../../PolyFun/PFunctor/Resumption/Measure/ExpectedCharge.lean), [stateful retry bounds](../../PolyFun/PFunctor/Resumption/Measure/Retry.lean), [where a run stops](../../PolyFun/PFunctor/Free/Measure/Stopping.lean), [expected sums over positions](../../PolyFun/PFunctor/Free/Measure/Positions.lean), [leaf weights](../../PolyFun/PFunctor/Free/Measure/Leaves.lean), [pairs of calls](../../PolyFun/PFunctor/Free/Measure/Pairs.lean), [generating polynomials of runs](../../PolyFun/PFunctor/Free/Measure/Moments.lean), [and of sequences](../../PolyFun/PFunctor/Free/Measure/PolynomialBind.lean) | [Probability](../guides/probability.md), [program logic](../guides/program-logic.md#expectation-readings-of-free-programs), [interaction cost](../guides/cost.md) |
| Uniform measures and uniform draws | [Uniform measures](../../ToCslib/Probability/UniformOn.lean), [uniform draws](../../PolyFun/Control/Monad/Measure/Uniform.lean), [uniform answers](../../PolyFun/PFunctor/Free/Measure/Uniform.lean), [mass functions](../../ToCslib/Probability/UniformOn/PMF.lean) | [Probability](../guides/probability.md) |
| Forks of a run at a stopping rule | [The fork programs](../../PolyFun/PFunctor/Free/Cursor/Stopping.lean), [their folds](../../PolyFun/PFunctor/Free/WP/Stopping.lean), [the bounds on the integral](../../PolyFun/PFunctor/Free/Measure/Fork.lean), [the square of an integral](../../ToCslib/MeasureTheory/Integral/Lebesgue/Square.lean), [forks with `k` branches](../../PolyFun/PFunctor/Free/Measure/Completions.lean), [rewinding until a second success](../../PolyFun/PFunctor/Free/Measure/Rewind.lean) | [Probability](../guides/probability.md) |
| Answer supplies, sampled first or on demand | [Supplies](../../PolyFun/PFunctor/Supply.lean), [sampling a supply first](../../PolyFun/PFunctor/Supply/Sample.lean), [replaying a trace prefix](../../PolyFun/PFunctor/Supply/Replay.lean) | [Probability](../guides/probability.md) |
| Product measures and scoped terms over random tapes | [Guessing one coordinate of a product](../../ToCslib/MeasureTheory/Integral/Marginal.lean), [scoped terms over random tapes](../../PolyFun/IPFunctor/Scoped/Measure.lean) | [Probability](../guides/probability.md) |
| Admissible implementations and resources | [Realizability](../../PolyFun/Realizability/Basic.lean), [polynomial runs](../../PolyFun/Realizability/PolyRun.lean), [polynomial-run combinators](../../PolyFun/Realizability/PolyRunClosure.lean), [admissible lenses between represented interfaces](../../PolyFun/Realizability/Interface.lean), [the category of represented interfaces](../../PolyFun/Realizability/Interface/Category.lean), [representation invariance and refinement of polynomial runs](../../PolyFun/Realizability/PolyRunInvariance.lean), [polynomial runs and sized cost contracts](../../PolyFun/Realizability/PolyRunSized.lean), [allowed runs along machine constructions](../../PolyFun/PFunctor/Dynamical/DynComputation/BoundedClosure.lean), [runs as iterations of one step](../../PolyFun/PFunctor/Dynamical/DynComputation/Iterate.lean), [loop machines](../../PolyFun/PFunctor/Dynamical/DynComputation/Loop.lean), [polynomial loops](../../PolyFun/Realizability/Loop.lean), [folds and searches over lists](../../PolyFun/Realizability/Loop/List.lean), [counted iteration](../../PolyFun/Realizability/Loop/Iterate.lean), [derivations with silent calls](../../PolyFun/Realizability/Silent.lean), [substitution of programs for requests](../../PolyFun/Realizability/Substitute.lean), [substitution with rounds from a demand certificate](../../PolyFun/Realizability/Substitute/Counted.lean), [substitution of stateful handlers](../../PolyFun/Realizability/Substitute/Stateful.lean) | [Realizability](../guides/realizability.md) |
| Stateful handler substitution | [Stateful lenses](../../PolyFun/PFunctor/Handler/StateLens.lean), [product machine](../../PolyFun/PFunctor/Dynamical/DynComputation/WrapState.lean), [specifications pulled back along a stateful handler](../../PolyFun/PFunctor/Free/WP/StatePullback.lean) | [Execution](../guides/execution.md) |
| API conventions checked by environment linters | [Handler application lemmas](../../PolyFun/Lint/HandlerApply.lean) | [Lint policy](../development/linting.md) |

`Control/` also holds reusable monad, comonad, coalgebra, and LTS infrastructure: ordered,
graded, Dijkstra and relative monads and monad relations under `Control/Monad/`, monad morphisms
as functors of Mathlib's Kleisli categories in
[`Control/Monad/Hom/Kleisli`](../../PolyFun/Control/Monad/Hom/Kleisli.lean), and the
lawfulness classes `LawfulMonadFunctor` and `LawfulMonadControl` under `Control/Lawful/`.
`Control/Semantics/Correspondence` owns represented-data contract transfer and imports only
Mathlib; `IPFunctor/Scoped/Certificate` imports it to certify scoped meanings.
`IPFunctor/Scoped/Relative` imports `Control/Monad/Relative` to state scoped terms as a relative
monad over the variables of a context.
[`Realizability/Scoped`](../../PolyFun/Realizability/Scoped.lean) joins scoped interpretations
to `StepClass` and proves admissibility by induction on the term.
`Control/Transition` and `ITree/Transition` connect deterministic execution to
resumable machines. Their frontend obligations are in the [interop guide](../guides/interop.md).
`Logic/` holds small logic helpers and the `kernel_rfl` tactic, which leaves a definitional
equation to the kernel.

Indexed command substitution lives in
[`IPFunctor/Free/Substitution.lean`](../../PolyFun/IPFunctor/Free/Substitution.lean).
`IFreeM.substitute` builds on the indexed fold, bind, and lens APIs. Its charge
transport laws and finite sums of indexed charges live in
[the bound module](../../PolyFun/IPFunctor/Free/Bound/Substitution.lean), which
imports Mathlib's finite-sum API. Scaling remains in `IPFunctor/Free/Bound.lean`.
See the guide to
[command substitution](../guides/ipfunctor.md#command-substitution-and-combined-budgets).

## Conceptual layering

Arrows mean “is used by”; they do not assert equivalence of the objects.

```mermaid
flowchart TD
  U[Lean / Mathlib / CSLib] --> T[ToCslib]
  U --> P[Polynomial and control foundations]
  T --> P
  P --> F[Free programs / handlers / displays]
  P --> D[Dynamical systems / resumptions]
  D --> BD[Bounded machine execution]
  BD --> RC[Resumable chunks]
  RC --> IO[Lean IO driver]
  P --> I[ITrees and indexed polynomials]
  F --> S[Interaction shapes and strategies]
  S --> L[Lens two-party interaction]
  F --> L
  S --> C[Concurrent processes]
  P --> B[Interaction.Interface]
  B --> O[Open theory and syntax]
  B --> E[Execution primitives]
  D --> E
  O --> A[Execution assemblies]
  E --> A
  B --> OP[Open process models]
  C --> OP
  O --> OP
  D --> R[Realizability]
  R --> OR[Open.Realizability]
  OP --> OR
  I --> SF[Algebraic folds and scoped syntax]
  SF --> R
  SF --> EX[Optional examples]
  I --> EX
  IO --> EX
  EX --> CLI[Parliament executable]
  EX --> TEST[Regression and consumer tests]
```

PolyFun imports the `ToCslib` modules it needs explicitly, and `ToCslib` never imports PolyFun
(`scripts/check-modules.sh`).

`PolyFunFrontier/` is a separate Lake package on cslib-frontier's toolchain and pins. It requires
PolyFun by path and cslib-frontier by commit. It holds what needs cslib-frontier, and a module moves
into `PolyFun/` once the cslib-frontier modules it uses reach CSLib. Nothing outside it imports
`CslibFrontier` or `PolyFunFrontier`, and the root package never requires cslib-frontier
(`scripts/check-modules.sh`), so PolyFun's dependents never resolve it.
Within the nested package, `PFunctor/Free/Realization` interprets certified free programs as
uniformly clocked probabilistic Turing machines. `PFunctor/Free/Cost/QueryCount` identifies
cslib-frontier's query budgets with natural-number charge bounds. `Realizability/MultiTape` makes the deterministic
multi-tape maps a step class with products, sums, optional values, distributivity and polynomial
sizes. `Realizability/MultiTape/Loop` gives framed lists and unary numbers as the list and count
representations of the polynomial loops. `Realizability/Adequacy` proves that a polynomial run of
such a machine against a strict PPT handler is a probabilistic polynomial-time program.
`Realizability/Adequacy/Derivation` turns a derivation that follows a program into that statement
for the handled program. `Realizability/Adequacy/Sigma` derives the handler certificate and the
calls of such a run for an interface presented by finitely many kinds of request, from one strict
PPT procedure per kind.
`Realizability/Adequacy/Oracle` proves the
oracle form over cslib-frontier's word oracle interface, for runs that draw fair bits and read a
bounded prefix of each reply. `Realizability/Adequacy/OracleDerivation` gives that form to runs and
derivations over any interface, relabelled along a lens into the word oracle that reads a bounded
prefix of each reply. `Realizability/Adequacy/OracleCodec` builds that lens from a cslib-frontier
codec, so a typed program derived over its own interface is strict oracle PPT once lowered to words.
`Realizability/Adequacy/OracleClock` gives the clocked oracle interface, whose calls carry their
reply budget, and its lenses into the word oracle. `Realizability/Adequacy/OracleConverse` derives
the clocked loop of an oracle PPT machine over it, so every oracle PPT program has the law of a
derivation.
`IPFunctor/Scoped/PolyTime` uses this instance for local
computations denoted by typed terms. `ToCslibFrontier/` stages additions to cslib-frontier at the
paths they would have there, and imports only cslib-frontier, CSLib and Mathlib.

PolyFun's measure interpretations live beside the constructions they interpret, in `Measure`
companions: an area's main measure module is `<area>/Measure.lean`, and its other measure
modules are in `<area>/Measure/`. The Mathlib lemmas they need are staged in
`ToCslib/MeasureTheory/` and `ToCslib/Probability/`, in paths that mirror Mathlib's; see
[probability](../guides/probability.md).

PolyFun and `ToCslib` import the CSLib module that owns each reused
declaration instead of declaring a local copy: `PolyFun.PFunctor.Basic`
re-exports `Cslib.Foundations.Data.PFunctor.Basic`,
`ToCslib.Data.PFunctor.Free.Basic` re-exports
`Cslib.Foundations.Data.PFunctor.Free.Fold`, and `PolyFun.PFunctor.Free.Basic`
re-exports `Cslib.Foundations.Data.PFunctor.Free.W`. `import Cslib` therefore
elaborates together with `import PolyFun` and `import ToCslib`;
[`CslibCoImport.lean`](../../PolyFunTest/ModuleAPI/CslibCoImport.lean) imports
each owning module together with the modules that build on it.

`Interaction/TwoParty/Lens/` builds on `Basic`'s generic syntax, strategies, and
runner and the `PFunctor.FreeM` path/append/replicate layer. `Signature` and
`Syntax` supply ownership and uniform slots; `Strategy` derives execution;
`Compose`, `Iterate`, `PublicCoin`, and `Swap` supply its operations and laws.
The only old two-party dependency is the `Role` vocabulary. The old
`TwoParty/*.lean` API remains unchanged for reference and later removal;
there are no aliases between the APIs. Multiparty, concurrent, and open-system
modules do not depend on the new lens API.

`PFunctor/Free/Path/AppendAlong.lean` imports `Path.lean` and adds generic
product transports, constructor equations, and identity projection. `Path.lean`
does not import this helper. Runtime replication laws extend `Free/Replicate.lean`.

`Interaction.Interface` exposes `Interaction.Interface` and
`Interaction.PortBoundary`. Runtime declarations use `Interaction.Execution`;
composition, open-process, and observation declarations use `Interaction.Open`.
`Interaction/Open/Categorical/` uses `Interaction.Open.Categorical` and imports only Mathlib's
monoidal categories; no other `Interaction/Open/` module imports it.
The explicit `Open.Realizability` bridge connects open processes to realizability.
Nothing under `PFunctor/` or `ITree/` depends on `Realizability/`.

`ToCslib` imports no module of core's `Std.WP`, `Std.Do`, or `Std.Tactic.Do`; the other libraries
may. The [core program-logic rules](../guides/program-logic.md#core-program-logic-rules) govern
interpretation instances and `@[spec]` registrations.
Every Lean source uses module mode; see [public APIs](../development/module-api.md)
for imports, transparency, and exposed reducer bodies.

## Supporting files

- `docs/`: tutorials, guides, reference, and contributor documentation.
- `scripts/`: recurring validation and generation workflows.
- `.github/workflows/`: build, test, lint, axiom, documentation, and release checks.
- `test/DocumentationConsumer/`: a separate Lake consumer of the public tutorial and interaction APIs.
- `test/ParliamentConsumer/`: a separate Lake consumer of the Parliament public API.

See [generated files](../development/generated-files.md) before changing an
umbrella, and [PolyFun and VCVio](../guides/polyfun-and-vcvio.md) before adding
an interpretation whose meaning depends on cryptographic semantics.
