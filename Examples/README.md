# PolyFun examples

The tutorials and executable case study are intended to be read and edited. From the repository root:

```sh
lake build PolyFunExamples
lake env lean Examples/Tutorials/Requests.lean
```

| Module | What to explore |
|---|---|
| [Requests](Tutorials/Requests.lean) | The same dependent sequence of requests interpreted by two handlers |
| [Machines](Tutorials/Machines.lean) | A counter's state, outputs, trace, and composition of finite runs |
| [Indexed programs](Tutorials/IndexedPrograms.lean) | Two protocol phases, indexed sequencing, and forgetting indices |
| [Scoped programs](Tutorials/ScopedPrograms.lean) | Native polynomial syntax, capture-avoiding substitution, bounded loops, and proved let elimination |
| [An effectful scoped language](Tutorials/ScopedEffects.lean) | A sum of two binding signatures, an oracle query read call by value into a free program, adequacy under a handler that answers by a function, and terms without queries that give the same answer under every handler |
| [Scoped execution](Tutorials/ScopedExecution.lean) | Strict arithmetic/let/loop execution, all-input semantic correspondence and machine adapters |
| [Polymorphic scoped families](Tutorials/ScopedFamily.lean) | Finite syntax with changing type-parameter scopes, parameter renaming, and erasure preservation by generic traversal |
| [A lazy language with recursion](Tutorials/ScopedDomains.lean) | Continuous meanings of a binding signature, recursion as a least fixed point, a fundamental lemma relating the lazy meaning to a call-by-value evaluator, certified programs with a decoder into native results, a fuel-bounded evaluator that approximates the lazy meaning and certifies a recursive program, and adequacy for a call-by-name evaluator |
| [Size-indexed vectors](Tutorials/ScopedVectors.lean) | A two-level binding family over a type-level signature: checked heads, kept contexts, coercions between types of one shape with evidence `rfl`, the derived substitution laws, length-erased meanings related to a total evaluator, and certified evaluation on data at every size assignment |
| [Tree tensor reshaping](Tutorials/TreeTensorReshape.lean) | Gather entries from an all-node binary tree using a polynomial lens. The [walker](Tutorials/TreeTensorTraversal.lean) pushes each entry into one preallocated array. The reverse pass [accumulates weights](Tutorials/TreeTensorScatter.lean) and retains the buffer for repeated reads at tree positions. |
| [Derivative of a tree reshape](Tutorials/TreeTensorEuclidean.lean) | At each fixed tree shape, the reverse buffer returns the Hilbert adjoint of the derivative of the real-valued gather. |
| [Interaction trees](Tutorials/InteractionTrees.lean) | A counter over state events and ticks, run by the state corecursor and through handlers |
| [Parallel reports](Tutorials/ParallelReports.lean) | Independent sources and explicit joint-request interpretation order |
| [Versioned requests](Tutorials/VersionedRequests.lean) | Routed clients, retained traffic, and stale-write rejection |
| [Update policies](Tutorials/UpdatePolicies.lean) | All-response safety, allowed answers, and why safety is not progress |
| [Lazily sampled random oracle](Tutorials/LazyRandomOracle.lean) | A stateful handler that replays cached answers, one expectation rule per query, and the probability that two queries agree, computed as a fold over the source program |
| [Reviewable workflows](Tutorials/ReviewableWorkflows.lean) | Edit approval, source metadata, dependent certificates, and cursor navigation |
| [Fair work queues](Tutorials/FairWorkQueues.lean) | Fair service drains finite backlogs; valid executions can still starve |
| [Bounded controller](Tutorials/BoundedController.lean) | Two worker slots, finite-state realizability, and equivalent representations |
| [Sequential games](Tutorials/SequentialGames.lean) | Strategy profiles as deterministic samplers, Nash and subgame-perfect equilibrium over cursors, backward induction and Kuhn's theorem, and a four-coin bargaining game |
| [Lazy languages](Tutorials/LazyLanguages.lean) | Divergence, errors and lazy data kept apart, recursion as a least fixed point, lazy sequences of static length, recursive streams solved by productivity, decoding to native data through a fold, and domains computed from polymorphic types |

Use ordinary imports such as `import Examples.Tutorials.Requests`.
The Lake target is `PolyFunExamples`, so it can coexist with downstream
projects' `Examples` targets. No generic `Examples` umbrella is provided.
Neither `lake build` nor `import PolyFun` includes this optional library.
Repository validation builds, lints, tests, and audits these examples explicitly.

Start with the [first-program walkthrough](../docs/tutorials/first-program.md)
or the [indexed-program walkthrough](../docs/tutorials/indexed-programs.md).

## Parliament application

[Parliament](Parliament/README.md) combines indexed meeting inputs, certified
histories, a returning machine, and interchangeable memory/IO handlers. It exports
replayable journals and unapproved draft minutes for an explicitly bounded rule set.
Use `import Examples.Parliament` for the case-study API.

```sh
lake build polyfun-parliament
lake exe polyfun-parliament --help
```

Read the [runtime contract](Parliament/Docs/runtime.md) alongside the source.
The [execution guide](../docs/guides/execution.md#resumable-execution) explains
the generic driver reused by this application.

The [Parliament walkthrough](Parliament/Docs/walkthrough.md) follows the same
application through certified prefixes, safety, resumptions, interaction trees,
and a writer handler whose erasure preserves execution.
