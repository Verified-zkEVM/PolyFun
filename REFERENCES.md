# References

This file centralizes the public external references cited in module
docstrings across `PolyFun/`. When adding a new citation in shared docs,
prefer linking here instead of duplicating partial citations inline.

## Finite partitions

Mathlib supplies the finite partition type, its finite universe, and the recurrence for Stirling numbers of the second kind. The local enumeration proves that the partitions of `Fin n` into `k` parts have this cardinality. [Finpartitions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Partition/Finpartition.lean) · [Stirling numbers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Enumerative/Stirling.lean)

## Foundational citations

### HS00 — Hancock and Setzer, *Interactive programs in dependent type theory*

Peter Hancock and Anton Setzer.
*Interactive Programs in Dependent Type Theory*.
In *Computer Science Logic, 14th Annual Conference of the EACSL*, 2000.

Recursion over interaction interfaces; the free interaction structure on
a polynomial container; command/response interfaces with embedded
observation modes. Companion paper: *Interactive programs and weakly
final coalgebras in dependent type theory* (FOSAD III, 2005).

Used in: `PolyFun/PFunctor/Free/Path.lean`, `PolyFun/PFunctor/Trace.lean`,
`PolyFun/Interaction/Basic/TypeTree.lean`,
`PolyFun/Interaction/Basic/Telescope.lean`,
`PolyFun/Interaction/Multiparty/Core.lean`.

### AGHMM15 — Altenkirch, Ghani, Hancock, McBride, Morris, *Indexed Containers*

Thorsten Altenkirch, Neil Ghani, Peter Hancock, Conor McBride, and
Peter Morris.
*Indexed Containers*.
*Journal of Functional Programming* 25, e5, 2015.
DOI: <https://doi.org/10.1017/S095679681500009X>

Containers, indexed containers, and interaction structures. The
foundational result that polynomial functors / containers represent
strictly-positive datatypes.

Used in: `PolyFun/PFunctor/Free/Path.lean`,
`PolyFun/Interaction/Basic/TypeTree.lean`, `PolyFun/IPFunctor/Nested.lean`.

### AAG05 — Abbott, Altenkirch, Ghani, *Containers: constructing strictly positive types*

Michael Abbott, Thorsten Altenkirch, and Neil Ghani.
*Containers: Constructing Strictly Positive Types*.
*Theoretical Computer Science* 342(1), pp. 3–27, 2005.
DOI: <https://doi.org/10.1016/j.tcs.2005.06.002>

Containers (shapes and positions) and the closure of container functors under initial
algebras: the least fixed point of a container in one of its parameters is again a container,
whose shapes are the W-trees of the shape polynomial and whose positions are paths to the
elements.

Used in: `PolyFun/IPFunctor/Nested.lean`.

### Atk09 — Atkey, *Parameterised notions of computation*

Robert Atkey.
*Parameterised Notions of Computation*.
*Journal of Functional Programming* 19(3–4), pp. 335–376, 2009.
DOI: <https://doi.org/10.1017/S095679680900728X>

Indexed (parameterised) monads, whose bind threads a pre- and post-state
index. PolyFun's indexed free monads over `IPFunctor` instantiate this
interface.

Used in: `PolyFun/Control/Monad/Indexed.lean`, `PolyFun/IPFunctor/Basic.lean`,
`PolyFun/IPFunctor/Free/Basic.lean`.

### ACU15 — Altenkirch, Chapman, Uustalu, *Monads need not be endofunctors*

Thorsten Altenkirch, James Chapman, and Tarmo Uustalu.
*Monads Need Not Be Endofunctors*.
*Logical Methods in Computer Science* 11(1:3), 2015.
DOI: <https://doi.org/10.2168/LMCS-11(1:3)2015>

Relative monads, whose unit and extension compare objects through a functor `J` instead of
requiring an endofunctor. The motivating example is the untyped lambda calculus over finite sets
of variables, a relative monad over the inclusion of finite cardinals in sets. PolyFun's scoped
terms are the typed version of this example, over the variable families of contexts.

Used in: `PolyFun/Control/Monad/Relative.lean`, `PolyFun/IPFunctor/Scoped/Relative.lean`.

### NS24 — Niu and Spivak, *Polynomial Functors*

Nelson Niu and David I. Spivak.
*Polynomial Functors: A Mathematical Theory of Interaction*.
Cambridge University Press, London Mathematical Society Lecture Note
Series 498, 2025 (DOI 10.1017/9781009576734; preprint: arXiv:2312.00990).
Result numbers and pages cited across PolyFun refer to arXiv v2 (August 2024);
the print edition numbers some Chapter 8 results differently.

The polynomial-functor calculus, charts, lenses, the composition product,
the free-monad / cofree-comonad pairing, and the slogan "pattern runs on
matter". (The pairing is the module structure of Libkind–Spivak below, not
an adjunction; PolyFun formalizes `LawfulMonad (FreeM P)` and
`LawfulComonad (CofreeC F)` separately.)

Used in: `PolyFun/PFunctor/Trace.lean`, `PolyFun/PFunctor/Free/Path.lean`,
`PolyFun/PFunctor/Derivative.lean`,
the lens category and its structure (`PolyFun/PFunctor/Category.lean`,
`PolyFun/PFunctor/Lens/Yoneda.lean`, `PolyFun/PFunctor/Lens/Universal.lean`,
`PolyFun/PFunctor/Lens/Coherence.lean`, `PolyFun/PFunctor/Category/Monoidal.lean`, `PolyFun/PFunctor/Lens/MonoEpi.lean`,
`PolyFun/PFunctor/Category/MonoEpi.lean`,
`PolyFun/PFunctor/Lens/Coclosure.lean`, `PolyFun/PFunctor/Category/Coclosure.lean`,
`PolyFun/PFunctor/Equiv/Special.lean`,
`PolyFun/PFunctor/Lens/Basic.lean`, `PolyFun/PFunctor/Lens/Composite.lean`,
`PolyFun/PFunctor/Lens/Distributivity.lean`, `PolyFun/PFunctor/Lens/Duoidal.lean`,
`PolyFun/PFunctor/Lens/Factorization.lean`, `PolyFun/PFunctor/Lens/State.lean`,
`PolyFun/PFunctor/Equiv/Basic.lean`), the Ch. 5 and §4.5 constructions
(`PolyFun/PFunctor/Adjunctions.lean`, `PolyFun/PFunctor/CartesianClosed.lean`,
`PolyFun/PFunctor/InternalHom.lean`), the dynamical-systems layer in
`PolyFun/PFunctor/Dynamical/` (Ch. 4, §7.1.5), comonoids and retrofunctors
(`PolyFun/PFunctor/Comonoid.lean`, `PolyFun/PFunctor/Comonoid/`; Ch. 7, §8.2.4),
the cofree comonoid (`PolyFun/PFunctor/Cofree/`; Ch. 8),
`PolyFun/PFunctor/SubstMonoid.lean`, `PolyFun/Interaction/Basic/TypeTree.lean`,
`PolyFun/Interaction/Basic/Telescope.lean`,
`PolyFun/Interaction/Interface.lean`, and
companion files in `PolyFun/Interaction/Open/`.

### LS25 — Libkind and Spivak, *Pattern runs on matter*

Sophie Libkind and David I. Spivak.
*Pattern runs on matter: the free monad monad as a module over the
cofree comonad comonad*.
Electronic Proceedings in Theoretical Computer Science 429 (2025), pp. 1–28.
DOI 10.4204/EPTCS.429.1; arXiv:2404.16321.

Free polynomial monads as terminating decision trees, with the
free-monad-as-module-over-cofree-comonad structure made explicit (a module
action, not an adjunction).

Used in: `PolyFun/PFunctor/SubstMonoid.lean`,
`PolyFun/PFunctor/Free/Path.lean`,
`PolyFun/PFunctor/PatternRunsOnMatter/`, and
`PolyFun/Realizability/Basic.lean`.

### AU16 — Ahman and Uustalu, *Directed containers as categories*

Danel Ahman and Tarmo Uustalu.
*Directed Containers as Categories*.
In *Mathematically Structured Functional Programming (MSFP 2016)*,
Electronic Proceedings in Theoretical Computer Science 207 (2016), pp. 89–98.
arXiv:1604.01187.

Directed containers, equivalently comonoids for the composition product of
polynomials, are the same as small categories; container morphisms between them
are cofunctors (retrofunctors). This is the result NS24 presents as Thm 7.28.

Used in: `PolyFun/PFunctor/Comonoid.lean`,
`PolyFun/PFunctor/Comonoid/Category.lean`.

### XZHHMPZ20 — Xia, Zakowski, He, Hur, Malecha, Pierce, Zdancewic, *Interaction Trees*

Li-yao Xia, Yannick Zakowski, Paul He, Chung-Kil Hur, Gregory Malecha,
Benjamin C. Pierce, and Steve Zdancewic.
*Interaction Trees: Representing Recursive and Impure Programs in Coq*.
*Proceedings of the ACM on Programming Languages* 4 (POPL),
Article 51, January 2020.
DOI: <https://doi.org/10.1145/3371087>

Coinductive interaction trees as the M-type of a one-step polynomial
functor; the strong / weak bisimulation framework; the iter combinator;
event-handler composition.

Used in: `PolyFun/ITree/Basic.lean`, `PolyFun/ITree/Bisim/Defs.lean`,
`PolyFun/ITree/Sim/Defs.lean`, `PolyFun/PFunctor/Free/Path.lean`.

### EO23 — Escardó and Oliva, *Higher-order games with dependent types*

Martín Escardó and Paulo Oliva.
*Higher-order games with dependent types*.
*Theoretical Computer Science* 974 (2023), 114111.
DOI: <https://doi.org/10.1016/j.tcs.2023.114111>

Games as type trees; selection-functor games; dependent moves and
strategies.

Used in: `PolyFun/PFunctor/Free/Path.lean`,
`PolyFun/Interaction/Basic/TypeTree.lean`.

### McB10 — McBride, *Ornamental Algebras, Algebraic Ornaments*

Conor McBride.
*Ornamental Algebras, Algebraic Ornaments*.
Manuscript, 2010.

Displayed algebras and the calculus of ornaments. The displayed-free
machinery in `PolyFun/PFunctor/Free/Displayed.lean` follows this
viewpoint.

Used in: `PolyFun/Interaction/Basic/TypeTree.lean`,
`PolyFun/PFunctor/Free/Displayed.lean` (implicit).

### DM14 — Dagand and McBride, *Transporting functions across ornaments*

Pierre-Évariste Dagand and Conor McBride.
*Transporting functions across ornaments*.
*Journal of Functional Programming* 24, e23, 2014.

The displayed-algebra/ornament correspondence used to manage indexed
data over polynomial substrates.

Used in: `PolyFun/Interaction/Basic/TypeTree.lean`.

### Abe26 — Aberlé, *Compositional Program Verification with Polynomial Functors*

Christian Aberlé.
*Compositional Program Verification with Polynomial Functors*.
arXiv:2604.01303, 2026.

Dependent polynomials over a base polynomial, their free displayed extension,
displayed handlers, and compositional verification applications.

Used in: `PolyFun/PFunctor/Display/`,
`PolyFun/Realizability/Basic.lean`.

### Spi12 — Spivak, *Functorial data migration*

David I. Spivak.
*Functorial Data Migration*.
*Information and Computation*, 217:31–51, 2012.

Schemas as structured descriptions whose instances carry data; the
schema/context distinction underlies node-context schemas.

Used in: `PolyFun/Interaction/Basic/Node.lean`.

### FKKKW26 — Farshim, Karvonen, Knispel, Kohlweiss, Wadler, *UC, Categorically*

Pooya Farshim, Martti Karvonen, André Knispel, Markulf Kohlweiss, and
Philip Wadler.
*UC, Categorically: Rigorous Diagrammatic Proofs*.
Cryptology ePrint Archive, [Report 2026/1605](https://eprint.iacr.org/2026/1605);
[arXiv:2608.04521](https://arxiv.org/abs/2608.04521), 2026.

A categorical account of static/simple universal composability in which
computational indistinguishability is an equivalence on resources closed
under sequential and parallel composition. It supplies the external
instantiation contract tracked in `docs/guides/open-systems.md`; probability and
efficiency remain downstream obligations.

Used in: `docs/guides/open-systems.md`, `PolyFun/Interaction/Open/GlobalSubroutine.lean`,
`PolyFun/Interaction/Open/SecureEmulation.lean`, `PolyFun/Interaction/Open/Indist.lean`,
`PolyFun/Interaction/Open/Converter.lean`,
`PolyFun/Interaction/Open/Categorical/Backdoor.lean`,
`PolyFun/Interaction/Open/Categorical/SecureEmulation.lean`.

### BK22 — Broadbent and Karvonen, *Categorical composable cryptography*

Anne Broadbent and Martti Karvonen.
*Categorical Composable Cryptography*.
Foundations of Software Science and Computation Structures (FoSSaCS),
LNCS 13242, pp. 161–183, 2022.
DOI: <https://doi.org/10.1007/978-3-030-99253-8_9>; arXiv:2105.05949.
Extended version: *Categorical composable cryptography: extended version*,
*Logical Methods in Computer Science* 19(4), article 30, 2023.
DOI: <https://doi.org/10.46298/lmcs-19(4:30)2023>; arXiv:2208.13232.

Formalizes the simulation paradigm of cryptography in category theory: protocols secure against
abstract attacks form a symmetric monoidal category, an abstract model of composable security
definitions. FKKKW26 continues this program for UC, though neither theory is an instance of the
other.

Used in: `PolyFun/Interaction/Open/Categorical/SecureEmulation.lean`.

### CGHR21 — Capucci, Gavranović, Hedges, Rischel, *Towards foundations of categorical cybernetics*

Matteo Capucci, Bruno Gavranović, Jules Hedges, and Eigil Fjeldgren Rischel.
*Towards Foundations of Categorical Cybernetics*.
Applied Category Theory (ACT 2021), EPTCS 372, pp. 235–248, 2022.
DOI: <https://doi.org/10.4204/EPTCS.372.17>; arXiv:2105.06332.

Defines the bicategories `Para` of parametrised and `CoPara` of coparametrised morphisms
(Remark 4): a coparametrised morphism `X → Y` is an object `M` and a morphism `X → M ⊗ Y`, and
a 2-cell post-composes with a map of coparameters. Backdoored morphisms are coparametrised
morphisms, with the coparameter on the right.

Used in: `PolyFun/Interaction/Open/Categorical/Backdoor.lean`,
`PolyFun/Interaction/Open/Categorical/SecureEmulation.lean`.

### Can20 — Canetti, *Universally Composable Security*

Ran Canetti.
*Universally Composable Security*.
*Journal of the ACM* 67(5), article 28, 2020;
[full version, ePrint 2000/067](https://eprint.iacr.org/2000/067).

The reference treatment of universal composability. Its runtime notion bounds a
machine's steps by a function of its net import: the credit carried by the
messages it receives, minus the credit it passes on. `ImportBounded` is a ledger
shape of that notion on reactive networks: packet credit stands in for import, and
there is no security parameter, polynomial-time class, or caller/subroutine
distinction. For linear bounds it is a conservation certificate.

Used in: `PolyFun/Interaction/Execution/ReactiveNetwork/Import.lean`,
`docs/guides/open-systems.md`.

### CJSV22 — Canetti, Jain, Swanberg, Varia, *End-to-End Secure Messaging*

Ran Canetti, Palak Jain, Marika Swanberg, and Mayank Varia.
*Universally Composable End-to-End Secure Messaging*.
CRYPTO 2022, pp. 3–33.
DOI: <https://doi.org/10.1007/978-3-031-15979-4_1>;
[full version, ePrint 2022/376](https://eprint.iacr.org/2022/376), revised 2023.

A modular UC analysis of secure messaging with momentary state compromise
and recovery through protocol-specific key evolution. It motivates the
compromise/refresh vocabulary and snapshot projections; PolyFun's bookkeeping
and projection interfaces alone establish no cryptographic guarantees.

Used in: `PolyFun/Interaction/Open/MomentaryCorruption.lean`,
`PolyFun/Interaction/Open/Leakage.lean`.

### CSV19 — Canetti, Stoughton, Varia, *EasyUC*

Ran Canetti, Alley Stoughton, and Mayank Varia.
*EasyUC: Using EasyCrypt to Mechanize Proofs of Universally Composable
Security*.
IEEE Computer Security Foundations Symposium (CSF), pp. 167–183, 2019.
DOI: <https://doi.org/10.1109/CSF.2019.00019>; ePrint 2019/582.

An EasyCrypt realization of a restricted UC model and a composed secure
messaging case study. Its experience with routing boilerplate and the mismatch
between procedure calls and coroutine communication informs the typed-boundary
and control-transfer requirements in the UC audit.

Used in: `docs/guides/open-systems.md`.

### KTR20 — Küsters, Tuengerthal, Rausch, *The IITM Model*

Ralf Küsters, Max Tuengerthal, and Daniel Rausch.
*The IITM Model: A Simple and Expressive Model for Universal Composability*.
*Journal of Cryptology* 33, pp. 1461–1584, 2020.
DOI: <https://doi.org/10.1007/s00145-020-09352-1>.

A UC model with named tapes, explicit environmental boundedness, dummy
forwarding, and theorems relating networks of IITMs to single machines. It is
the main comparison point for the efficiency and addressing obligations that
PolyFun deliberately leaves to an instantiation.

Used in: `docs/guides/open-systems.md`.

### HARM+23 — Haselwarter et al., *SSProve*

Philipp G. Haselwarter, Exequiel Rivas, Antoine Van Muylder, Théo
Winterhalter, Carmine Abate, Nikolaj Sidorenco, Cătălin Hrițcu, Kenji
Maillard, and Bas Spitters.
*SSProve: A Foundational Framework for Modular Cryptographic Proofs in Coq*.
*ACM Transactions on Programming Languages and Systems* 45(3), 2023.
DOI: <https://doi.org/10.1145/3594735>; ePrint 2021/397.

Free-monad cryptographic packages, sequential and parallel composition, and
machine-checked algebraic package laws connected to a probabilistic relational
program logic.

Used in: `docs/guides/open-systems.md`, `PolyFun/PFunctor/Handler/Stateful/Link.lean`.

### LS25-N — Larsen and Schürmann, *Nominal State-Separating Proofs*

Markus Krabbe Larsen and Carsten Schürmann.
*Nominal State-Separating Proofs*.
IEEE Computer Security Foundations Symposium (CSF), 2025; ePrint 2025/598.

A nominal extension of SSProve in which packages receive local state-name
spaces and composition automatically avoids capture. It makes explicit the
modularity cost of globally named mutable state.

Used in: `docs/guides/open-systems.md`.

### PKWC24 — Patrignani, Künnemann, Wahby, Cecchetti, *Universal Composability Is Robust Compilation*

Marco Patrignani, Robert Künnemann, Riad S. Wahby, and Ethan Cecchetti.
*Universal Composability Is Robust Compilation*.
*ACM Transactions on Programming Languages and Systems* 46(4), Article 13,
pp. 1–64, 2024. DOI: <https://doi.org/10.1145/3698234>;
arXiv:1910.08634.

An axiomatic comparison between UC and robust compilation, including explicit
interface and composition requirements and mechanized symbolic case studies.

Used in: `docs/guides/open-systems.md`.

### MR11 — Maurer and Renner, *Abstract Cryptography*

Ueli Maurer and Renato Renner.
*Abstract Cryptography*.
Innovations in Computer Science (ICS 2011), Tsinghua University Press,
pp. 1–21, 2011. URL: <https://crypto.ethz.ch/publications/files/MauRen11.pdf>.

Constructive cryptography: a protocol constructs a resource from another when a
converter attached to the ideal resource's adversary interface makes it
indistinguishable from the real one. Converter emulation in
`PolyFun/Interaction/Open/Converter.lean` has this shape over an abstract
indistinguishability; the security notions remain downstream.

Used in: `PolyFun/Interaction/Open/Converter.lean`, `docs/guides/open-systems.md`.

### JSV96 — Joyal, Street, Verity, *Traced monoidal categories*

André Joyal, Ross Street, and Dominic Verity.
*Traced monoidal categories*.
*Mathematical Proceedings of the Cambridge Philosophical Society* 119(3),
pp. 447–468, 1996. DOI: <https://doi.org/10.1017/S0305004100074338>.

The axioms of a trace on a symmetric monoidal category: naturality, dinaturality,
vanishing, superposing and yanking. `OpenTheory.IsTraced` states some
boundary-indexed analogues for `wire` and is not claimed to be a trace in this
sense. In a traced category these axioms give the counterpart of the
`par`/`wire` interchange law that parallel composition of converter emulations
needs and that the `OpenTheory` ladder does not state.

Used in: `PolyFun/Interaction/Open/OpenTheory.lean`,
`PolyFun/Interaction/Open/Converter.lean`.

### FGMPS07 — Foster, Greenwald, Moore, Pierce, Schmitt, *Combinators for bidirectional tree transformations*

J. Nathan Foster, Michael B. Greenwald, Jonathan T. Moore,
Benjamin C. Pierce, and Alan Schmitt.
*Combinators for Bidirectional Tree Transformations: A Linguistic
Approach to the View-Update Problem*.
*ACM Transactions on Programming Languages and Systems* 29, 3,
Article 17, May 2007.

Lenses; the bidirectional-transformation calculus that the polynomial
lens layer in `PolyFun/PFunctor/Lens/` makes dependent.

Used in: `PolyFun/PFunctor/Lens/State.lean`,
`PolyFun/PFunctor/Lens/Basic.lean`.

### KI15 — Kiselyov and Ishii, *Freer Monads, More Extensible Effects*

Oleg Kiselyov and Hiromi Ishii.
*Freer Monads, More Extensible Effects*.
In *Proceedings of the 2015 ACM SIGPLAN Symposium on Haskell*, pp. 94–105, 2015.
DOI: <https://doi.org/10.1145/2804302.2804319>

The freer monad over a signature of operations that need not be a functor, with handlers
that interpret one effect and leave the others.

Used in: `docs/guides/functional-programming.md`.

### Swi08 — Swierstra, *Data types à la carte*

Wouter Swierstra.
*Data types à la carte*.
*Journal of Functional Programming* 18(4), pp. 423–436, 2008.
DOI: <https://doi.org/10.1017/S0956796808006758>

Signatures as coproducts of functors, an interpreter for each summand, and a class that
finds the injection of a summand into a sum.

Used in: `docs/guides/functional-programming.md`.

## Realizability citations

The realizability layer in `PolyFun/Realizability/` recombines pieces owned by
four separate communities; these are the canonical sources for each. No single
source states the combination — a machine realization whose *structure maps* are
constrained by an abstract predicate — so the layer's docstrings cite the
ingredients rather than claiming a name for the whole.

### AM74 — Arbib and Manes, *Machines in a category*

Michael A. Arbib and Ernest G. Manes.
*Machines in a Category: An Expository Introduction*.
*SIAM Review* 16(2):163–192, 1974.
DOI: <https://doi.org/10.1137/1016026>

A machine in an arbitrary category as an initialization / transition / readout
triple, and its induced behaviour. The `expose` / `update` / readout triple of a
`DynComputation` is an Arbib–Manes machine for the one-step polynomial functor;
what the realizability layer adds is that the structure maps must lie in a
distinguished class. Companion sources for "realization is universal": Goguen
1972/73 and Naudé, *Universal realization*, JCSS 19(3), 1979.

Used in: `PolyFun/Realizability/Basic.lean`.

### AMMS13 — Adámek, Milius, Moss, Sousa, *Well-pointed coalgebras*

Jiří Adámek, Stefan Milius, Lawrence S. Moss, and Lurdes Sousa.
*Well-Pointed Coalgebras*.
*Logical Methods in Computer Science* 9(3), 2013.
arXiv:1305.0576

The coalgebraic use of the word *realization*: a pointed coalgebra realizes the
corresponding element of the terminal coalgebra, and the well-pointed coalgebras
are exactly the minimal realizations. This is the realizability predicate of
`PolyFun/Realizability/` with the admissibility constraint removed.

Used in: `PolyFun/Realizability/Basic.lean`.

### PR89 — Pnueli and Rosner, *On the synthesis of a reactive module*

Amir Pnueli and Roni Rosner.
*On the Synthesis of a Reactive Module*.
In *Principles of Programming Languages* (POPL), 1989.
DOI: <https://doi.org/10.1145/75277.75293>

*Realizability* as the existence of a finite-state machine meeting a
specification — the reading recovered by `StepClass.finite`, for which
`IsFiniteStateRealizable` is provided as the community's name. Ancestor: Church,
*Applications of recursive arithmetic to the problem of circuit synthesis*, 1963.

Used in: `PolyFun/Realizability/Instances.lean`.

### Uus15 — Uustalu, *Stateful runners of effectful computations*

Tarmo Uustalu.
*Stateful Runners of Effectful Computations*.
*Mathematical Foundations of Programming Semantics* XXXI,
*Electronic Notes in Theoretical Computer Science* 319:403–421, 2015.
DOI: <https://doi.org/10.1016/j.entcs.2015.12.024>

A stateful runner of `T`-computations is exactly a comodel, i.e. a coalgebra of
the corresponding comonad. This is why a `p`-coalgebra with state `S` *is* a way
of running every `FreeM p` program in `S`, and hence why realizability is a
statement about coalgebras. See also Katsumata, Rivas, and Uustalu,
*Interaction laws of monads and comonads*, LICS 2020 (arXiv:1912.13477).

Used in: `PolyFun/Realizability/Basic.lean`.

### PM15 — Petcher and Morrisett, *The Foundational Cryptography Framework*

Adam Petcher and Greg Morrisett.
*The Foundational Cryptography Framework*.
In *Principles of Security and Trust* (POST/ESOP), LNCS 9036, 2015.
arXiv:1410.3735

Security definitions parameterized by an *admissibility predicate* naming the
class of allowed adversaries, over a free-monad-shaped computation type. This is
the design precedent for taking the resource bound as a predicate on the
implementation rather than as a measure on runs, and the source of the
`admissible` / `_mem` vocabulary used throughout the layer.

Used in: `PolyFun/Realizability/StepClass.lean`.

### Blum67 — Blum, *A machine-independent theory of complexity*

Manuel Blum.
*A Machine-Independent Theory of the Complexity of Recursive Functions*.
*Journal of the ACM* 14(2):322–336, 1967.
DOI: <https://doi.org/10.1145/321386.321395>

Complexity measures axiomatized rather than fixed, with a complexity class as
"there exists a program from an enumeration satisfying a resource predicate" —
the same existential shape as `IsRealizableBy`, but quantifying over a Gödel
numbering of programs rather than over machines with constrained structure maps.

Used in: `PolyFun/Realizability/Basic.lean`.

### FKR20 — Forster, Kunze, Roth, *The weak call-by-value λ-calculus is reasonable for both time and space*

Yannick Forster, Fabian Kunze, and Marc Roth.
*The Weak Call-By-Value λ-Calculus is Reasonable for Both Time and Space*.
*Proceedings of the ACM on Programming Languages* 4(POPL), January 2020
(47th ACM SIGPLAN Symposium on Principles of Programming Languages).
DOI: <https://doi.org/10.1145/3371095>

The number of β-steps of the weak call-by-value λ-calculus L is a reasonable
time measure. The cost language D prices its steps as in L: one unit per
β-step, extended with primitive operations and the calls of an interface.

Used in: `PolyFun/IPFunctor/Scoped/CostD/Syntax.lean`,
`PolyFun/IPFunctor/Scoped/CostD/Semantics.lean`,
`PolyFun/IPFunctor/Scoped/CostD/Cost.lean`.

### HUM13 — Hofheinz, Unruh, Müller-Quade, *Polynomial Runtime and Composability*

Dennis Hofheinz, Dominique Unruh, and Jörn Müller-Quade.
*Polynomial Runtime and Composability*.
*Journal of Cryptology* 26(3):375–441, 2013.
DOI: <https://doi.org/10.1007/s00145-012-9127-4>

Polynomial runtime for reactive, interactive machines, where the bound must
survive composition with the environment and other machines. Input-relative certificates
in `ReactiveNetwork/InputRelative.lean` bound a node's work by the input it
consumes. PolyFun composes them only under a gain law (`SmallGain`), and the
ping-pong network (`feedback_work_unbounded`) shows that without one they do not
compose across feedback.

Used in: `docs/guides/realizability.md`, `docs/guides/open-systems.md`,
`PolyFun/Interaction/Execution/ReactiveNetwork/InputRelative.lean`.

### GHP09 — Ghani, Hancock, Pattinson, *Representations of stream processors*

Neil Ghani, Peter Hancock, and Dirk Pattinson.
*Representations of Stream Processors Using Nested Fixed Points*.
*Logical Methods in Computer Science* 5(3:9), 2009.
arXiv:0905.4813

Continuous and computable functions on final coalgebras represented by an
alternating `νX.μY.` fixpoint — a machine whose individual steps are finite
well-founded programs. This is the known special case of admissible
realizability at the class "given by a finite `FreeM` term".

Used in: `PolyFun/Realizability/Basic.lean`.

## Cost-grading and double-category citations

### Kat14 — Katsumata, *Parametric effect monads and semantics of effect systems*

Shin-ya Katsumata.
*Parametric Effect Monads and Semantics of Effect Systems*.
In *Proceedings of the 41st ACM SIGPLAN-SIGACT Symposium on Principles of Programming
Languages* (POPL), pp. 633–645, 2014.
DOI: <https://doi.org/10.1145/2535838.2535846>

Monads graded by a preordered monoid, where the grade of a sequence is the product of the grades.
A cost grading of a category grades the morphisms of a category in the same way, by an additive
monoid of grades with an overhead grade per composite.

Used in: `PolyFun/Complexity/CostGrading/Basic.lean`.

### Ehr63 — Ehresmann, *Catégories structurées*

Charles Ehresmann.
*Catégories structurées*.
*Annales scientifiques de l'École Normale Supérieure* (3) 80:349–426, 1963.
DOI: <https://doi.org/10.24033/asens.1125>

Double categories: objects, vertical and horizontal arrows, and squares that paste in both
directions.

Used in: `ToCslib/CategoryTheory/DoubleCategory/Thin.lean`.

### GP99 — Grandis and Paré, *Limits in double categories*

Marco Grandis and Robert Paré.
*Limits in Double Categories*.
*Cahiers de topologie et géométrie différentielle catégoriques* 40(3):162–220, 1999.
<http://www.numdam.org/item/CTGDC_1999__40_3_162_0/>

The standard reference for the definitions and laws of double categories used in the thin case.

Used in: `ToCslib/CategoryTheory/DoubleCategory/Thin.lean`.

### BS76 — Brown and Spencer, *Double groupoids and crossed modules*

Ronald Brown and Christopher B. Spencer.
*Double Groupoids and Crossed Modules*.
*Cahiers de topologie et géométrie différentielle catégoriques* 17(4):343–362, 1976.
<http://www.numdam.org/item/CTGDC_1976__17_4_343_0/>

The double category of commutative squares of a category.

Used in: `ToCslib/CategoryTheory/DoubleCategory/Thin.lean`.

## Polynomial-functor and container citations

### GK13 — Gambino and Kock, *Polynomial functors and polynomial monads*

Nicola Gambino and Joachim Kock.
*Polynomial Functors and Polynomial Monads*.
*Mathematical Proceedings of the Cambridge Philosophical Society* 154(1),
pp. 153–192, 2013.
DOI: <https://doi.org/10.1017/S0305004112000394>

Polynomial functors over a locally cartesian closed category as composites
`Σ_t ∘ Π_p ∘ s*` of the adjoint triple along the maps of a diagram `I ← E → D → J`,
and the distributive law of `Π` over `Σ` (Lemma 2.3).

Used in: `PolyFun/PFunctor/Slice.lean`, `PolyFun/PFunctor/NaturalModel.lean`.

### Web15 — Weber, *Polynomials in categories with pullbacks*

Mark Weber.
*Polynomials in Categories with Pullbacks*.
*Theory and Applications of Categories* 30(16), pp. 533–598, 2015.

Polynomials and their distributivity pullbacks in a category with pullbacks, without
assuming local cartesian closure.

Used in: `PolyFun/PFunctor/Slice.lean`.

### Awo18 — Awodey, *Natural models of homotopy type theory*

Steve Awodey.
*Natural Models of Homotopy Type Theory*.
*Mathematical Structures in Computer Science* 28(2), pp. 241–286, 2018.
DOI: <https://doi.org/10.1017/S0960129516000268>

A universe as a representable map `u : Ũ → U`, with the type formers Σ and Π given by
cartesian maps of polynomials into its polynomial `P_u`.

Used in: `PolyFun/PFunctor/Slice.lean`, `PolyFun/PFunctor/NaturalModel.lean`.

### AAGM04 — Abbott, Altenkirch, Ghani, McBride, *Constructing polymorphic programs with quotient types*

Michael Abbott, Thorsten Altenkirch, Neil Ghani, and Conor McBride.
*Constructing Polymorphic Programs with Quotient Types*.
In *Mathematics of Program Construction (MPC 2004)*, LNCS 3125, pp. 2–15, 2004.
DOI: <https://doi.org/10.1007/978-3-540-27764-4_2>

Quotient containers: a container with a group of symmetries of the directions at each
position, whose extension identifies a family of directions with its composite with a
symmetry.

Used in: `PolyFun/PFunctor/Free/Quotient.lean`.

### CDMM10 — Chapman, Dagand, McBride, Morris, *The gentle art of levitation*

James Chapman, Pierre-Évariste Dagand, Conor McBride, and Peter Morris.
*The Gentle Art of Levitation*.
In *Proceedings of the 15th ACM SIGPLAN International Conference on Functional
Programming (ICFP 2010)*, pp. 3–14, 2010.
DOI: <https://doi.org/10.1145/1863543.1863547>

A universe of descriptions of inductive types, closed under its own description. The
codes of signatures in `PolyFun/PFunctor/Free/Code.lean` are descriptions of this kind
for program-tree signatures.

Used in: `PolyFun/PFunctor/Free/Code.lean`.

### McB01 — McBride, *The derivative of a regular type is its type of one-hole contexts*

Conor McBride.
*The Derivative of a Regular Type is its Type of One-Hole Contexts*.
Manuscript, 2001.

The type of one-hole contexts of a regular type, computed by the rules of differential
calculus.

Used in: `PolyFun/PFunctor/Derivative.lean`, `PolyFun/PFunctor/Free/Context.lean`.

### AAGM03 — Abbott, Altenkirch, Ghani, McBride, *Derivatives of containers*

Michael Abbott, Thorsten Altenkirch, Neil Ghani, and Conor McBride.
*Derivatives of Containers*.
In *Typed Lambda Calculi and Applications (TLCA 2003)*, Lecture Notes in Computer Science,
pp. 16–30, 2003.
DOI: <https://doi.org/10.1007/3-540-44904-3_2>

The derivative of a container: its shapes are a shape with one of its positions, and its
positions are the other positions of that shape. The sum, product and chain rules hold for
containers.

Used in: `PolyFun/PFunctor/Derivative.lean`.

### McB08 — McBride, *Clowns to the left of me, jokers to the right*

Conor McBride.
*Clowns to the Left of me, Jokers to the Right (Pearl): Dissecting Data Structures*.
In *Proceedings of the 35th ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages
(POPL 2008)*, pp. 287–295, 2008.

The dissection of a container: a shape with one position singled out, the positions before it
holding one kind of value and those after it another. Moving the singled-out position one step is
the traversal of the container, and a dissection with nothing on one side is the derivative.

Used in: `PolyFun/PFunctor/Free/Measure/Finder.lean`.

### Gavranović, *TensorType*

In Bruno Gavranović's TensorType, a tensor's shape determines the indices of its entries.
Its Idris 2 morphism `BinTree.inorder` visits leaves and internal nodes in left–root–right order.
The Lean tutorial models this order with a polynomial lens and proves that each lookup in the
vector built by its recursive traversal returns the entry selected by the lens. [TensorType morphisms](https://github.com/bgavran/TensorType/blob/7715491df8a38e121489187f0a2383523af69d47/src/Data/Container/Base/Morphism/Instances.idr)
and [Lean traversal](Examples/Tutorials/TreeTensorTraversal.lean).

## Distributive-category citations

The closure structure a step class needs — finite products, finite coproducts, and
distributivity — is exactly a distributive category. These are the canonical
sources for the concept and for the complexity-theory vocabulary it replaces.

### Coc93 — Cockett, *Introduction to distributive categories*

J. Robin B. Cockett.
*Introduction to Distributive Categories*.
*Mathematical Structures in Computer Science* 3(3):277–307, 1993.
DOI: <https://doi.org/10.1017/S0960129500000232>

The definition: a category with finite products and binary coproducts in which the
canonical map has an inverse. Also the distributive / recognizable / extensive /
familial hierarchy, and the theorem that the distributive completion of a
cartesian category is its coproduct completion.

`PFunctor.StepClass.IsDistributive` axiomatizes the inverse direction; the
canonical (cogap) direction is derivable from products and sums alone and ships as
`StepClass.codistrib_mem`, so the two together give Cockett's axiom verbatim. Only
the binary case is required here. Compare
`Mathlib.CategoryTheory.IsCartesianDistributive`, which states the axiom in the
cogap orientation.

Used in: `PolyFun/Realizability/StepClass.lean`.

### CLW93 — Carboni, Lack, Walters, *Extensive and distributive categories*

Aurelio Carboni, Stephen Lack, and R. F. C. Walters.
*Introduction to Extensive and Distributive Categories*.
*Journal of Pure and Applied Algebra* 84(2):145–158, 1993.
DOI: <https://doi.org/10.1016/0022-4049(93)90035-R>

Disentangles distributivity from extensivity, which had been conflated. Includes
the nullary clause `0 ≅ A × 0` that full finite distributivity also demands and
that this layer deliberately omits, extensivity being a statement about pullbacks
that a class of resource-bounded functions has no business claiming.

Textbook companion: R. F. C. Walters, *Categories and Computer Science*,
Cambridge Computer Science Texts 28, CUP, 1991 — the treatment that made
distributive categories the CS-facing default.

Used in: `PolyFun/Realizability/StepClass.lean`.

### CF92 — Cockett and Fukushima, *About Charity*

J. Robin B. Cockett and Tom Fukushima.
*About Charity*.
Yellow Series Report 92/480/18, Department of Computer Science,
University of Calgary, 1992.

The internal language of distributive categories, as a programming language, and
the source of the reading this layer uses: distributivity is what makes *proof by
case analysis* available. `IsDistributive.elimCtx_mem` — case analysis in a
context — is that reading made into the working lemma. Companion:
Cockett and Spencer, *Strong categorical datatypes II: A term logic for
categorical programming*, TCS 139(1–2):69–113, 1995.

Used in: `PolyFun/Realizability/StepClass.lean`.

### CDGH12 — Cockett, Díaz-Boïls, Gallagher, Hrubeš, *Timed sets*

J. Robin B. Cockett, Joaquín Díaz-Boïls, Jonathan Gallagher, and Pavel Hrubeš.
*Timed Sets, Functional Complexity, and Computability*.
*Electronic Notes in Theoretical Computer Science* 286:117–137, 2012 (MFPS XXVIII).
DOI: <https://doi.org/10.1016/j.entcs.2012.08.009>

Categories of timed sets modulo a complexity order form distributive restriction
categories, with PTIME and LOGSPACE as worked examples. The closest existing
statement that a complexity class *is* a distributive category, and hence the
nearest prior art for treating a resource-bounded function class as one.

Used in: `docs/guides/realizability.md`.

### CH08 — Cockett and Hofstra, *Introduction to Turing categories*

J. Robin B. Cockett and Pieter J. W. Hofstra.
*Introduction to Turing Categories*.
*Annals of Pure and Applied Logic* 156(2–3):183–209, 2008.
DOI: <https://doi.org/10.1016/j.apal.2008.04.005>

Axioms for when a class of total maps is the total-map subcategory of a Turing
category, instantiated at LINTIME, PTIME, and EXPTIME. This is the precedent for
presenting a complexity class as a cartesian category with a faithful functor to
`Set` — and, by omission, evidence that the coproduct and distributivity
requirements here are not inherited from that tradition: the Turing-category
axioms mention neither, using two disjoint points of a universal object as a
hand-rolled stand-in for `1 ⊕ 1`.

Companion: Cockett, Hofstra, and Hrubeš, *Total maps of Turing categories*,
ENTCS 308:129–146, 2014.

Used in: `docs/guides/realizability.md`.

### Clo99 — Clote, *Computation models and function algebras*

Peter Clote.
*Computation Models and Function Algebras*.
In *Handbook of Computability Theory* (E. R. Griffor, ed.),
Studies in Logic and the Foundations of Mathematics 140,
Elsevier, 1999, pp. 589–681.
DOI: <https://doi.org/10.1016/S0049-237X(99)80033-0>

The complexity-native vocabulary for a class of functions closed under
composition: a *function algebra*. Foundational instances: Cobham, *The intrinsic
computational difficulty of functions*, 1965 (FP by bounded recursion on
notation), and Bellantoni and Cook, *A new recursion-theoretic characterization of
the polytime functions*, Computational Complexity 2:97–110, 1992.

Function algebras are single-sorted, so branching enters as a *base function*
(`caseBit`, Bellantoni–Cook's `C`) and distributivity is invisible in that
tradition. Making the axiom visible is a consequence of this layer being
multi-sorted and representation-indexed.

Used in: `docs/guides/realizability.md`.

## Probability citations

### Pat08 — Patarin, *The "Coefficients H" Technique*

Jacques Patarin.
*The "Coefficients H" Technique*.
In *Selected Areas in Cryptography (SAC 2008)*, Lecture Notes in Computer Science 5381,
pp. 328–345, 2009.
DOI: <https://doi.org/10.1007/978-3-642-04159-4_21>

Bounds the distance between two interactions by comparing the probabilities of whole
transcripts: a lower bound on their ratio outside a set of bad transcripts, plus the probability
of a bad transcript.

Used in: `PolyFun/PFunctor/Free/Measure/Leaves.lean`.
