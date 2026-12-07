# Sharp bounds for the Overfull Conjecture in graphs and multigraphs

This is the Lean 4 companion to the December 6, 2026 manuscript by Guantao Chen, Frederic Folz, and Songling Shan (v69). It includes their earlier simple-graph formalization. A proper edge coloring with $\Delta$ colors partitions the edges into $\Delta$ matchings. A subgraph $H$ with more than $\Delta\lfloor |V(H)|/2\rfloor$ edges is overfull and prevents such a coloring.

[Find a v69 theorem or check its hypotheses](verification/v69.md) · [Reproduce the checks](#reproduce-the-checks) · [Cite the release](CITATION.cff)

## Multigraph manuscript (v69, December 6)

The manuscript *Sharp bounds for the Overfull Conjecture in graphs and
multigraphs* counts each parallel edge separately. For maximum
multiplicity at most $r$, Theorem 1.1 uses the strict bound
$\Delta>r(2\lfloor(n-1)/8\rfloor-1)$, and Theorem 1.2 uses
$\Delta>r(2\lfloor n/10\rfloor-1)$ for regular graphs of either parity.
In both cases the minimum order is independent of $r$. The Lean development
follows the numbered results of the manuscript and their proofs. The
numbered statements differ mathematically only in Lemma 3.1. V64 counts each side of a bipartite core separately.
V69 counts distinct cores. Both [the v64 count](Overfull/V64CorePartCount.lean) and [the v69 partition](Overfull/V64CoresOfPartition.lean) are proved.
[Section-by-section coverage of v64 and v69](verification/v69.md)

The manuscript has 42 numbered theorems, propositions, lemmas, claims and corollaries. The Lean proofs cover the authors' results and both uses of the cited planar circuit decomposition theorem of Fleischner and Frank (Theorem 4.2). The [coverage table](verification/v69.md) names the external inputs to each proof.

For Section 13, Lean verifies the decisions and coloring certificates. The running-time theorems bound the steps of the assumed minimum-cut machine and count local operations such as table scans and arithmetic on binary integers. An end-to-end running-time bound for the executable would also require a proof connecting evaluation of the local code to those counts. [Cut algorithm hypothesis](Overfull/V69AlgorithmPrimitives.lean) · [Cost model](Overfull/V69AlgorithmWork.lean) · [Theorem 13.1](Overfull/V69AlgorithmComplete.lean)

**What is proved.** Theorem 1.3 (sharpness of both degree bounds) has an
unconditional proof with the common threshold $n_0=20$. Theorem 4.1
(boundary coloring or tight odd sets), Theorem 6.1 (five tight odd sets),
Theorem 1.2 and part (1) of Lemma 8.2 are proved from one cited result, the
theorem of Edmonds on the perfect matching polytope. Theorem 1.1, part (1)
of Theorem 1.4 and Claim 11.2 are proved from that theorem and the theorem
of Plantholt and Tipnis for multigraphs on ten vertices. The manuscript
cites both theorems. In Lean they are the explicit hypotheses
`EdmondsMatchingPolytopeTheorem` and `PlantholtTipnisTen`; they are stated
as propositions and are not proved. Among the tools of the main proof, Lean
proves Lemmas 2.1–2.4 (including bounded differences for general finite-range variables), Lemma 3.1
(partition into dense cores), Lemma 4.3 (compatible circuit decompositions
on five labels), Theorem 5.1 (prescribed palettes) with Lemma 5.8,
Lemma 7.1, Lemma 7.2 (regular completion), Lemma 8.1, part (2) of
Lemma 8.2, Lemma 9.1, and parts (1) and (4) of Theorem 10.1.
[Theorem 4.1 and the main theorems](Overfull/V64BoundaryAlternative.lean) ·
[Statement checks](checks/V64Statements.lean) ·
[Sharpness theorem](Overfull/V64SharpMain.lean) ·
[Balancing](Overfull/V64Balance.lean) ·
[Partition into cores](Overfull/V64CoresOfPartition.lean) ·
[Five labels](Overfull/V64FiveLabelsLemma.lean) ·
[Prescribed palettes](Overfull/V64PaletteTheorem.lean) ·
[Capacity augmentation](Overfull/V64CapacityAugmentation.lean) ·
[Regular completion](Overfull/V64RegularCompletion.lean) ·
[Sharpness constructions](Overfull/V64SharpPrescribedAttachments.lean)

**The proof of Theorem 4.1.** The declaration `boundary_alternative` proves
the statement of the manuscript by the argument of Section 4. Edmonds'
theorem gives a distribution on perfect matchings in which every edge has
probability $1/\Delta$. `exists_boundaryData` carries the hypotheses through
the detached graph $J^*$, the parity switch, the combined labels with the
estimates (4.3), the choice of the exceptional vertices and the partial
coloring of the crossing edges. The paths of the forest record $T_0$ pair
the odd labels. They give the augmented quotient $Q$ and its uncolored
remainder $H$, and both are Eulerian and admissible. If $H$ has no
compatible circuit decomposition, Lemma 4.3 gives the five tight odd sets
(`Valid.five_shore`). Otherwise the circuits of $H$ and the separate
circuits of the reserve colors receive the selected colors, the edges set
aside are returned, the parities are corrected along spanning trees of the
components of $Q_0$, the color classes are balanced by Lemma 2.1, and the
large links are restored (`Valid.boundaryColoring_of_decomposition`).
[Statement](Overfull/V64BoundaryStatement.lean) ·
[From the hypotheses to the crossing edges](Overfull/V64BoundaryMiddle.lean) ·
[The tight-set alternative](Overfull/V64BoundaryTightBranch.lean) ·
[The colors of the circuits](Overfull/V64BoundarySelectedCircuits.lean) ·
[The coloring alternative](Overfull/V64BoundaryColoringCircuits.lean) ·
[Edmonds' theorem as a proposition](Overfull/V64MatchingDistribution.lean)

**From Theorem 4.1 to the main theorems.** Theorem 6.1 follows from
Theorem 4.1 by the argument of Section 6. The partition of Lemma 3.1 is
passed to Theorem 4.1. Its tight-set alternative gives the five sets. Its
coloring alternative is extended greedily to the copies inside the parts of
bipartite cores, balanced by Lemma 2.1, and completed inside each core by
Theorem 5.1, which contradicts the absence of a 1-factorization
(`fiveTight_of_boundary`). Every nontrivial tight odd set has at least
$q-1$ vertices, where $q$ is the least positive even integer with
$\Delta\le r(q-1)$. Five such sets and five more vertices force $n\ge5q$,
which the degree bound of Theorem 1.2 excludes (`regular_of_edmonds`).

Part (1) of Lemma 8.2 is derived from Theorem 6.1 and Lemma 7.2: the
interior of a tight odd set is completed to a regular multigraph, which has
a 1-factorization because five tight odd sets do not fit. Part (1) of
Theorem 1.4, the regular case, is derived from Theorem 6.1, Lemma 8.2(1) and
the theorem of Plantholt and Tipnis for multigraphs on ten vertices.
Lemma 7.2 is `regular_completion`: the missing incidences are paired along
edge-disjoint paths, the auxiliary vertex is split into the new vertices
one at a time by rounding a circulation, and the two edge-cut properties are
checked for the resulting graph.

Theorem 1.1 is derived along the proof of Claim 11.2. A multigraph in its
range without an edge $\Delta$-coloring is completed by Lemma 7.2. The
regular case gives five tight odd sets in the completion. One of them
contains two new vertices, and by the two properties of Lemma 7.2 every
vertex outside it is old. Four tight odd sets of at least $q-1$ vertices
and five further vertices then give $n\ge4q+1$, which the degree bound
excludes. If the deficiency is too large for the completion, Lemma 7.1 adds
edges first. The four tight sets, the tight set they form with the five
vertices and its Petersen quotient are carried back to the original graph,
which gives the obstruction and deficiency bound of Claim 11.2 and Theorem 1.1
(`general_of_edmonds`). Section 1.1 of the manuscript takes the bound
$n\ge4q+1$ from part (2) of Theorem 1.4. In Lean it comes from Claim 11.2,
the first step of the proof of that part. The declarations `general_of_structure`
and `regular_of_structure` also give the deductions of Section 1.1 from the
[complete Theorem 1.4](Overfull/V64GeneralClassStructure.lean). That proof takes
the cited results of Edmonds, Plantholt for order eight, and Plantholt–Tipnis
for orders nine and ten as explicit hypotheses.
[Lemma 8.2(1)](Overfull/V64InteriorColoring.lean) ·
[Theorem 1.4(1)](Overfull/V64RegularStructure.lean) ·
[Statement of Lemma 7.2](Overfull/V64CompletionStatement.lean) ·
[Claim 11.2 and Theorem 1.1](Overfull/V64FourOld.lean) ·
[Deductions from Theorem 1.4](Overfull/V64Main.lean) ·
[Integer thresholds](Overfull/V64Thresholds.lean) ·
[Theorem 6.1 from Theorem 4.1](Overfull/V64FiveTight.lean) ·
[Statement of Theorem 6.1 and the regular count](Overfull/V64FiveTightStatement.lean)

The [Section 1.1 deduction of Theorem 1.2](Overfull/V69RegularFromStructure.lean)
also follows the manuscript through Theorem 1.4(1). The v69 statements of
Lemmas 5.2–5.7 and 11.1 are proved. Theorem 12.3 covers every positive
scaling factor, with the cited Goldberg–Seymour theorem explicit.
[Theorem 13.1](Overfull/V69AlgorithmComplete.lean) combines the chromatic-index algorithm, factorizability with a certificate of failure, and the arbitrary-order parameterized decision. Section 13 also includes the count of small cuts and an executable bounded-cover
coloring solver on binary multiplicities. The [quotient coloring solver](Overfull/V69QuotientColorTheorem.lean) returns support matchings with binary repetition counts. The [regular decision algorithm](Overfull/V69RegularAlgorithm.lean) returns a deficient odd cut or the five-set obstruction whenever factorization fails. The [chromatic-index computation](Overfull/V69AlgorithmDensity.lean) uses ordinary and minimum odd-cut routines through explicit specifications. Corollary 12.1 covers every prescribed edge in its two-factor statement.

All four parts of Theorem 10.1 and all numbered results of Sections 11 and 12 are proved. In Theorem 10.1(3), contracting any four of the five cliques gives a noncolorable graph of order $q+7$, and every proper induced subgraph of that contraction is colorable. The
[v69 coverage table](verification/v69.md) gives individual statements,
their checked proofs and the dependencies on cited theorems.
[Structural statement](Overfull/V64Obstructions.lean) ·
[Edge copies, colorings, and factorizations](Overfull/V64Multigraph.lean)

Several of the structural arguments have their own Lean proofs.
A proper coloring descends through a quotient whose vertex fibers are tight
odd sets. In a regular weighted Petersen graph, each perfect matching meets
every pentagon in an even number of edges, which rules out a factorization
when the pentagon has odd total multiplicity. From the description of a
minimal obstruction, the endpoint arguments determine its order and tight
set sizes, the deletion property at $4q+1$, and the degree–deficiency
identity at $4q+2$.
[Contraction](Overfull/V64TightContraction.lean) ·
[Petersen parity](Overfull/V64StructurePetersen.lean) ·
[Endpoint arguments](Overfull/V64Endpoint.lean)

## Find the simple-graph proofs

The original simple-graph development accompanies *A Sharp Form of the
Overfull Conjecture* by Guantao Chen, Frederic Folz, and Songling Shan. For
every sufficiently large order $n$, the formalization proves the following
results for finite simple graphs.

| Graph | Degree condition | Characterization |
| --- | --- | --- |
| Maximum degree $\Delta$ | $\Delta\ge 2\lfloor(n-1)/8\rfloor$ | The graph admits a proper $\Delta$-edge-colouring exactly when it contains no $\Delta$-overfull subgraph. |
| $d$-regular | $d\ge2\lfloor n/10\rfloor$ | The graph has a 1-factorization, a partition of its edges into perfect matchings, exactly when it contains no odd-order $d$-overfull subgraph. |

The formalization also proves both families of sharpness examples and all six
introductory corollaries. For $k\ge\Delta$, Lean verifies the reduction from
finding a $k$-overfull set to finding a minimum-capacity $T$-odd cut in an
auxiliary graph. A cut is $T$-odd if one side contains an odd number of
vertices from the designated set $T$. The polynomial running time for
finding the cut comes from the [Padberg–Rao theorem](https://doi.org/10.1287/moor.7.1.67).

From a hypothetical counterexample the general-graph proof extracts a
$\Delta$-critical subgraph and identifies disjoint dense subgraphs inside
it. It attaches $\Delta-d(v)$ new leaves to
each original vertex $v$, bringing its degree to $\Delta$. It then colours
all edges outside the chosen dense subgraphs, including the leaf edges and
the edges within either side of a bipartite part.

The proof balances this colouring so that each colour is missing at equally
many vertices on the two sides of each bipartite part and at an even number
of vertices in every other dense part. At each original vertex, the number
of missing colours equals the number of incident edges still to be coloured. The
prescribed-palette theorem colours the dense subgraphs using exactly those
missing colours at each vertex.
[Boundary colouring](Overfull/V60FiniteGraphs.lean) · [Balancing](Overfull/ExteriorAssembly.lean) · [Prescribed palettes](Overfull/PaletteTheorem.lean)

| Result | Lean source |
| --- | --- |
| Both characterizations | [Main theorems](Overfull/V60Main.lean) · [Statements](Overfull/Statements.lean) |
| Sharpness for general and regular graphs | [General construction](Overfull/SharpGeneral.lean) · [Regular construction](Overfull/SharpRegular.lean) |
| Introductory corollaries and sharp degree cutoffs | [Critical graphs](Overfull/V60CriticalCorollaries.lean) · [Factors and cutoffs](Overfull/V60FactorCorollaries.lean) |
| Reduction to a minimum-capacity $T$-odd cut | [Odd-cut detection](Overfull/V60OddCutDetection.lean) |

## Reproduce the checks

With elan, Git and Python 3.10 or later installed, run these commands from
the repository root. The committed toolchain and Lake manifest pin Lean
4.34.1 and the mathlib revision.

```sh
lake exe cache get
lake env python3 -B verify.py --receipt verification.json
```

Use `python` instead of `python3` on Windows if that is how Python is installed.
The verifier compiles the project modules from source, treats warnings as
errors, checks both main theorem statements and both sharpness statements,
elaborates the multigraph statement checks, runs executable examples for Section 13, and audits the transitive axioms of the project theorems. It permits
`propext`, `Classical.choice`, and `Quot.sound`.
[Simple-graph statements](checks/MainTheorems.lean) · [Multigraph statements](checks/V64Statements.lean) · [Section 13 examples](checks/V69AlgorithmExamples.lean) · [Axiom audit](Audit.lean)

The original verification record identifies the manuscript revision by its
SHA-256. The Lean checks run directly from this repository. Readers
with a copy of the reference TeX can also check its SHA-256 using
`--manuscript path/to/manuscript.tex`.
[Verification record](verification/README.md)

Use `--v69-manuscript path/to/Overfull_Proposed_Third_v69_06Dec2026.tex`
to check the multigraph source. Its SHA-256 is
`486687833bc58860e071aae26299c31e485358c96f8a4a38c60f7f2cb48e8428`.
The option `--v64-manuscript` checks the earlier v64 source, SHA-256
`253d53f4a787ce160ae6841638ec5e84f771e08c4efdd2b96e96b5ecb9aae9a0`.
The verifier reports the multigraph deductions separately from the four v60
publication statements.

## Citation and credits

Cite the paper by Chen, Folz, and Shan for the mathematical results. For the Lean proofs, cite software release `v69.0.0`. The release includes the source and the verification receipt. [Software release](https://github.com/Altifina-Dev/overfull-lean/releases/tag/v69.0.0) · [Citation metadata](CITATION.cff)

OpenAI models assisted in writing and revising the Lean proofs and checks. The Lean verifier checks the resulting files. The [coverage table](verification/v69.md) identifies the cited results used as hypotheses and the differences between the formal and manuscript proofs.

The authors have specified no project-wide license for their original code or documentation, following the original Overfull release.

The repository uses mathlib and includes Juan Pablo Traverso Gianini’s
formalization of Vizing’s theorem from Lean Pool.
[Upstream provenance](LeanPool/Vizing/UPSTREAM.txt) · [Upstream licence](LeanPool/Vizing/LICENSE)
