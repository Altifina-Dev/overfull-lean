# A Sharp Form of the Overfull Conjecture

A proper edge-colouring with $\Delta$ colours assigns the edges of a graph
to $\Delta$ matchings. If a subgraph $H$ has more than
$\Delta\lfloor |V(H)|/2\rfloor$ edges, these matchings cannot cover it.
Such a subgraph is called $\Delta$-overfull.

This repository contains Lean 4 proofs accompanying *A Sharp Form of the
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

## Multigraph manuscript (v64, December 6)

The revised manuscript counts each parallel edge separately. For maximum
multiplicity at most $r$, Theorem 1.1 uses the strict bound
$\Delta>r(2\lfloor(n-1)/8\rfloor-1)$, and Theorem 1.2 uses
$\Delta>r(2\lfloor n/10\rfloor-1)$ for regular graphs of either parity.
In both cases the minimum order is independent of $r$.

The Lean declarations `general_of_structure` and `regular_of_structure`
derive those two statements from Theorem 1.4. The proof uses the structural
theorem at $c=1/2$. Every nontrivial tight odd set has at least $q-1$
vertices, where $q$ is the least positive even integer with
$\Delta\le r(q-1)$. Counting four such sets and five more vertices
forces $n\ge4q+1$ in the general case. Five sets force $n\ge5q$ in the
regular case. The respective degree bounds rule out those orders.
[Characterizations and proofs](Overfull/V64Main.lean) ·
[Integer thresholds](Overfull/V64Thresholds.lean) ·
[Explicit statement checks](checks/V64Statements.lean)

Theorem 1.3 has an unconditional proof with the common threshold $n_0=20$.
For every positive multiplicity bound $r$, the construction gives a connected
graph at the exact general degree threshold for every order $n\ge20$, and a
connected regular graph at the exact regular threshold for every even
$n\ge20$. Each graph has no overfull odd set and has chromatic index one
above the stated degree.
[Sharpness theorem](Overfull/V64SharpMain.lean) ·
[General-order construction](Overfull/V64SharpGeneralFamily.lean) ·
[Regular construction](Overfull/V64SharpRegularFamily.lean)

**Proof status.** `StructureTheorem` states all three parts of Theorem 1.4,
including the extremal example. Its proof for arbitrary multiplicities
is open in Lean. The endpoint sharpness example in part (3) is proved for $\Delta\ge4r$.
The remaining classification requires the boundary-coloring alternative and
the recovery of four tight sets on original vertices after regular completion. The v64 proofs
of Theorems 1.1 and 1.2 have `StructureTheorem` as an explicit argument.
[Section-by-section v64 proof coverage](verification/v64.md) ·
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

The multigraph sparse partition theorem gives at most five parts, or at most
four when the order is at most $9\Delta/(2r)$. It gives many fixed-length
walks using heavy pairs in each ordinary or bipartite core. The palette
argument proves that a single bisection
estimate can be iterated with a walk-density bound independent of $r$.
The one-step construction now partitions the actual edge copies and colors,
preserves the prescribed child degrees, and gives the stated walk bound
in both the ordinary and bipartite cases.
[Sparse partition theorem](Overfull/V64CoreProjection.lean) ·
[Palette estimates](Overfull/V64PaletteBisection.lean) ·
[Degree-preserving bisection](Overfull/V64OneStepSplit.lean)

## Find the simple-graph proofs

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
and audits the transitive axioms of the project theorems. It permits
`propext`, `Classical.choice`, and `Quot.sound`.
[Statement checks](checks/MainTheorems.lean) · [Axiom audit](Audit.lean)

The original verification record identifies the manuscript revision by its
SHA-256. The Lean checks run directly from this repository. Readers
with a copy of the reference TeX can also check its SHA-256 using
`--manuscript path/to/manuscript.tex`.
[Verification record](verification/README.md)

Use `--v64-manuscript path/to/Overfull_Proposed_Third_v64_06Dec2026.tex`
to check the multigraph source. Its SHA-256 is
`253d53f4a787ce160ae6841638ec5e84f771e08c4efdd2b96e96b5ecb9aae9a0`.
The verifier reports the v64 deductions separately from the four v60
publication statements.

## Citation and credits

Cite the manuscript by Chen, Folz, and Shan for the mathematical results.
When referring to the formalization, include the repository revision you
used. [Citation metadata](CITATION.cff)

The repository uses mathlib and includes Juan Pablo Traverso Gianini’s
formalization of Vizing’s theorem from Lean Pool.
[Upstream provenance](LeanPool/Vizing/UPSTREAM.txt) · [Upstream licence](LeanPool/Vizing/LICENSE)
