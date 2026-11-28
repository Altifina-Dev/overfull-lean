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
introductory corollaries. It verifies the reduction from detecting an
overfull set to finding a minimum odd cut. The polynomial running time
comes from the Padberg–Rao theorem cited in the manuscript.

## Find the proofs

The general-graph proof reduces a hypothetical counterexample to an
edge-critical graph. Once that graph is partitioned, the edges outside the
parts are coloured first.
The colours missing at each vertex then prescribe the colours to use on
edges inside its part. Separate theorems construct the exterior colouring
and complete these interior colourings.
[Boundary recolouring](Overfull/FivePhysicalBoundary.lean) · [Prescribed palettes](Overfull/PaletteTheorem.lean)

| Result | Lean source |
| --- | --- |
| Both characterizations | [Main theorems](Overfull/V60Main.lean) · [Statements](Overfull/Statements.lean) |
| Sharpness for general and regular graphs | [General construction](Overfull/SharpGeneral.lean) · [Regular construction](Overfull/SharpRegular.lean) |
| Introductory corollaries and sharp degree cutoffs | [Critical graphs](Overfull/V60CriticalCorollaries.lean) · [Factors and cutoffs](Overfull/V60FactorCorollaries.lean) |
| Reduction to a minimum odd cut | [Odd-cut detection](Overfull/V60OddCutDetection.lean) |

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

## Citation and credits

Cite the manuscript by Chen, Folz, and Shan for the mathematical results.
When referring to the formalization, include the repository revision you
used. [Citation metadata](CITATION.cff)

The repository uses mathlib and includes Juan Pablo Traverso Gianini’s
formalization of Vizing’s theorem from Lean Pool.
[Upstream provenance](LeanPool/Vizing/UPSTREAM.txt) · [Upstream licence](LeanPool/Vizing/LICENSE)
