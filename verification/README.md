# Verification record

## Multigraph manuscript (v69)

Release `v69.0.0` contains the Lean 4.34.1 formalization of *Sharp bounds for the Overfull Conjecture in graphs and multigraphs*. Run the commands in the repository README to rebuild the proofs. The verifier records source hashes, statement checks, and the axiom audit. The release also includes a cross-check against the two December manuscript sources and the Git tree. [Release and receipts](https://github.com/Altifina-Dev/overfull-lean/releases/tag/v69.0.0) · [Reproduction instructions](../README.md#reproduce-the-checks)

The clean build at the proof revision covered 854 Lean source files, 12,059 project theorems, and 118 theorems from the vendored Vizing proof. The statement checks and Section 13 examples passed. The audit found only `propext`, `Classical.choice`, and `Quot.sound`. The external mathematical results are explicit theorem premises. The coverage table gives their statements and the scope of the Section 13 work bounds. [Clean proof build](https://github.com/Altifina-Dev/overfull-lean/actions/runs/47858084337) · [V69 coverage](v69.md)

## Original simple-graph manuscript (v60)

The source audit records a clean rebuild of the original Lean package on
Lean 4.34.1. It compiled 342 Lean source files and passed all four
publication statement checks. The axiom audit covered 5,312 project
theorems and 118 theorems in the bundled Vizing formalization.
[Original build receipt](v60-source-audit.json)

The original receipt gives the hashes of the Lean files, statement checks,
toolchain and dependency pins used for the v60 build. The original
package supplied the manuscript to its verifier. This repository’s verifier
accepts that file as an optional argument and records whether its hash
was checked. A run with `--receipt` records the verifier it used.
[Verification instructions](../README.md#reproduce-the-checks)

The formal statement of the boundary colouring theorem (Theorem 2.2) is
defined in `Boundary.lean`, where an early comment calls it an open proof
obligation. The completed proof is `Overfull.v60_boundary`. It uses
`corrected_boundary`, the recolouring theorem used by both main proofs.
[Statement](../Overfull/Boundary.lean) · [Proof of Theorem 2.2](../Overfull/V60FiniteGraphs.lean) · [Recolouring proof](../Overfull/FivePhysicalBoundary.lean)

The reference is the 25 November 2026 TeX revision of *A Sharp Form of the
Overfull Conjecture* by Guantao Chen, Frederic Folz, and Songling Shan. Its
SHA-256 is
`2dc3281b9787cff86c1be7e14a8e27fdd7ea2caa30b81bc38b0f38e612650702`.
