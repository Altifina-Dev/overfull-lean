# Verification record

The source audit records a clean rebuild of the original Lean package on
Lean 4.34.1. It compiled 342 Lean source files and passed all four
publication statement checks. The axiom audit covered 5,312 project
theorems and 118 theorems in the bundled Vizing formalization.
[Original build receipt](v60-source-audit.json)

The Lean files, statement checks, toolchain and dependency pins in this
repository have the hashes listed in the original receipt. The original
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
