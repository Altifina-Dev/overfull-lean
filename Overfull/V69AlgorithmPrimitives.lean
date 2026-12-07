import Overfull.V69AlgorithmTheorem
import Overfull.V69AlgorithmQueries
import Mathlib.Computability.TuringMachine.Computable

/-! The cited deterministic minimum-cut and Padberg–Rao subroutines in
Theorem 13.1. A single machine handles all orders, tables, prescribed
degrees, and terminal masks, with one polynomial in its encoded input length. -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64 Overfull.V64.Multigraph

structure CutPrograms where
  ordinary : ∀ {n}, (Sym2 (Fin n) → ℕ) → Finset (Fin n) → Finset (Fin n) → ℕ
  rooted : ∀ {n}, (Sym2 (Fin n) → ℕ) → ℕ → Finset (RootVertex n) → Finset (RootVertex n) → ℕ
  odd : ∀ {n}, (Sym2 (Fin n) → ℕ) → ℕ → Finset (Fin n)

def CutPrograms.reply (P : CutPrograms) : CutRequest → List Bool
  | .ordinary μ L R => (P.ordinary μ L R).bits
  | .rooted μ D L R => (P.rooted μ D L R).bits
  | .odd μ D => shoreBits (P.odd μ D)

structure CutPrograms.Valid (P : CutPrograms) : Prop where
  ordinary : ∀ {n} (μ : Sym2 (Fin n) → ℕ), LowCut.BinaryMinimumCut μ (P.ordinary μ)
  rooted : ∀ {n} (μ : Sym2 (Fin n) → ℕ) D, RootMinimumCut μ D (P.rooted μ D)
  odd : ∀ {n} (μ : Sym2 (Fin n) → ℕ) D, 0 < n → BinaryMinimumOddCut μ D (P.odd μ D)
  machine : Nonempty (Turing.TM2ComputableInPolyTime CutRequest.encode id P.reply)

/-- Ordinary minimum cuts between contracted terminal sets and a minimum
odd old shore in the deficiency-root graph. Their deterministic
polynomial-time algorithms are external inputs of the manuscript. -/
def CitedCutAlgorithms : Prop := ∃ P : CutPrograms, P.Valid

/-- All input words submitted to the cited routines have order at most a
linear function of the binary input length, including every trial of the
largest-feasible binary search. -/
theorem query_sizes {n : ℕ} (μ : Sym2 (Fin n) → ℕ) (r : ℕ) :
    let S := inputLength μ r
    let D := maximumDegree μ
    (∀ L R, ((CutRequest.ordinary μ L R).encode).length ≤ 5*S+6) ∧
    (∀ L R, ((CutRequest.rooted μ D L R).encode).length ≤ 5*S+6) ∧
    (∀ j, ((CutRequest.odd μ (totalEdges μ-j)).encode).length ≤ 5*S+6) := by
  intro S D
  obtain ⟨_,_,mS,dS⟩ := input_sizes μ r
  obtain ⟨ordinary,rooted,_⟩ := request_sizes μ r D
  refine ⟨fun L R => (ordinary L R).trans (by dsimp [S]; omega),?_,?_⟩
  · intro L R
    exact (rooted L R).trans (by dsimp [S,D]; omega)
  · intro j
    have le := (Nat.size_le_size (Nat.sub_le (totalEdges μ) j)).trans mS
    exact (request_sizes μ r (totalEdges μ-j)).2.2.trans (by dsimp [S]; omega)

private theorem nonempty_order {n : ℕ} {E : Type} [Fintype E] {G : Multigraph (Fin n) E}
    (positive : 0 < G.maxDegree) : 0 < n := by
  by_contra! h
  obtain rfl : n = 0 := by omega
  simp [Multigraph.maxDegree] at positive

/-- All three programs operate uniformly on the same polynomial-time
cut implementation. The exponent eight counts the decision search tests;
the cut machine's own fixed polynomial is part of `P.Valid`. -/
theorem uniform_density_algorithms (cuts : CitedCutAlgorithms)
    (edmonds : EdmondsMatchingPolytopeTheorem) (eight : PlantholtEight) (nine : PlantholtTipnisNine)
    (ten : PlantholtTipnisTen) (goldberg : GoldbergSeymourTheorem) {c : ℝ} (cp : 0<c) (c1 : c<1) :
    ∃ (P : CutPrograms) (N k M T : ℕ), P.Valid ∧
    ∀ {n r : ℕ} {E : Type} [Fintype E] (G : Multigraph (Fin n) E)
      (μ : Sym2 (Fin n) → ℕ), (∀ p, μ p = (G.bundle p).card) →
      let S := inputLength μ r
      let D := G.maxDegree
      ∀ (hr : 0<r), 0<D → G.MultiplicityLE r →
      ((r:ℝ)*n ≤ (5-c)*D →
        densityChromatic N μ r (P.odd μ) (P.rooted μ D) = G.chromaticIndex ∧
        (totalEdges μ).size ≤ S ∧ denseTests N μ D r (P.rooted μ D) ≤ denseCoefficient N*S^8 ∧
        ∀ X : Fin 4 → Finset (Fin n), G.Feasible D → G.TightFamily D X →
          let W := outside X
          let F := numberedBlocks X W
          (∃ π : Fin n → Fin (4+W.card), ∀ i, vertexFiber π i = F i) ∧
          ∀ π : Fin n → Fin (4+W.card), (∀ i, vertexFiber π i = F i) →
            ((contractionColor μ D r k X).isSome ↔ (G.contract π).Colorable D) ∧
            ∀ L, contractionColor μ D r k X = some L →
              QuotientColor.Certificate (G.contract π) (blockTable μ F) D L ∧ L.length ≤ QuotientColor.outputBound (4+W.card) 4 k) ∧
      (M ≤ n → G.Regular D → Even n → (r:ℝ)*n ≤ (6-c)*D → ∀ v : Fin n,
         let raw := LowCut.enumerate (P.ordinary μ) D v (List.finRange n)
         RegularAlgorithm.Correct G D (RegularAlgorithm.regularDecision μ D v (P.ordinary μ)) ∧ raw.2 ≤ 64*n^3 ∧
           (RegularAlgorithm.tuples (RegularAlgorithm.shores raw.1)).card ≤ (64*n^2)^5) ∧
      ((parameterDecision T μ D r (P.odd μ) (P.rooted μ D) = true ↔ G.Colorable D) ∧
        parameterTests T μ D r (P.rooted μ D) ≤ parameterCoefficient T (n-4*evenOrder D r hr)*S^8) ∧
      ((∀ L R, ((CutRequest.ordinary μ L R).encode).length ≤ 5*S+6) ∧
       (∀ L R, ((CutRequest.rooted μ D L R).encode).length ≤ 5*S+6) ∧
       ∀ j, ((CutRequest.odd μ (totalEdges μ-j)).encode).length ≤ 5*S+6) := by
  obtain ⟨P,valid⟩ := cuts
  obtain ⟨⟨N,k,_,general⟩,⟨M,_,regular⟩,⟨T,parameter⟩⟩ := density_algorithms edmonds eight nine ten goldberg cp c1
  refine ⟨P,N,k,M,T,valid,?_⟩
  intro n r E _ G μ weights S D hr pos cap
  have odd (d : ℕ) (_ : D ≤ d) := valid.odd μ d (nonempty_order pos)
  refine ⟨?_,?_,parameter G μ weights hr pos cap _ _ odd (valid.rooted μ D),?_⟩
  · intro dense
    obtain ⟨decide,construct⟩ := general G μ weights pos hr cap dense
    obtain ⟨χ,bits,tests⟩ := decide _ _ odd (valid.rooted μ D)
    exact ⟨χ,bits,tests,construct⟩
  · intro high reg even dense v
    obtain ⟨correct,calls,tuples,_⟩ := regular G μ weights v _ (valid.ordinary μ) high pos hr reg cap even dense
    exact ⟨correct,calls,tuples⟩
  · simpa only [maximumDegree_eq weights] using query_sizes μ r

end Overfull.V69.Algorithm
