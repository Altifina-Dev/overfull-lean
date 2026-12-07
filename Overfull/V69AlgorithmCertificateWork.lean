import Overfull.V69AlgorithmCertificate
import Overfull.V69AlgorithmOracleTime
import Overfull.V69QuotientColorAlgorithmCost

/-! Composition of the four-set quotient construction with the cost
of the solver of Theorem 13.5. Each solver step is charged for a full
quotient-table pass, even if it reads a single entry. -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64 Overfull.V64.Multigraph

variable {n : ℕ}

def contractionWork (μ : Sym2 (Fin n) → ℕ) (D r k : ℕ) (X : Fin 4 → Finset (Fin n)) :=
  let W := outside X
  let S := inputLength μ r
  let charge := QuotientColor.Work.solverCharge (blockTable μ (numberedBlocks X W)) D r k (marked W)
  (1+charge)*(1+(4+W.card)^2*n^2*(S+1)^2)

theorem contraction_work_bound (k : ℕ) :
    ∃ C e : ℕ, ∀ {n r : ℕ} {E : Type} [Fintype E] {G : Multigraph (Fin n) E}
      (μ : Sym2 (Fin n) → ℕ), (∀ p, μ p = (G.bundle p).card) → ∀ {c : ℝ}, 0<c →
      0<r → 0<G.maxDegree → G.Feasible G.maxDegree → G.MultiplicityLE r → (r:ℝ)*n ≤ (5-c)*G.maxDegree →
      ∀ X : Fin 4 → Finset (Fin n), G.TightFamily G.maxDegree X →
      contractionWork μ G.maxDegree r k X ≤ C*(inputLength μ r)^e := by
  obtain ⟨C,e,poly⟩ := polynomial_word_bound (QuotientColor.Work.costPolynomial 4 k)
  refine ⟨(C+1)*101,e+6,?_⟩
  intro n r E _ G μ weights c cp hr hD feasible cap dense X family
  let D := G.maxDegree
  let W := outside X
  let A := marked W
  let ν := blockTable μ (numberedBlocks X W)
  let S := inputLength μ r
  have ⟨positive,nS,_,dS⟩ := input_sizes μ r
  rw [maximumDegree_eq weights] at dS
  have w : W.card ≤ n := by simpa using W.card_le_univ
  obtain ⟨π,fibers⟩ := numbered_projection family.2
  have read := numbered_weights weights family.2 fibers
  have degrees (u) : QuotientColor.toSet ν u univ ≤ D := by
    have row : QuotientColor.toSet ν u univ = (G.contract π).degree u := rowWeight_eq read u
    exact row.trans_le (quotient_degree family fibers feasible u)
  have work := QuotientColor.Work.solverCharge_le (h := 4) (k := k) ν A cp hr hD (marked_card W).le degrees
    (quotient_outer family hr cap dense) (by omega : 4+W.card ≤ S+4) (dS.trans (Nat.le_add_right ..))
  have bound : QuotientColor.Work.solverCharge ν D r k A ≤ C*S^e := work.trans (poly positive (by omega))
  have p := Nat.one_le_pow e S positive
  have first : 1+QuotientColor.Work.solverCharge ν D r k A ≤ (C+1)*S^e := by nlinarith only [p,bound]
  have dims : 4+W.card ≤ 5*S := by omega
  have factor : (4+W.card)^2*n^2*(S+1)^2 ≤ (5*S)^2*S^2*(2*S)^2 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left dims _) (Nat.pow_le_pow_left nS _))
      (Nat.pow_le_pow_left (by omega) _)
  have s6 : 1 ≤ S^6 := Nat.one_le_pow 6 S positive
  have second : 1+(4+W.card)^2*n^2*(S+1)^2 ≤ 101*S^6 := by nlinarith only [factor,s6]
  exact (Nat.mul_le_mul first second).trans_eq (by rw [pow_add]; ring)

end Overfull.V69.Algorithm
