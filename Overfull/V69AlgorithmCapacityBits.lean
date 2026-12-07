import Overfull.V69AlgorithmSparseInput
import Overfull.V69AlgorithmRoot
import Overfull.V69AlgorithmOddCut

/-! Binary lengths of the capacities in the cut and contraction queries
of Theorem 13.1. The input may be the dense table or its sparse encoding. -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64

variable {n : ℕ}

theorem weightBetween_bits (μ : Sym2 (Fin n) → ℕ) (r : ℕ) (A B : Finset (Fin n)) :
    (weightBetween μ A B).size ≤ inputLength μ r := by
  let f (u v : Fin n) := 1+(μ s(u,v)).size
  have b (u : Fin n) : (∑ v ∈ B,μ s(u,v)).size ≤ ∑ v, f u v := calc
    _ ≤ ∑ v ∈ B, (μ s(u,v)).size := bits_sum ..
    _ ≤ ∑ v ∈ B, f u v := sum_le_sum fun _ _ => Nat.le_add_left _ _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ B) (by simp)
  have old : (weightBetween μ A B).size ≤ ∑ u,∑ v, f u v := calc
    _ ≤ ∑ u ∈ A, (∑ v ∈ B,μ s(u,v)).size := bits_sum ..
    _ ≤ ∑ u ∈ A, ∑ v, f u v := sum_le_sum fun u _ => b u
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ A) (by simp)
  exact old.trans (Nat.le_add_left ..)

theorem blockTable_bits {a : ℕ} (μ : Sym2 (Fin n) → ℕ) (r : ℕ) (B : Fin a → Finset (Fin n)) (p) :
    (blockTable μ B p).size ≤ inputLength μ r := by
  induction p using Sym2.inductionOn with
  | _ u v =>
    change (if u=v then 0 else weightBetween μ (B u) (B v)).size ≤ _
    split
    · simp
    · exact weightBetween_bits ..

theorem rootCapacity_bits (μ : Sym2 (Fin n) → ℕ) (r D : ℕ) (X : Finset (Fin n)) :
    (rootCapacity μ D X).size ≤ inputLength μ r+n*D.size := by
  have right : (∑ x ∈ X, (D-rowWeight μ x)).size ≤ n*D.size := calc
    _ ≤ ∑ x ∈ X, (D-rowWeight μ x).size := bits_sum ..
    _ ≤ ∑ _x ∈ X, D.size := sum_le_sum fun _ _ => Nat.size_le_size (Nat.sub_le ..)
    _ = X.card*D.size := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using card_le_univ X)
  exact (bits_add ..).trans (Nat.add_le_add (weightBetween_bits ..) right)

theorem minCut_root_bits (μ : Sym2 (Fin n) → ℕ) (r D : ℕ) (minCut)
    (oracle : RootMinimumCut μ D minCut) (L R : Finset (RootVertex n))
    (hl : L.Nonempty) (hr : R.Nonempty) (apart : Disjoint L R) :
    (minCut L R).size ≤ inputLength μ r+n*D.size := by
  obtain ⟨X,_,_,found⟩ := (oracle L R hl hr apart).1
  rw [←found]
  exact rootCapacity_bits ..

theorem minCut_ordinary_bits {E : Type} [Fintype E] (G : Multigraph (Fin n) E)
    (μ : Sym2 (Fin n) → ℕ) (weights : ∀ p, μ p = (G.bundle p).card)
    (r : ℕ) (minCut) (oracle : LowCut.BinaryMinimumCut μ minCut) (L R : Finset (Fin n))
    (hl : L.Nonempty) (hr : R.Nonempty) (apart : Disjoint L R) :
    (minCut L R).size ≤ inputLength μ r := by
  obtain ⟨X,_,_,found⟩ := (oracle L R hl hr apart).1
  rw [←found,LowCut.capacity_eq G μ weights X]
  have edges : (G.boundaryEdges X).card ≤ totalEdges μ := by
    rw [totalEdges_eq weights]
    simpa using card_le_univ (G.boundaryEdges X)
  exact (Nat.size_le_size edges).trans (input_sizes μ r).2.2.1

theorem searched_capacity_bits (μ : Sym2 (Fin n) → ℕ) (r d : ℕ) (bounded : d ≤ totalEdges μ) (X : Finset (Fin n)) :
    (rootCapacity μ d X).size ≤ (n+1)*inputLength μ r := by
  apply (rootCapacity_bits ..).trans
  rw [Nat.add_mul,one_mul,Nat.add_comm]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left n ((Nat.size_le_size bounded).trans (input_sizes μ r).2.2.1)) _

end Overfull.V69.Algorithm
