import Overfull.V69BoundedCover

/-! The enlarged cover in Theorem 13.5. The rational parameter τ is
written as 1/k. The definitions work directly with binary pair weights. -/

namespace Overfull.V69.QuotientColor

open Finset Cover

variable {n : ℕ}

def toSet (μ : Pair n → ℕ) (u : Fin n) (A : Finset (Fin n)) : ℕ :=
  ∑ v ∈ A, μ s(u,v)

def heavy (μ : Pair n → ℕ) (D k : ℕ) (A : Finset (Fin n)) : Finset (Fin n) :=
  Aᶜ.filter fun u => D < 2*k*toSet μ u A

def enlarged (μ : Pair n → ℕ) (D k : ℕ) (A : Finset (Fin n)) :=
  A ∪ heavy μ D k A

theorem crossing_le (μ : Pair n → ℕ) (A B : Finset (Fin n)) {D : ℕ}
    (deg : ∀ u, toSet μ u univ ≤ D) : ∑ u ∈ B, toSet μ u A ≤ A.card*D := by
  unfold toSet
  rw [sum_comm]
  calc
    _ ≤ ∑ v ∈ A, D := sum_le_sum fun v _ => by
      calc
        _ = ∑ u ∈ B, μ s(v,u) := sum_congr rfl fun u _ => congrArg μ (Sym2.eq_swap ..)
        _ ≤ toSet μ v univ := sum_le_sum_of_subset_of_nonneg (subset_univ B) (by simp)
        _ ≤ D := deg v
    _ = _ := by simp

theorem heavy_bound (μ : Pair n → ℕ) (A : Finset (Fin n)) {D k : ℕ}
    (pos : 0 < D) (deg : ∀ u, toSet μ u univ ≤ D) : (heavy μ D k A).card ≤ 2*k*A.card := by
  let T := heavy μ D k A
  have count : T.card*D ≤ 2*k*(A.card*D) := calc
    _ = ∑ _u ∈ T, D := by simp
    _ ≤ ∑ u ∈ T, 2*k*toSet μ u A := sum_le_sum fun _ hu => (mem_filter.mp hu).2.le
    _ = 2*k*∑ u ∈ T, toSet μ u A := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (crossing_le μ A T deg)
  exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_assoc] using count) pos

theorem enlarged_bound (μ : Pair n → ℕ) (A : Finset (Fin n)) {D k : ℕ} (pos : 0 < D)
    (deg : ∀ u, toSet μ u univ ≤ D) : (enlarged μ D k A).card ≤ A.card+2*k*A.card :=
  (card_union_le ..).trans (Nat.add_le_add_left (heavy_bound μ A pos deg) _)

theorem outside_load (μ : Pair n → ℕ) (A : Finset (Fin n)) {D k r : ℕ}
    (pos : 0 < D) (deg : ∀ u, toSet μ u univ ≤ D)
    (cap : ∀ u ∉ A, ∀ v ∉ A, μ s(u,v) ≤ r)
    (room : 2*k*((2*k*A.card)*r) ≤ D) (u : Fin n) (out : u ∉ enlarged μ D k A) :
    k*toSet μ u (enlarged μ D k A) ≤ D := by
  let T := heavy μ D k A
  obtain ⟨ua,ut⟩ := not_or.mp (fun h => out (mem_union.mpr h))
  have small : 2*k*toSet μ u A ≤ D := by
    by_contra! h
    exact ut (mem_filter.mpr ⟨mem_compl.mpr ua,h⟩)
  have toT : toSet μ u T ≤ T.card*r := calc
    _ ≤ ∑ _v ∈ T, r := sum_le_sum (fun v hv => cap u ua v (mem_compl.mp (mem_filter.mp hv).1))
    _ = _ := by simp
  have hT := heavy_bound (k := k) μ A pos deg
  have bound : 2*k*toSet μ u T ≤ D :=
    (Nat.mul_le_mul_left _ (toT.trans (Nat.mul_le_mul_right _ hT))).trans room
  have dis : Disjoint A T := disjoint_left.mpr fun _ h h' => mem_compl.mp (mem_filter.mp h').1 h
  change k*(∑ v ∈ A ∪ T, μ s(u,v)) ≤ D
  rw [sum_union dis,Nat.mul_add]
  change k*toSet μ u A+k*toSet μ u T ≤ D
  rw [Nat.mul_assoc] at small bound
  omega

end Overfull.V69.QuotientColor
