import Overfull.V69RegularAlgorithmSearch

/-! Recover both shores of each enumerated cut. Absence of a deficient
odd cut certifies all odd-set inequalities in the regular graph. -/

namespace Overfull.V69.RegularAlgorithm

open Finset Overfull.V64 Overfull.V64.Multigraph LowCut

variable {n : ℕ}

def shores (R : Finset (Shore n)) : Finset (Shore n) := R ∪ R.image (fun X => Xᶜ)

def badCuts (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (S : Finset (Shore n)) :=
  S.filter (fun X => X.card % 2 = 1 ∧ capacity μ X < D)

theorem shores_count (R : Finset (Shore n)) : (shores R).card ≤ 2*R.card := by
  have bound := card_union_le R (R.image (fun X => Xᶜ))
  have small : (R.image (fun X => Xᶜ)).card ≤ R.card := card_image_le
  unfold shores
  omega

variable {E : Type} [Fintype E] {G : Multigraph (Fin n) E} {D : ℕ}

theorem shores_spec (v : Fin n) (R : Finset (Shore n))
    (list : ∀ X, X ∈ R ↔ v ∈ X ∧ (G.boundaryEdges X).card ≤ D) (X : Shore n) :
    X ∈ shores R ↔ (G.boundaryEdges X).card ≤ D := by
  classical
  have comp (Y : Shore n) : G.boundaryEdges Yᶜ = G.boundaryEdges Y := by
    ext e
    simp only [boundaryEdges,mem_filter,mem_univ,true_and,crosses_iff_ends,mem_compl]
    tauto
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · exact ((list _).mp h).2
    · obtain ⟨Y,hy,rfl⟩ := mem_image.mp h
      rw [comp]
      exact ((list _).mp hy).2
  · intro h
    by_cases inside : v ∈ X
    · exact mem_union_left _ ((list X).mpr ⟨inside,h⟩)
    · apply mem_union_right _
      exact mem_image.mpr ⟨Xᶜ,(list _).mpr ⟨mem_compl.mpr inside,by simpa only [comp] using h⟩,compl_compl X⟩

variable {μ : Sym2 (Fin n) → ℕ} (weights : ∀ p, μ p = (G.bundle p).card)

include weights in
theorem badCuts_spec (S : Finset (Shore n)) (all : ∀ X, X ∈ S ↔ (G.boundaryEdges X).card ≤ D) (X : Shore n) :
    X ∈ badCuts μ D S ↔ Odd X.card ∧ (G.boundaryEdges X).card < D := by
  simp only [badCuts,mem_filter,all,capacity_eq G μ weights,Nat.odd_iff]
  omega

include weights in
theorem feasible_without_bad (regular : G.Regular D) (S : Finset (Shore n))
    (all : ∀ X, X ∈ S ↔ (G.boundaryEdges X).card ≤ D) (clear : badCuts μ D S = ∅) : G.Feasible D := by
  refine ⟨fun v => (regular v).le,?_⟩
  intro X odd
  have le : D ≤ (G.boundaryEdges X).card := by
    by_contra! h
    have mem := (badCuts_spec weights S all X).mpr ⟨odd,h⟩
    rw [clear] at mem
    exact notMem_empty _ mem
  have sum := G.sum_degree_shore X
  rw [sum_congr rfl (fun u _ => regular u),sum_const,smul_eq_mul] at sum
  have expand : X.card*D = D*(X.card-1)+D := by
    rw [Nat.mul_comm,←Nat.mul_add_one,Nat.sub_add_cancel odd.pos]
  omega

end Overfull.V69.RegularAlgorithm
