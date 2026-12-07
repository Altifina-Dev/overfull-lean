import Overfull.V69LowCutList
import Overfull.V64GeneralClassCommonEdgeTheorem

/-! Binary arithmetic for induced edges, slot bundles, and the deficiency
root in Section 13. Only unordered-pair table entries are accessed. -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64
open scoped Classical

variable {n : ℕ}

def weightBetween (μ : Sym2 (Fin n) → ℕ) (X Y : Finset (Fin n)) : ℕ :=
  ∑ x ∈ X, ∑ y ∈ Y, μ s(x,y)

theorem weightBetween_comm (μ : Sym2 (Fin n) → ℕ) (X Y : Finset (Fin n)) :
    weightBetween μ X Y = weightBetween μ Y X := by
  unfold weightBetween
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => congrArg μ (Sym2.eq_swap)

def rowWeight (μ : Sym2 (Fin n) → ℕ) (x : Fin n) : ℕ := ∑ y, μ s(x,y)

def rootCapacity (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (X : Finset (Fin n)) : ℕ :=
  weightBetween μ X Xᶜ + ∑ x ∈ X, (D-rowWeight μ x)

def blockTable {a : ℕ} (μ : Sym2 (Fin n) → ℕ) (B : Fin a → Finset (Fin n)) : Sym2 (Fin a) → ℕ :=
  Sym2.lift ⟨fun i j => if i = j then 0 else weightBetween μ (B i) (B j),
    fun i j => by by_cases h : i = j <;> simp [h,Ne.symm,weightBetween_comm μ (B i) (B j)]⟩

variable {E : Type*} [Fintype E] {G : Multigraph (Fin n) E}
variable {μ : Sym2 (Fin n) → ℕ} (weights : ∀ p, μ p = (G.bundle p).card)

include weights
theorem pair_weight (u v : Fin n) : μ s(u,v) = G.multiplicity u v := by rw [weights,G.bundle_mk]; rfl

theorem rowWeight_eq (u : Fin n) : rowWeight μ u = G.degree u := by
  simp only [rowWeight,pair_weight weights,WeightedPartition.sum_multiplicity]

theorem weightBetween_edges {X Y : Finset (Fin n)} (apart : Disjoint X Y) :
    weightBetween μ X Y = (G.edgesBetween X Y).card := by
  rw [G.edgesBetween_comm,Multigraph.sum_to_singletons Y X apart.symm]
  apply sum_congr rfl
  intro u hu
  rw [G.edgesBetween_comm,Multigraph.sum_to_singletons {u} Y (apart.mono_left (singleton_subset_iff.mpr hu))]
  simp only [G.edgesBetween_singletons,pair_weight weights,Multigraph.multiplicity]

theorem weightBetween_self (X : Finset (Fin n)) : weightBetween μ X X = 2*G.inducedEdgeCount X := by
  let H := G.inducedOn X
  have row (x : X) : H.degree x = ∑ y ∈ X, μ s(x.val,y) := by
    rw [← WeightedPartition.sum_multiplicity H x,← sum_attach X]
    apply sum_congr rfl
    intro y _
    exact (G.multiplicity_inducedOn X x y).trans (pair_weight weights x.val y.val).symm
  have total := H.sum_degree
  simp_rw [row] at total
  rw [weightBetween,← sum_attach X]
  simpa only [attach_eq_univ,Fintype.card_coe,Multigraph.inducedEdgeCount] using total

theorem rootCapacity_identity (D : ℕ) (deg : ∀ x, G.degree x ≤ D) (X : Finset (Fin n)) :
    rootCapacity μ D X + 2*G.inducedEdgeCount X = D*X.card := by
  classical
  have cut : G.edgesBetween X Xᶜ = G.boundaryEdges X := by
    ext e
    simp only [Multigraph.mem_edgesBetween,mem_compl,Multigraph.boundaryEdges,mem_filter,mem_univ,true_and,
      Multigraph.crosses_iff_ends]
    tauto
  rw [rootCapacity,weightBetween_edges weights disjoint_compl_right,cut]
  simp_rw [rowWeight_eq weights]
  have sums := sum_tsub_distrib X (f := fun _ => D) (g := G.degree) (fun v _ => deg v)
  have limit := sum_le_sum (s := X) (fun v _ => deg v)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at sums limit
  have count := G.sum_degree_shore X
  rw [Nat.mul_comm D X.card]
  omega

theorem rootCapacity_less_iff {D : ℕ} (deg : ∀ x, G.degree x ≤ D) {X : Finset (Fin n)} (odd : Odd X.card) :
    rootCapacity μ D X < D ↔ D*(X.card-1) < 2*G.inducedEdgeCount X := by
  have h := rootCapacity_identity weights D deg X
  obtain ⟨k,hk⟩ := odd
  have mul := Nat.mul_add D (X.card-1) 1
  rw [show X.card-1+1 = X.card by omega,Nat.mul_one] at mul
  omega

theorem rootCapacity_eq_iff {D : ℕ} (deg : ∀ x, G.degree x ≤ D) {X : Finset (Fin n)} (odd : Odd X.card) :
    rootCapacity μ D X = D ↔ G.Tight D X := by
  have h := rootCapacity_identity weights D deg X
  have pos := odd.pos
  have mul := Nat.mul_add D (X.card-1) 1
  rw [show X.card-1+1 = X.card by omega,Nat.mul_one] at mul
  exact ⟨fun eq => ⟨odd,by omega⟩,fun tight => by have := tight.2; omega⟩

end Overfull.V69.Algorithm
