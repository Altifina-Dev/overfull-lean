import Overfull.BoundaryRecords

/-! The switch graph and the total mass of its heavy exceptional vertices
in §4.2, Steps 1 and 2. Five labels suffice even when some are empty. -/

namespace Overfull.BoundaryRecords

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

def surplus (weights : V → Fin 5 → ℝ) (α : ℝ) (i j : Fin 5) (v : V) :=
  max 0 (weights v i*weights v j-100*α)

/-- The constant threshold 100 is the worst case of four times the square
of the number of labels. -/
def switchGraph (U : Finset V) (weights : V → Fin 5 → ℝ) (α : ℝ) : SimpleGraph (Fin 5) where
  Adj i j := i≠j ∧ 100 < ∑ v∈U, surplus weights α i j v
  symm := ⟨fun i j h => ⟨h.1.symm,by simpa only [surplus,mul_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def orderedPairs := (univ : Finset (Fin 5×Fin 5)).filter (fun p => p.1<p.2)

private theorem ten_pairs : orderedPairs.card=10 := by decide

/-- Summing over the ten unordered pairs bounds the total crossing weight
of the exceptional vertices with an outside part of weight at least 2000α. -/
theorem heavy_mass (U T : Finset V) (sub : T⊆U) (weights : V → Fin 5 → ℝ) (α : ℝ)
    (positive : 0<α) (dom alt : V → Fin 5)
    (major : ∀ u∈T, 1/10≤weights u (dom u))
    (heavy : ∀ u∈T, 2000*α≤weights u (alt u))
    (away : ∀ u∈T, ¬(switchGraph U weights α).Reachable (dom u) (alt u)) :
    ∑ u∈T, weights u (alt u) ≤ 20000 := by
  classical
  let key (u : V) := if dom u < alt u then (dom u,alt u) else (alt u,dom u)
  have sep (u) (hu : u∈T) : dom u≠alt u := fun eq => away u hu (eq ▸ Reachable.refl _)
  have live (u) (hu : u∈T) : key u∈orderedPairs := by
    have ne := sep u hu
    by_cases h : dom u<alt u
    · simp [orderedPairs,key,h]
    · have hh : alt u<dom u := lt_of_le_of_ne (le_of_not_gt h) ne.symm
      simp [orderedPairs,key,h,hh]
  let charge (p : Fin 5×Fin 5) (u : V) := surplus weights α p.1 p.2 u
  have flip (u : V) (v : V) : charge (key u) v = surplus weights α (dom u) (alt u) v := by
    by_cases h : dom u<alt u <;> simp [charge,key,h,surplus,mul_comm]
  have localB (u) (hu : u∈T) : weights u (alt u) ≤ 20 * charge (key u) u := by
    rw [flip]
    have bound := le_max_right 0 (weights u (dom u)*weights u (alt u)-100*α)
    have pos : 0≤weights u (alt u) := by linarith [heavy u hu]
    have prod := mul_le_mul_of_nonneg_right (major u hu) pos
    dsimp [surplus]
    nlinarith only [prod,heavy u hu,bound]
  have small (p : Fin 5×Fin 5) : ∑ u∈T.filter (fun u => key u=p), charge p u ≤ 100 := by
    by_cases empty : (T.filter (fun u => key u=p))=∅
    · simp [empty]
    obtain ⟨w,hw⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨wt,eq⟩ := mem_filter.mp hw
    subst p
    have edge : ¬ (switchGraph U weights α).Adj (dom w) (alt w) := fun h => away w wt h.reachable
    have total : ∑ v∈U, surplus weights α (dom w) (alt w) v ≤100 := by
      by_contra! h
      exact edge ⟨sep w wt,h⟩
    simp_rw [flip]
    exact (sum_le_sum_of_subset_of_nonneg ((filter_subset ..).trans sub) (fun _ _ _ => le_max_left ..)).trans total
  have partition : ∑ p∈orderedPairs, ∑ u∈T.filter (fun u => key u=p), charge p u =
      ∑ u∈T, charge (key u) u := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun u hu => ?_)
    simpa only [eq_comm] using sum_ite_eq_of_mem orderedPairs (key u) (fun p => charge p u) (live u hu)
  have all := sum_le_sum (s := orderedPairs) (fun p _ => small p)
  rw [partition,sum_const,ten_pairs] at all
  have h := sum_le_sum (s := T) localB
  rw [←mul_sum] at h
  norm_num at all
  linarith

end Overfull.BoundaryRecords
