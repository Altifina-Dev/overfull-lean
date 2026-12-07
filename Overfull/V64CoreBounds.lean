import Overfull.V64CoreAssembly

/-! Numerical bounds on the copies outside the graphs `H_V` of a partition
into cores, as used in the proof of Theorem 6.1. -/

namespace Overfull.V64

open Finset
open scoped Classical

namespace Multigraph

variable {V E : Type*} (G : Multigraph V E)

theorem degree_onEdges (F : Finset E) (v : V) :
    (G.onEdges F).degree v = (F.filter (G.Incident v)).card := by
  change ((G.onEdges F).incidentEdges v).card = _
  apply card_bij (fun (e : F) _ => e.val)
  · intro e he
    exact mem_filter.mpr ⟨e.property,(G.onEdges F).mem_incidentEdges.mp he⟩
  · intro e _ e' _ h
    exact Subtype.ext h
  · intro e he
    exact ⟨⟨e,(mem_filter.mp he).1⟩,
      (G.onEdges F).mem_incidentEdges.mpr (mem_filter.mp he).2,rfl⟩

theorem sum_incident_card [Fintype V] (F : Finset E) :
    ∑ v, (F.filter (G.Incident v)).card = 2 * F.card := by
  have h := (G.onEdges F).sum_degree
  rw [Fintype.card_coe] at h
  rw [← h]
  exact sum_congr rfl fun v _ => (G.degree_onEdges F v).symm

end Multigraph

namespace CoreSystem

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {D r k L : ℕ} {ξ b ρ : ℝ}
  (sys : CoreSystem G D r ξ b ρ L k)

/-- A vertex of a core meets at most `rξN` copies outside its graph `H_V`. -/
theorem outerDegree_le (reg : G.Regular D) {v : V} {i : Fin k} (pv : sys.part v = some i) :
    (((sys.toCoreLabels.outerCopies G).filter (G.Incident v)).card : ℝ) ≤
      r * ξ * Fintype.card V := by
  have split := sys.toCoreLabels.degree_split G pv
  rw [reg v] at split
  have core := sys.degree v i pv
  rw [← sys.toCoreLabels.coreDegree_eq_sum G i v] at core
  have cast : (D : ℝ) = ((sys.toCoreLabels.outerCopies G).filter (G.Incident v)).card +
      ((sys.toCoreLabels.coreCopies G i).filter (G.Incident v)).card := by
    exact_mod_cast split
  linarith

/-- Twice the number of copies of `J'`, counted at their ends. -/
theorem outer_card_le (reg : G.Regular D) (ξ0 : 0 ≤ ξ) :
    (2 * (sys.toCoreLabels.outerCopies G).card : ℝ) ≤
      (univ.filter fun v => sys.part v = none).card * D +
        Fintype.card V * (r * ξ * Fintype.card V) := by
  have total := G.sum_incident_card (sys.toCoreLabels.outerCopies G)
  have bound (v : V) : (((sys.toCoreLabels.outerCopies G).filter (G.Incident v)).card : ℝ) ≤
      (if sys.part v = none then (D : ℝ) else r * ξ * Fintype.card V) := by
    by_cases hv : sys.part v = none
    · rw [ite_eq_left hv]
      have le : ((sys.toCoreLabels.outerCopies G).filter (G.Incident v)).card ≤ G.degree v :=
        card_le_card fun e he => G.mem_incidentEdges.mpr (mem_filter.mp he).2
      rw [reg v] at le
      exact_mod_cast le
    · rw [ite_eq_right hv]
      obtain ⟨i,pv⟩ := Option.ne_none_iff_exists'.mp hv
      exact sys.outerDegree_le reg pv
  have sum : (∑ v, (((sys.toCoreLabels.outerCopies G).filter (G.Incident v)).card : ℝ)) ≤
      ∑ v, (if sys.part v = none then (D : ℝ) else r * ξ * Fintype.card V) :=
    sum_le_sum fun v _ => bound v
  rw [← Nat.cast_sum,total,sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at sum
  have rest : ((univ.filter fun v => ¬ sys.part v = none).card : ℝ) ≤ Fintype.card V := by
    exact_mod_cast card_le_univ _
  have nonneg : 0 ≤ (r : ℝ) * ξ * Fintype.card V := by positivity
  have scaled := mul_le_mul_of_nonneg_right rest nonneg
  push_cast at sum
  linarith

end CoreSystem

end Overfull.V64
