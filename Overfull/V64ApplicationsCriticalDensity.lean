import Overfull.V64ApplicationsCritical
import Overfull.V64ApplicationsPetersen
import Overfull.V64SheetDegrees
import Overfull.V64Main
import Mathlib.Tactic.FieldSimp

/-! Structural alternatives and the sharp average-degree inequality for
critical multigraphs in the general structural range, Corollary 12.1. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] (G : Overfull.V64.Multigraph V E)

noncomputable def averageDegree : ℝ := 2 * Fintype.card E / G.order

theorem averageDegree_eq {d : ℕ} (pos : 0 < G.order) (bound : ∀ v, G.degree v ≤ d) :
    G.averageDegree = d - G.deficiency d / (G.order : ℝ) := by
  have ds := G.sum_degree
  have total : G.deficiency d + 2 * Fintype.card E = G.order * d := by
    rw [← ds,deficiency,← sum_add_distrib]
    have eq (v : V) : d - G.degree v + G.degree v = d := Nat.sub_add_cancel (bound v)
    simp [order,eq]
  have realTotal : (G.deficiency d : ℝ) + 2 * Fintype.card E = (G.order : ℝ)*d := by exact_mod_cast total
  unfold averageDegree
  have posR : (0 : ℝ) < G.order := by exact_mod_cast pos
  field_simp
  linarith

theorem maxDegree_le_multiplicity_order {r : ℕ} (cap : G.MultiplicityLE r) :
    G.maxDegree ≤ r * (G.order-1) := by
  apply Finset.sup_le
  intro v _
  rw [← WeightedPartition.sum_multiplicity G v,← sum_erase_add _ _ (mem_univ v),G.multiplicity_self,add_zero]
  have le := sum_le_sum (s := univ.erase v) (fun u _ => cap v u)
  simpa [order,Nat.mul_comm] using le

/-- In the feasible alternative the entire critical graph is the four-block
induced obstruction. -/
def CriticalAlternative (d : ℕ) : Prop :=
  (Odd G.order ∧ Fintype.card E = d * (G.order/2) + 1 ∧ G.deficiency d = d-2) ∨
  (G.Feasible d ∧ G.Tight d univ ∧ G.deficiency d = d ∧
    ∃ X : Fin 4 → Finset V, G.TightFamily d X ∧ G.DescribedObstruction d X (univ,univ))

theorem Critical.alternative {d : ℕ} (critical : G.Critical d)
    (classify : G.Feasible d → G.GeneralStructure d) : G.CriticalAlternative d := by
  by_cases no : G.NoOverfull d
  · have f : G.Feasible d := ⟨fun v => (G.degree_le_maxDegree v).trans_eq critical.2.1,no⟩
    exact Or.inr ⟨f,critical.tight_petersen G (classify f)⟩
  · exact Or.inl (critical.just_overfull G no)

theorem Critical.just_overfull_of_threshold {r d : ℕ} (rp : 0 < r) (critical : G.Critical d)
    (cap : G.MultiplicityLE r) (classify : G.Feasible d → G.GeneralStructure d)
    (threshold : r*(2*((G.order-1)/8)-1) < d) :
    Odd G.order ∧ Fintype.card E = d*(G.order/2)+1 ∧ G.deficiency d = d-2 := by
  rcases critical.alternative G classify with done | other
  · exact done
  · have lower := order_bound_of_generalStructure rp cap critical.2.2.1 (classify other.1)
    exact (general_count_impossible (Nat.zero_lt_of_lt threshold) rp threshold lower).elim

theorem Critical.averageDegree_bounds_of_count {r d : ℕ} (rp : 0 < r) (critical : G.Critical d)
    (cap : G.MultiplicityLE r) (alternative : G.CriticalAlternative d)
    (count : G.Feasible d → 4*(evenOrder d r rp-1)+5 ≤ G.order)
    (nlarge : 25 ≤ G.order) (high : 5*r ≤ d) :
    (d:ℝ)-r+(r+2)/(G.order:ℝ) ≤ G.averageDegree ∧
    (2*d+2)/3 < (d:ℝ)-r+(r+2)/(G.order:ℝ) ∧
    (G.averageDegree = (d:ℝ)-r+(r+2)/(G.order:ℝ) ↔ d = r*(G.order-1)) := by
  have nn : 0 < G.order := by omega
  have pos : (0 : ℝ) < G.order := by exact_mod_cast nn
  have maxBound : d ≤ r*(G.order-1) := critical.2.1 ▸ G.maxDegree_le_multiplicity_order cap
  have count : (G.deficiency d + 2 ≤ r*(G.order-1)) ∧
      (G.deficiency d+2 = r*(G.order-1) ↔ d = r*(G.order-1)) := by
    rcases alternative with ⟨_,_,hd⟩ | ⟨f,_,hd,_⟩
    · have eq : G.deficiency d+2 = d := by omega
      rw [eq]
      exact ⟨maxBound,Iff.rfl⟩
    · have pack := count f
      have capacity := evenOrder_capacity d rp
      have scale := Nat.mul_le_mul_left r pack
      have q := evenOrder_two_le d rp
      have nminus : r*(G.order-1)+r = r*G.order := by
        rw [← Nat.mul_add_one]
        congr 1
        omega
      have strict : d+2 < r*(G.order-1) := by
        nlinarith only [capacity,scale,nminus,rp]
      rw [hd]
      exact ⟨strict.le,by omega⟩
  have rn : ((G.order-1:ℕ):ℝ) = (G.order:ℝ)-1 := by exact_mod_cast Nat.cast_sub (show 1 ≤ G.order by omega) (R := ℝ)
  have limit : (G.deficiency d:ℝ)+2 ≤ (r:ℝ)*(G.order-1:ℝ) := by
    rw [← rn]
    exact_mod_cast count.1
  have avg := G.averageDegree_eq nn (fun v => (G.degree_le_maxDegree v).trans_eq critical.2.1)
  have gap : (G.averageDegree - ((d:ℝ)-r+(r+2)/(G.order:ℝ))) * G.order =
      (r:ℝ)*(G.order-1:ℝ) - G.deficiency d - 2 := by
    rw [avg]
    field_simp
    nlinarith only
  have H : (3:ℝ)*r+2 ≤ d := by exact_mod_cast (show 3*r+2 ≤ d by omega)
  have rat : (0 : ℝ) < ((r:ℝ)+2)/G.order := div_pos (by positivity) pos
  refine ⟨?_,by linarith,?_⟩
  · exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right pos).mp (gap.trans_ge (by linarith)))
  · constructor
    · intro equal
      rw [equal,sub_self,zero_mul] at gap
      apply count.2.mp
      have eq : (G.deficiency d:ℝ)+2 = (r:ℝ)*((G.order-1:ℕ):ℝ) := by rw [rn]; linarith
      exact_mod_cast eq
    · intro equal
      have eq : (G.deficiency d:ℝ)+2 = (r:ℝ)*((G.order-1:ℕ):ℝ) := by exact_mod_cast count.2.mpr equal
      rw [rn] at eq
      have zero : (G.averageDegree - ((d:ℝ)-r+(r+2)/(G.order:ℝ))) * G.order = 0 := by linarith only [gap,eq]
      exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right pos.ne')

theorem Critical.averageDegree_bounds {r d : ℕ} (rp : 0 < r) (critical : G.Critical d)
    (cap : G.MultiplicityLE r) (classify : G.Feasible d → G.GeneralStructure d)
    (nlarge : 25 ≤ G.order) (high : 5*r ≤ d) :
    (d:ℝ)-r+(r+2)/(G.order:ℝ) ≤ G.averageDegree ∧
    (2*d+2)/3 < (d:ℝ)-r+(r+2)/(G.order:ℝ) ∧
    (G.averageDegree = (d:ℝ)-r+(r+2)/(G.order:ℝ) ↔ d = r*(G.order-1)) :=
  critical.averageDegree_bounds_of_count G rp cap (critical.alternative G classify)
    (fun f => order_bound_of_generalStructure rp cap critical.2.2.1 (classify f)) nlarge high

end Overfull.V64.Multigraph

namespace Overfull.V64

/-- Corollary 12.1(1) and the inequalities and equality criterion in (3),
with the same degree range and uniformity in r as Theorem 1.4. -/
theorem critical_density_of_structure (structureThm : StructureTheorem) (c : ℝ)
    (cp : 0 < c) (c1 : c < 1) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (r n m d : ℕ) (G : Multigraph (Fin n) (Fin m)),
      0 < r → n₀ ≤ n → G.Critical d → G.MultiplicityLE r → (r:ℝ)*n ≤ (5-c)*d →
      G.CriticalAlternative d ∧
      (r*(2*((n-1)/8)-1) < d → Odd n ∧ m = d*(n/2)+1 ∧ G.deficiency d = d-2) ∧
      ((d:ℝ)-r+(r+2)/n ≤ G.averageDegree) ∧ ((2*d+2)/3 < (d:ℝ)-r+(r+2)/n) ∧
      (G.averageDegree = (d:ℝ)-r+(r+2)/n ↔ d = r*(n-1)) := by
  obtain ⟨N,_,structural,_⟩ := structureThm c cp c1
  refine ⟨max N 25,by omega,?_⟩
  intro r n m d G rp nlarge crit cap dense
  have size : 25 ≤ n := by omega
  have nr : (25 : ℝ) ≤ n := by exact_mod_cast size
  have rpR : (0 : ℝ) ≤ r := by positivity
  have cd : 0 ≤ c*(d:ℝ) := mul_nonneg cp.le (Nat.cast_nonneg _)
  have highR : (5:ℝ)*r ≤ d := by
    nlinarith only [dense, mul_le_mul_of_nonneg_left nr rpR, cd]
  have high : 5*r ≤ d := by exact_mod_cast highR
  have positive : 0 < d := by omega
  have above : d < G.chromaticIndex := lt_of_not_ge (fun h => crit.2.2.1 (G.colorable_of_chromaticIndex_le h))
  have classify (f : G.Feasible d) : G.GeneralStructure d :=
    (structural n m d r rp G (by omega) positive f cap above).2.1 dense
  refine ⟨crit.alternative G classify,fun threshold => ?_,?_⟩
  · simpa only [Multigraph.order,Fintype.card_fin] using
      crit.just_overfull_of_threshold G rp cap classify (by simpa only [Multigraph.order,Fintype.card_fin] using threshold)
  · simpa only [Multigraph.order,Fintype.card_fin] using
      crit.averageDegree_bounds G rp cap classify (by simpa only [Multigraph.order,Fintype.card_fin] using size) high

end Overfull.V64
