import Overfull.CriticalLocalAssembly
import Overfull.CriticalRowSeparation

/-! The lower range of the first discharging step follows from the
two-edge recolouring and the disjointness of the selected rows. -/
namespace Overfull.CaoChen
open Finset SimpleGraph CriticalDischarging

theorem middle_degrees_from_intersections (hi : BoundedIntersections) : MiddleDegrees := by
  intro e ep e1
  obtain ⟨N,hN⟩ := large_charge_of_intersections hi ep e1
  obtain ⟨k,hk⟩ := exists_nat_gt (1/e^3)
  refine ⟨max k 2,max N 13,le_max_right ..,?_⟩
  intro V _ _ G _ large hc x kx dx
  have nd : 13≤G.maxDegree := (le_max_right ..).trans large
  by_cases small : (G.degree x:ℝ) ≤ e*G.maxDegree
  · have fit : (k:ℝ) ≤ G.degree x := by exact_mod_cast ((le_max_left ..).trans kx : k≤G.degree x)
    have bound := (div_lt_iff₀ (pow_pos ep 3)).mp (hk.trans_le fit)
    apply middle_charge_of_rows G hc ep x (by omega) small dx (by linarith [mul_comm (G.degree x:ℝ) (e^3)])
    intro y c hole
    have nv : 7≤Fintype.card V := by
      have cap : G.maxDegree ≤ Fintype.card V := G.maxDegree_le_of_forall_degree_le _
        (fun v => (G.degree_lt_card_verts v).le)
      omega
    have lim : (G.degree x:ℝ)+(1-e)*G.maxDegree≤G.maxDegree := by linarith
    exact ⟨row_containment c nv nd (hole.reverse c) (no_coloring G hc) le_rfl lim,
      selected_rows_pairwise c nv nd (hole.reverse c) (no_coloring G hc) le_rfl lim⟩
  · exact hN V G ((le_max_left ..).trans large) hc x (le_of_not_ge small) dx

theorem average_from_intersections (hi : BoundedIntersections) (donors : BoundedLowDegrees) :
    GeneralAssembly.CaoChen :=
  caoChen_of_bounded_donors (middle_degrees_from_intersections hi) donors

end Overfull.CaoChen
