import Overfull.CriticalHighCharge
import Overfull.CriticalMiddleCharge
import Overfull.CriticalDonorCap

namespace Overfull.CaoChen
open SimpleGraph Finset CriticalDischarging

/-- The switching lemmas of the first paper yield the whole first
discharging estimate. A degree cutoff above e⁻³ suffices for the lower
range, independently of the graph. -/
theorem middle_degrees_of_switching (hi : BoundedIntersections) (lo : RowDisjointness) :
    MiddleDegrees := by
  intro e ep e1
  obtain ⟨N,hN⟩ := large_charge_of_intersections hi ep e1
  obtain ⟨k,hk⟩ := exists_nat_gt (1/e^3)
  refine ⟨max k 2,N,le_max_right ..,?_⟩
  intro V _ _ G _ large hc x kx dx
  by_cases small : (G.degree x:ℝ) ≤ e*G.maxDegree
  · have fit : (k:ℝ) ≤ G.degree x := by exact_mod_cast ((le_max_left ..).trans kx : k≤G.degree x)
    have bound := (div_lt_iff₀ (pow_pos ep 3)).mp (hk.trans_le fit)
    exact middle_charge_of_disjointness lo G hc ep e1 x (by omega) small dx (by linarith [mul_comm (G.degree x:ℝ) (e^3)])
  · exact hN V G large hc x (le_of_not_ge small) dx

/-- The qualitative local estimates used in the published average-degree
argument suffice for its graph-uniform conclusion. -/
theorem average_from_switching (hi : BoundedIntersections) (lo : RowDisjointness)
    (donors : BoundedLowDegrees) : GeneralAssembly.CaoChen :=
  caoChen_of_bounded_donors (middle_degrees_of_switching hi lo) donors

end Overfull.CaoChen
