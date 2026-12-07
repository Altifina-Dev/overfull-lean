import Overfull.V64SimpleCriticalDegrees

/-! The universal assertion of Corollary 12.1(4). -/

namespace Overfull.V64

open Finset
open scoped Classical

theorem simple_critical_degrees (edmonds : EdmondsMatchingPolytopeTheorem) (ten : PlantholtTipnisTen)
    (c : ℝ) (cp : 0 < c) (c1 : c < 1) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (d : ℕ),
      n₀ ≤ G.order → G.Critical d → G.MultiplicityLE 1 → G.Feasible d → (G.order:ℝ) ≤ (5-c)*d →
      ∃ a : ℕ, 2 ≤ a ∧ a ≤ (d+1)/2 ∧ G.HasSimpleCriticalDegrees d a := by
  obtain ⟨L,core⟩ := four_old_of_edmonds edmonds ten c cp c1
  refine ⟨max 35 (5*L),by omega,?_⟩
  intro V E _ _ G d big critical simple feasible dense
  have room : G.order ≤ 5*d := by
    have H : (G.order:ℝ) ≤ 5*d := by nlinarith only [dense,mul_nonneg cp.le (Nat.cast_nonneg d)]
    exact_mod_cast H
  have large : 6 < d := by omega
  obtain ⟨X,U,fam,desc⟩ := (core d 1 (by decide) (by omega) (by omega) V E G feasible simple
    critical.2.2.1 (by simpa [Multigraph.order] using dense)).1
  have eq := critical.subgraph_eq_top G (desc.noncolorable fam)
  have top : G.DescribedObstruction d X (univ,univ) := eq ▸ desc
  obtain ⟨b,R,z,obs,contraction⟩ := top.2.2.2.2
  obtain ⟨Q⟩ := contraction.outsideQuotient G (fun i => (fam.1 i).2)
  exact Q.simple_critical_degrees obs simple feasible large

end Overfull.V64
