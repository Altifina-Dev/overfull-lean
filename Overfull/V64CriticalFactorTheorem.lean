import Overfull.V64CriticalFeasibleFactors

/-! The prescribed-factor, matching-partition and independence conclusions
of Corollary 12.1(2). -/

namespace Overfull.V64

open Finset
open scoped Classical

theorem critical_factor_partition (edmonds : EdmondsMatchingPolytopeTheorem) (ten : PlantholtTipnisTen)
    (c : ℝ) (cp : 0 < c) (c1 : c < 1) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (r d : ℕ),
      0 < r → n₀ ≤ G.order → G.Critical d → G.MultiplicityLE r → (r:ℝ)*G.order ≤ (5-c)*d →
      (∀ I : Finset V, G.inducedEdges I = ∅ → I.card ≤ (G.order-1)/2) ∧
      (¬ G.Feasible d → ∀ e : E, ∃ (F : Finset E) (M : Fin (d-2) → Finset E),
        e ∈ F ∧ G.TwoFactorWithOneOddCycle F ∧ G.PartitionsComplement F M ∧
        ∀ i, (G.uncoveredBy (M i)).card = 1) ∧
      (G.Feasible d → ∃ (F : Finset E) (M : Fin (d-2) → Finset E),
        G.TwoFactorWithOneOddCycle F ∧ G.PartitionsComplement F M ∧
        ∃ j, (G.uncoveredBy (M j)).card = 3 ∧ ∀ i ≠ j, (G.uncoveredBy (M i)).card = 1) := by
  obtain ⟨N,_,H⟩ := critical_density edmonds ten c cp c1
  refine ⟨max N 2,by omega,?_⟩
  intro V E _ _ G r d rp large crit cap dense
  obtain ⟨odd,alt,_⟩ := H V E G r d rp (by omega) crit cap dense
  have reindex : G.order/2 = (G.order-1)/2 := by obtain ⟨k,hk⟩ := odd; omega
  have dp : 0 < d := by
    have size : (0:ℝ) < G.order := by exact_mod_cast (show 0 < G.order by omega)
    have pos := mul_pos (show (0:ℝ) < r by exact_mod_cast rp) size
    by_contra! h
    have eq : d = 0 := by omega
    simp [eq] at dense
    linarith
  rcases alt with ⟨_,over,_⟩ | ⟨f,tight,df,_⟩
  · have factors := crit.prescribed_twoFactor_just_overfull G odd over
    have existsEdge : Nonempty E := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨e⟩ := existsEdge
    obtain ⟨F,_,_,fac,_,_⟩ := factors e
    refine ⟨fun I h => reindex ▸ G.independent_card_of_spanningTwoFactor fac.1 h,fun _ => factors,?_⟩
    intro f
    have bound := f.2 univ (by simpa only [Multigraph.order,card_univ] using odd)
    rw [G.inducedEdgeCount_univ,card_univ] at bound
    obtain ⟨k,hk⟩ := odd
    change 2*Fintype.card E ≤ d*(G.order-1) at bound
    rw [show G.order-1=2*k by omega, Nat.mul_left_comm d 2] at bound
    rw [show G.order/2=k by omega] at over
    omega
  · have factors := crit.twoFactor_feasible G dp (by omega) tight df
    refine ⟨?_,fun nf => (nf f).elim,fun _ => factors⟩
    obtain ⟨F,_,fac,_,_⟩ := factors
    exact fun I h => reindex ▸ G.independent_card_of_spanningTwoFactor fac.1 h

end Overfull.V64
