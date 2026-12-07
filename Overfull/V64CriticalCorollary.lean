import Overfull.V64CriticalFeasibleCover
import Overfull.V64SimpleCriticalExamples

/-! The four parts of Corollary 12.1 and both sharpness families with
the common large-order threshold of the manuscript. -/

namespace Overfull.V64

open Finset
open scoped Classical

structure CriticalConclusions {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E) (r d : ℕ) : Prop where
  odd : Odd G.order
  alternative : G.CriticalAlternative d
  above_threshold : r*(2*((G.order-1)/8)-1) < d → Fintype.card E = d*(G.order/2)+1 ∧ G.deficiency d = d-2
  independent : ∀ I : Finset V, G.inducedEdges I = ∅ → I.card ≤ (G.order-1)/2
  overfull_partition : ¬ G.Feasible d → ∀ e : E, ∃ (F : Finset E) (M : Fin (d-2) → Finset E),
    e ∈ F ∧ G.TwoFactorWithOneOddCycle F ∧ G.PartitionsComplement F M ∧ ∀ i, (G.uncoveredBy (M i)).card = 1
  feasible_partition : G.Feasible d → ∃ (F : Finset E) (M : Fin (d-2) → Finset E),
    G.TwoFactorWithOneOddCycle F ∧ G.PartitionsComplement F M ∧
    ∃ j, (G.uncoveredBy (M j)).card = 3 ∧ ∀ i ≠ j, (G.uncoveredBy (M i)).card = 1
  every_edge : ∀ e, ∃ F : Finset E, G.SpanningTwoFactor F ∧ e ∈ F
  feasible_cover : G.Feasible d → ∃ T : Fin d → Finset E, (∀ t, G.SpanningTwoFactor (T t)) ∧ ∀ e, ∃ t, e ∈ T t
  average : G.averageDegree = (d:ℝ)-G.deficiency d/G.order
  lower : (d:ℝ)-r+(r+2)/G.order ≤ G.averageDegree
  strict_lower : (2*d+2)/3 < (d:ℝ)-r+(r+2)/G.order
  equality : G.averageDegree = (d:ℝ)-r+(r+2)/G.order ↔ d = r*(G.order-1)
  simple_degrees : G.MultiplicityLE 1 → G.Feasible d → ∃ a : ℕ, 2 ≤ a ∧ a ≤ (d+1)/2 ∧ G.HasSimpleCriticalDegrees d a

/-- **Corollary 12.1**, including the examples in (3) and (4). -/
theorem critical_corollary (edmonds : EdmondsMatchingPolytopeTheorem) (eight : PlantholtEight)
    (nine : PlantholtTipnisNine) (ten : PlantholtTipnisTen) (c : ℝ) (cp : 0 < c) (c1 : c < 1) :
    ∃ n₀ : ℕ, 0 < n₀ ∧
    (∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (r d : ℕ),
      0 < r → n₀ ≤ G.order → G.Critical d → G.MultiplicityLE r → (r:ℝ)*G.order ≤ (5-c)*d →
      CriticalConclusions G r d) ∧
    (∀ r n : ℕ, 0 < r → n₀ ≤ n → Odd n → ∃ (k : ℕ) (s : Fin k),
      let G := CriticalEquality.graph s r
      let d := r*(n-1)
      G.order = n ∧ G.MultiplicityLE r ∧ G.Critical d ∧ (r:ℝ)*n ≤ (5-c)*d ∧
      G.averageDegree = (d:ℝ)-r+(r+2)/n) ∧
    (∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ a : ℕ, 2 ≤ a → a ≤ (d+1)/2 →
      ∃ T : SharpExpansion.FiniteGraph, n₀ ≤ T.graph.order ∧ T.graph.order = 4*evenOrder d 1 (by decide)+1 ∧
        T.graph.Feasible d ∧ T.graph.MultiplicityLE 1 ∧ T.graph.Critical d ∧
        (T.graph.order:ℝ) ≤ (5-c)*d ∧ T.graph.HasSimpleCriticalDegrees d a) := by
  obtain ⟨A,_,classify⟩ := critical_density edmonds ten c cp c1
  obtain ⟨B,_,partition⟩ := critical_factor_partition edmonds ten c cp c1
  obtain ⟨C,_,cover⟩ := critical_feasible_factor_cover edmonds eight nine ten c cp c1
  obtain ⟨D,_,simple⟩ := simple_critical_degrees edmonds ten c cp c1
  obtain ⟨L,lp,examples⟩ := critical_equality_examples edmonds ten c c1
  let N := max L (max A (max B (max C D)))
  refine ⟨N,lp.trans_le (le_max_left ..),?_,fun r n rp nbig => examples r n rp ((le_max_left ..).trans nbig),?_⟩
  · intro V E _ _ G r d rp big crit cap dense
    have sz : max L (max A (max B (max C D))) ≤ G.order := big
    obtain ⟨parity,alt,thresh,avg,lo,strict,eq⟩ := classify _ _ G r d rp (by omega) crit cap dense
    obtain ⟨ind,over,part⟩ := partition _ _ G r d rp (by omega) crit cap dense
    have cov (f : G.Feasible d) := cover _ _ G r d rp (by omega) crit cap f dense
    refine ⟨parity,alt,thresh,ind,over,part,?_,cov,avg,lo,strict,eq,?_⟩
    · intro e
      by_cases f : G.Feasible d
      · obtain ⟨T,fac,all⟩ := cov f
        obtain ⟨i,hi⟩ := all e
        exact ⟨_,fac i,hi⟩
      · obtain ⟨T,_,he,fac,_⟩ := over f e
        exact ⟨T,fac.1,he⟩
    · intro s f
      exact simple _ _ G d (by omega) crit s f ((le_mul_of_one_le_left (Nat.cast_nonneg G.order)
        (by exact_mod_cast rp : (1:ℝ) ≤ r)).trans dense)
  · obtain ⟨d₀,fam⟩ := simple_critical_examples edmonds eight nine ten c cp c1
    refine ⟨max d₀ N,?_⟩
    intro d ds a lo hi
    obtain ⟨T,ord,f,s,crit,dense,degs⟩ := fam d (by omega) a lo hi
    have cap : d ≤ evenOrder d 1 (by decide)-1 := by simpa using evenOrder_capacity d (by decide : 0 < 1)
    exact ⟨T,by omega,ord,f,s,crit,dense,degs⟩

end Overfull.V64
