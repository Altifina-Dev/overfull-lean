import Overfull.V64SimpleCriticalTheorem
import Overfull.V64SimpleCriticalConstruction
import Overfull.V64CriticalConnectivity
import Overfull.V64GeneralClassStructure

/-! The converse construction in Corollary 12.1(4), uniformly in a. -/

namespace Overfull.V64

open Finset
open scoped Classical

theorem simple_critical_examples (edmonds : EdmondsMatchingPolytopeTheorem) (eight : PlantholtEight)
    (nine : PlantholtTipnisNine) (ten : PlantholtTipnisTen) (c : ℝ) (cp : 0 < c) (c1 : c < 1) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ a : ℕ, 2 ≤ a → a ≤ (d+1)/2 →
      ∃ T : SharpExpansion.FiniteGraph, T.graph.order = 4*evenOrder d 1 (by decide)+1 ∧
        T.graph.Feasible d ∧ T.graph.MultiplicityLE 1 ∧ T.graph.Critical d ∧
        (T.graph.order:ℝ) ≤ (5-c)*d ∧ T.graph.HasSimpleCriticalDegrees d a := by
  obtain ⟨N,_,endpoint⟩ := endpoint_structure_of_edmonds edmonds eight nine ten
  obtain ⟨K,_,classify⟩ := simple_critical_degrees edmonds ten c cp c1
  obtain ⟨L,hL⟩ := exists_nat_ge (9/(1-c))
  refine ⟨max 7 (max N (max K L)),?_⟩
  intro d big a low high
  have large : 6 < d := by omega
  obtain ⟨T,ord,f,simple,bad,u,du⟩ := SharpExpansion.prescribed_simple_deletion large low high
  let G := T.graph
  let q := evenOrder d 1 (by decide)
  have size : G.order = 4*q+1 := ord
  have qlow : d ≤ q-1 := by simpa [q] using evenOrder_capacity d (by decide : 0 < 1)
  have qhigh : q < d+3 := by simpa [q] using evenOrder_predecessor d (by decide : 0 < 1)
  have dense : (G.order:ℝ) ≤ (5-c)*d := by
    have grow : 9 ≤ (1-c)*(d:ℝ) := by
      have le : (9:ℝ)/(1-c) ≤ d := hL.trans (by exact_mod_cast (show L ≤ d by omega))
      linarith only [(div_le_iff₀ (by linarith : 0 < 1-c)).mp le,mul_comm (d:ℝ) (1-c)]
    have upper : (G.order:ℝ) ≤ 4*d+9 := by exact_mod_cast (show G.order ≤ 4*d+9 by omega)
    linarith
  have en := endpoint (D := d) (r := 1) (by decide) (G := G)
    (show N ≤ G.order by omega) (by omega) f simple bad (Or.inl ord)
  obtain ⟨S,hs⟩ := G.exists_minimalObstruction bad
  obtain ⟨X,fam⟩ := en.1.1
  have desc := (en.1.2 X fam S).mp hs
  obtain ⟨whole,deficit,deletions⟩ := (en.2 X fam S desc).2.2.1 ord
  rw [whole] at hs
  have connected := Multigraph.connected_of_minimal_top ⟨u⟩ bad hs
  have maximum : G.maxDegree = d := by
    apply le_antisymm (Finset.sup_le fun v _ => f.1 v)
    by_contra! less
    change G.maxDegree < d at less
    have all (v : T.Vertex) : 1 ≤ d-G.degree v := by
      exact Nat.sub_pos_of_lt ((G.degree_le_maxDegree v).trans_lt less)
    have h := sum_le_sum (s := (univ : Finset T.Vertex)) (f := fun _ => 1)
      (g := fun v => d-G.degree v) fun v _ => all v
    change G.deficiency d = d at deficit
    have bound : G.order ≤ G.deficiency d := by simpa [Multigraph.order,Multigraph.deficiency] using h
    omega
  have crit : G.Critical d := ⟨connected,maximum,bad,deletions⟩
  obtain ⟨b,bl,bh,degs⟩ := classify _ _ G d (by omega) crit simple f dense
  have eq : a = b := by
    obtain ⟨x,y,w,_,_,_,_,_,_,dx,dy,dw,below⟩ := degs
    have A : G.degree u = a := du
    rcases (below u).mp (by omega) with rfl | rfl | rfl <;> omega
  exact ⟨T,ord,f,simple,crit,dense,eq ▸ degs⟩

end Overfull.V64
