import Overfull.V64CriticalEqualityFamily
import Overfull.V64ApplicationsCriticalDensity

/-! The two consequences stated after Corollary 12.1. The prescribed
color bound may exceed the maximum degree in the deletion-critical case.
The second conclusion requires no criticality. -/

namespace Overfull.V64

open Finset
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E)

private theorem full_overfull_count {d : ℕ} (connected : G.Connected) (no : ¬ G.NoOverfull d)
    (deletions : ∀ e, (G.onEdges (univ.erase e)).Colorable d) :
    Odd G.order ∧ 2*Fintype.card E=d*(G.order-1)+2 := by
  obtain ⟨X,hx,high⟩ : ∃ X : Finset V, Odd X.card ∧ d*(X.card-1)<2*G.inducedEdgeCount X :=
    by simpa [Multigraph.NoOverfull,not_forall] using no
  obtain ⟨k,card⟩ := hx
  have eq : X = univ := by
    by_contra proper
    obtain ⟨e,he⟩ := connected.2 X (card_pos.mp (by omega)) proper
    have le := (G.onEdges (univ.erase e)).noOverfull_of_colorable (deletions e) X ⟨k,card⟩
    rw [G.inducedEdgeCount_erase_edge,erase_eq_of_notMem he.2] at le
    exact high.not_ge le
  subst X
  have size : G.order = 2*k+1 := by simpa [Multigraph.order] using card
  rw [G.inducedEdgeCount_univ,show (univ : Finset V).card-1=2*k by omega] at high
  have hE : 0 < Fintype.card E := by omega
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp hE
  have le := (G.onEdges (univ.erase e)).inducedEdgeCount_le_of_colorable (deletions e) (univ : Finset V)
  have all : G.inducedEdges univ = univ := by ext; simp
  rw [G.inducedEdgeCount_erase_edge,all,card_erase_of_mem (mem_univ e),card_univ,card_univ] at le
  change Fintype.card E-1 ≤ d*(G.order/2) at le
  rw [show G.order/2=k by omega] at le
  have twice : d*(2*k)=2*(d*k) := by ring
  exact ⟨⟨k,size⟩,by rw [show G.order-1=2*k by omega]; omega⟩

omit [Fintype V] in
private theorem average_witness {r d : ℕ} (cap : G.MultiplicityLE r) (no : ¬G.NoOverfull d) :
    ∃ X : Finset V, Odd X.card ∧ 3 ≤ X.card ∧
      (d:ℝ)-r+3/X.card ≤ (G.inducedOn X).averageDegree := by
  obtain ⟨X,hx,high⟩ : ∃ X : Finset V, Odd X.card ∧ d*(X.card-1)<2*G.inducedEdgeCount X :=
    by simpa [Multigraph.NoOverfull,not_forall] using no
  have bound := G.twice_inducedEdgeCount_le cap X
  obtain ⟨j,card⟩ := hx
  have m : X.card-1=2*j := by omega
  have size : 3 ≤ X.card := by
    by_contra! h
    have z : X.card-1=0 := by omega
    rw [z,Nat.mul_zero] at bound high
    omega
  have plus : d*(X.card-1)+2 ≤ 2*G.inducedEdgeCount X := by
    rw [m,show d*(2*j)=2*(d*j) by ring] at high ⊢
    omega
  have wide : d+1 ≤ r*X.card := by
    by_contra! h
    have upper := Nat.mul_le_mul_right (X.card-1) (show r*X.card ≤ d by omega)
    omega
  refine ⟨X,⟨j,card⟩,size,?_⟩
  have pos : (0:ℝ) < X.card := by exact_mod_cast (show 0<X.card by omega)
  have add : (d:ℝ)*((X.card:ℝ)-1)+2 ≤ 2*(G.inducedEdgeCount X:ℝ) := by
    rw [←Nat.cast_one,←Nat.cast_sub (show 1 ≤ X.card by omega)]
    exact_mod_cast plus
  have lower : (d:ℝ)+1 ≤ r*(X.card:ℝ) := by exact_mod_cast wide
  have den : (G.inducedOn X).order = X.card := Fintype.card_coe _
  rw [Multigraph.averageDegree,den,Fintype.card_coe]
  change (d:ℝ)-r+3/X.card ≤ 2*(G.inducedEdgeCount X:ℝ)/X.card
  rw [le_div_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne']
  nlinarith only [add,lower]

/-- At the stronger threshold, arbitrary edge-critical chromatic index
forces the spanning just-overfull graph. Every noncolorable graph has the
stated high-average-degree odd induced subgraph. -/
theorem critical_past_maximum (edmonds : EdmondsMatchingPolytopeTheorem) (ten : PlantholtTipnisTen) :
    ∃ N : ℕ, 0 < N ∧ ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (r : ℕ),
      0 < r → N ≤ G.order → G.MultiplicityLE r → r*(2*((G.order-1)/8)-1) < G.maxDegree →
      G.maxDegree < G.chromaticIndex →
      (G.Connected → (∀ e, (G.onEdges (univ.erase e)).chromaticIndex < G.chromaticIndex) →
        Odd G.order ∧ 2*Fintype.card E=(G.chromaticIndex-1)*(G.order-1)+2) ∧
      ∃ X : Finset V, Odd X.card ∧ 3 ≤ X.card ∧
        (G.maxDegree:ℝ)-r+3/X.card ≤ (G.inducedOn X).averageDegree := by
  obtain ⟨N,pos,rule⟩ := (prescribedDegree_of_edmonds edmonds ten).for_finite_types
  refine ⟨N,pos,?_⟩
  intro V E _ _ G r rp big cap threshold high
  have bad (d : ℕ) (lower : G.maxDegree ≤ d) (upper : d < G.chromaticIndex) : ¬G.NoOverfull d := by
    intro no
    have col := rule V E G r d rp big cap ⟨fun v => (G.degree_le_maxDegree v).trans lower,no⟩
      (threshold.trans_le lower)
    exact upper.not_ge (G.chromaticIndex_le_of_colorable col)
  constructor
  · intro conn del
    exact full_overfull_count G conn (bad _ (by omega) (by omega)) (fun e =>
      (G.onEdges (univ.erase e)).colorable_of_chromaticIndex_le (by have := del e; omega))
  · exact average_witness G cap (bad _ le_rfl high)

end Overfull.V64
