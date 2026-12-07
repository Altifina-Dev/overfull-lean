import Overfull.V64Endpoint
import Overfull.V64CutCounts
import Mathlib.Tactic.Linarith

/-! Compare any tight odd obstruction shore with four prescribed disjoint
tight odd sets, as in the four-prescribed-sets argument of Section 11. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype E] {G : Overfull.V64.Multigraph V E}

private theorem overlap_edges (U B : Finset V) :
    G.inducedEdgeCount U + G.inducedEdgeCount B ≤
      G.inducedEdgeCount (U \ B) + G.inducedEdgeCount (B \ U) + ∑ v ∈ U ∩ B, G.degree v := by
  simp only [count_internal,sum_ends,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  simp only [internal,endsIn,mem_inter,mem_sdiff]
  split_ifs <;> grind

private theorem disjoint_family_edges {k : ℕ} (X : Fin k → Finset V)
    (apart : ∀ i j, i ≠ j → Disjoint (X i) (X j)) :
    ∑ i, G.inducedEdgeCount (X i) ≤ G.inducedEdgeCount (univ.biUnion X) := by
  have edges : (univ.biUnion fun i => G.inducedEdges (X i)) ⊆ G.inducedEdges (univ.biUnion X) := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    obtain ⟨a,b⟩ := G.mem_inducedEdges.mp hi
    exact G.mem_inducedEdges.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,a⟩,mem_biUnion.mpr ⟨i,mem_univ _,b⟩⟩
  have h := card_le_card edges
  rw [card_biUnion] at h
  · exact h
  · intro i _ j _ ne
    exact disjoint_left.mpr fun _ a b => disjoint_left.mp (apart i j ne)
      (G.mem_inducedEdges.mp a).1 (G.mem_inducedEdges.mp b).1

theorem tight_family_overlap {d r : ℕ} (degrees : ∀ v, G.degree v ≤ d) (cap : G.MultiplicityLE r)
    {U : Finset V} (tight : G.Tight d U) {X : Fin 4 → Finset V} (family : G.TightFamily d X) :
    let B := univ.biUnion X
    let W := U \ B
    let Z := B \ U
    (W.card+Z.card)*d ≤ r*W.card*(W.card-1) + r*Z.card*(Z.card-1) + 5*d := by
  classical
  intro B W Z
  let Y := U ∩ B
  have ucount : 2*G.inducedEdgeCount U + d = U.card*d := by
    rw [tight.2,Nat.mul_comm d,← Nat.add_one_mul,Nat.sub_add_cancel tight.1.pos]
  have blocks (i : Fin 4) : 2*G.inducedEdgeCount (X i) + d = (X i).card*d := by
    have xi := (family.1 i).2
    rw [xi.2,Nat.mul_comm d,← Nat.add_one_mul,Nat.sub_add_cancel xi.1.pos]
  have totals := sum_congr (s₁ := (univ : Finset (Fin 4))) rfl (fun i _ => blocks i)
  rw [sum_add_distrib,← mul_sum,← sum_mul] at totals
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at totals
  have unionCard : B.card = ∑ i, (X i).card := card_biUnion (fun i _ j _ ne => family.2 i j ne)
  have both := overlap_edges (G := G) U B
  have limit : (∑ v ∈ Y, G.degree v) ≤ Y.card*d := by
    calc _ ≤ ∑ _v ∈ Y, d := sum_le_sum fun v _ => degrees v
         _ = _ := by simp
  have cover : ∑ i, G.inducedEdgeCount (X i) ≤ G.inducedEdgeCount B := disjoint_family_edges X family.2
  have unionCounts : W.card + Y.card = U.card := card_sdiff_add_card_inter U B
  have outsideCounts : Z.card + Y.card = B.card := by
    change (B \ U).card + (U ∩ B).card = B.card
    rw [inter_comm U B]
    exact card_sdiff_add_card_inter B U
  change G.inducedEdgeCount U + G.inducedEdgeCount B ≤ G.inducedEdgeCount W + G.inducedEdgeCount Z + ∑ v ∈ Y, G.degree v at both
  rw [← unionCard,← outsideCounts,Nat.add_mul] at totals
  rw [← unionCounts,Nat.add_mul] at ucount
  rw [Nat.add_mul]
  have w := G.twice_inducedEdgeCount_le cap W
  have z := G.twice_inducedEdgeCount_le cap Z
  nlinarith only [totals,ucount,limit,cover,both,w,z]

end Overfull.V64.Multigraph
