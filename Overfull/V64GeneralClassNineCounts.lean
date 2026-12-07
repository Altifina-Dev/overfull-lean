import Overfull.V64GeneralClass
import Overfull.V64AttachmentBoundsCounts

/-! Count the edges from the four prescribed block images to the five
old vertices, and to all vertices outside a minimal obstruction. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype E] {G : Overfull.V64.Multigraph V E}

noncomputable def interiorCopies {k : ℕ} (X : Fin k → Finset V) := univ.biUnion (fun i => G.inducedEdges (X i))

theorem card_interiorCopies {k : ℕ} (X : Fin k → Finset V) (apart : ∀ i j, i ≠ j → Disjoint (X i) (X j)) :
    (interiorCopies (G := G) X).card = ∑ i, G.inducedEdgeCount (X i) := by
  apply card_biUnion
  intro i _ j _ ne
  exact disjoint_left.mpr fun _ a b => disjoint_left.mp (apart i j ne)
    (G.mem_inducedEdges.mp a).1 (G.mem_inducedEdges.mp b).1

theorem interiorCopies_subset {k : ℕ} (X : Fin k → Finset V) :
    interiorCopies (G := G) X ⊆ G.inducedEdges (univ.biUnion X) := by
  intro e he
  obtain ⟨i,_,hit⟩ := mem_biUnion.mp he
  obtain ⟨a,b⟩ := G.mem_inducedEdges.mp hit
  exact G.mem_inducedEdges.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,a⟩,mem_biUnion.mpr ⟨i,mem_univ _,b⟩⟩

theorem interiorCopies_identity {D k : ℕ} {X : Fin k → Finset V} (family : G.TightFamily D X) :
    2*(interiorCopies (G := G) X).card + k*D = (univ.biUnion X).card * D := by
  have one (i) : 2*G.inducedEdgeCount (X i)+D = (X i).card * D := by
    have xi := (family.1 i).2
    rw [xi.2,Nat.mul_comm D,← Nat.add_one_mul,Nat.sub_add_cancel xi.1.pos]
  have totals := sum_congr (s₁ := (univ : Finset (Fin k))) rfl (fun i _ => one i)
  rw [sum_add_distrib,← mul_sum,← sum_mul] at totals
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at totals
  rw [card_interiorCopies _ family.2,card_biUnion (fun i _ j _ ne => family.2 i j ne)]
  exact totals

theorem cut_to_two_shores {B W Z : Finset V} (bw : Disjoint B W) (bz : Disjoint B Z) (wz : Disjoint W Z) :
    (G.edgesBetween B W).card+(G.edgesBetween B Z).card ≤ (G.boundaryEdges B).card := by
  rw [← card_union_of_disjoint (G.disjoint_edgesBetween bw wz)]
  exact card_le_card (union_subset (G.edgesBetween_subset_boundary bw) (G.edgesBetween_subset_boundary bz))

theorem nine_shore_counts [Fintype V] {D r : ℕ} (degrees : ∀ v, G.degree v ≤ D) (cap : G.MultiplicityLE r)
    {X : Fin 4 → Finset V} (family : G.TightFamily D X) {S : Finset V × Finset E}
    (desc : G.DescribedObstruction D X S) :
    let B := univ.biUnion X
    let W := S.1 \ B
    (G.edgesBetween B S.1ᶜ).card ≤ 10*r ∧ 4*D ≤ (G.edgesBetween B W).card + 20*r := by
  classical
  intro B W
  have sub : B ⊆ S.1 := desc.2.2.1
  have five : W.card = 5 := desc.2.2.2.1
  have bW : Disjoint B W := disjoint_sdiff
  have cover : B ∪ W = S.1 := union_sdiff_of_subset sub
  have order := card_sdiff_add_card_eq_card sub
  change W.card+B.card = S.1.card at order
  rw [five] at order
  have capW := G.twice_inducedEdgeCount_le cap W
  rw [five] at capW
  have interior := G.interiorCopies_identity family
  change 2*(interiorCopies (G := G) X).card + 4*D = B.card*D at interior
  have below := card_le_card (interiorCopies_subset (G := G) X)
  change (interiorCopies (G := G) X).card ≤ G.inducedEdgeCount B at below
  have shore := desc.2.1.2
  rw [← cover,G.inducedEdgeCount_union bW,cover,← order,show 5+B.card-1 = B.card+4 by omega,Nat.mul_add D,Nat.mul_comm D B.card] at shore
  have sum : ∑ v ∈ B,G.degree v ≤ B.card*D := by
    calc _ ≤ ∑ _v ∈ B,D := sum_le_sum fun v _ => degrees v
         _ = _ := by simp
  rw [G.sum_degree_shore] at sum
  have bz : Disjoint B S.1ᶜ := disjoint_compl_right.mono_left sub
  have wz : Disjoint W S.1ᶜ := disjoint_compl_right.mono_left sdiff_subset
  have both := cut_to_two_shores (G := G) bW bz wz
  constructor <;> omega

end Overfull.V64.Multigraph
