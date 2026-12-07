import Overfull.V64ContractionCounts
import Overfull.V64SharpDeletionCounts

/-! The contraction estimate in Lemma 13.2, including the case of the
exceptional deficiency root. The fibers are the current contraction blocks. -/

namespace Overfull.V69.LowCut

open Finset Overfull.V64 Overfull.V64.Multigraph
open scoped Classical

variable {V E W : Type*} [Fintype V] [Fintype E] [Fintype W]
variable (G : Multigraph V E) (π : V → W)

def Hypotheses (D r : ℕ) : Prop :=
  (G.Regular D ∧ G.MultiplicityLE r ∧ r * Fintype.card V < 6*D) ∨
    ∃ z : V, (∀ v, v ≠ z → G.degree v = D) ∧
      (∀ u v, u ≠ z → v ≠ z → G.multiplicity u v ≤ r) ∧
      r * (Fintype.card V - 1) < 5*D

omit [Fintype W] in
private theorem small_block {D r : ℕ} (w : W) (surj : Function.Surjective π)
    (regular : ∀ v ∈ vertexFiber π w, G.degree v = D)
    (cap : ∀ u ∈ vertexFiber π w, ∀ v ∈ vertexFiber π w, G.multiplicity u v ≤ r)
    (small : r * (vertexFiber π w).card ≤ D) : D ≤ (G.contract π).degree w := by
  let B := vertexFiber π w
  have positive : 0 < B.card := by
    obtain ⟨v,hv⟩ := surj w
    exact card_pos.mpr ⟨v,mem_vertexFiber.mpr hv⟩
  have localCap : (G.inducedOn B).MultiplicityLE r := by
    intro u v
    exact (G.multiplicity_inducedOn B u v).trans_le (cap _ u.property _ v.property)
  have bound := (G.inducedOn B).twice_inducedEdgeCount_le localCap univ
  have internal : 2 * G.inducedEdgeCount B ≤ r * B.card * (B.card-1) := by
    rw [Multigraph.inducedEdgeCount_univ] at bound
    simpa only [card_univ,Fintype.card_coe,Multigraph.inducedEdgeCount] using bound
  have sum := G.sum_degree_vertexFiber π w
  change (∑ v ∈ B, G.degree v) = 2*G.inducedEdgeCount B + _ at sum
  rw [sum_congr rfl regular, sum_const, smul_eq_mul] at sum
  change B.card * D = 2*G.inducedEdgeCount B + (G.contract π).degree w at sum
  change r * B.card ≤ D at small
  have factors := Nat.mul_le_mul_right (B.card-1) small
  have count : B.card-1+1 = B.card := by omega
  have identity : D*(B.card-1) + D = B.card * D := by
    rw [← Nat.mul_add_one, count, Nat.mul_comm]
  omega

private theorem density_from_blocks {D r b : ℕ} (A : Finset W)
    (budget : (Fintype.card W - A.card) + b ≤ 6)
    (volume : r * (liftedShore π A).card < b*D)
    (degree : ∀ w ∈ A, r*(vertexFiber π w).card ≤ D → D ≤ (G.contract π).degree w) :
    (Fintype.card W - 5) * D ≤ 2 * Fintype.card (G.SurvivingEdge π) := by
  let large := A.filter (fun w => D < r*(vertexFiber π w).card)
  let good := A \ large
  have sub : large ⊆ A := filter_subset ..
  have total : large.card*D ≤ r*(liftedShore π A).card := calc
    _ = ∑ _w ∈ large, D := by simp
    _ ≤ ∑ w ∈ large, r*(vertexFiber π w).card :=
      sum_le_sum (fun w hw => ((mem_filter.mp hw).2).le)
    _ ≤ ∑ w ∈ A, r*(vertexFiber π w).card := sum_le_sum_of_subset_of_nonneg sub (by simp)
    _ = _ := by rw [←mul_sum,←card_liftedShore]
  have few : large.card < b := Nat.lt_of_mul_lt_mul_right (total.trans_lt volume)
  have avail := A.card_le_univ
  have lg := card_le_card sub
  have amount : Fintype.card W - 5 ≤ good.card := by
    rw [show good = A \ large from rfl, card_sdiff_of_subset sub]
    omega
  calc
    _ ≤ good.card * D := Nat.mul_le_mul_right _ amount
    _ = ∑ _w ∈ good, D := by simp
    _ ≤ ∑ w ∈ good, (G.contract π).degree w := by
      apply sum_le_sum
      intro w hw
      obtain ⟨inside,outside⟩ := mem_sdiff.mp hw
      apply degree w inside
      by_contra! h
      exact outside (mem_filter.mpr ⟨inside,h⟩)
    _ ≤ ∑ w, (G.contract π).degree w := sum_le_univ_sum_of_nonneg (by simp)
    _ = _ := (G.contract π).sum_degree

theorem contraction_density {D r : ℕ} (h : Hypotheses G D r) (surj : Function.Surjective π) :
    (Fintype.card W - 5) * D ≤ 2 * Fintype.card (G.SurvivingEdge π) := by
  rcases h with ⟨reg,cap,size⟩ | ⟨z,reg,cap,size⟩
  · apply density_from_blocks G π (b := 6) univ (by simp)
    · simpa [liftedShore] using size
    · exact fun w _ => small_block G π w surj (fun v _ => reg v) (fun u _ v _ => cap u v)
  · let A : Finset W := univ.erase (π z)
    have order : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨π z⟩
    apply density_from_blocks G π (b := 5) A
    · simp [A, card_erase_of_mem]
      omega
    · have sub : liftedShore π A ⊆ univ.erase z := by
        intro v hv
        have away := (mem_erase.mp ((mem_liftedShore π A v).mp hv)).1
        exact mem_erase.mpr ⟨fun eq => away (congrArg π eq), mem_univ _⟩
      have count := card_le_card sub
      rw [card_erase_of_mem (mem_univ _),card_univ] at count
      exact (Nat.mul_le_mul_left r count).trans_lt size
    · intro w hw
      have away (v) (hv : v ∈ vertexFiber π w) : v ≠ z := by
        intro eq
        exact (mem_erase.mp hw).1 ((mem_vertexFiber.mp hv).symm.trans (congrArg π eq))
      exact small_block G π w surj (fun v hv => reg v (away v hv))
        (fun u hu v hv => cap u v (away u hu) (away v hv))

end Overfull.V69.LowCut
