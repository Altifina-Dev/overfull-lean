import Overfull.V64GeneralClassNineCounts

/-! Four of the five singleton vertices are common to every nine-vertex
obstruction for a fixed family of four blocks. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Overfull.V64.Multigraph V E}

omit [Fintype V] in
theorem sum_to_singletons (B W : Finset V) (dis : Disjoint B W) :
    (G.edgesBetween B W).card = ∑ w ∈ W, (G.edgesBetween B {w}).card := by
  classical
  have covers (v : V) : v ∈ W ↔ ∃ w : W, v ∈ ({w.val} : Finset V) := by simp
  have apart (u v : W) (ne : u ≠ v) : Disjoint ({u.val} : Finset V) {v.val} := by
    simpa using (fun eq => ne (Subtype.ext eq) : u.val ≠ v.val)
  rw [G.edgesBetween_comm B W,G.edgesBetween_sum_partition dis.symm _ covers apart]
  simp_rw [fun w : W => G.edgesBetween_comm {w.val} B]
  exact sum_attach W (fun w => (G.edgesBetween B {w}).card)

theorem four_common_old {D r : ℕ} (feasible : G.Feasible D) (cap : G.MultiplicityLE r) (large : 70*r < D)
    {X : Fin 4 → Finset V} (family : G.TightFamily D X) {S : Finset V × Finset E}
    (initial : G.DescribedObstruction D X S) :
    let B := univ.biUnion X
    ∃ C : Finset V, C.card = 4 ∧ Disjoint B C ∧
      ∀ T, G.DescribedObstruction D X T → ∃ v ∉ B ∪ C, T.1 = insert v (B ∪ C) := by
  classical
  intro B
  let W := S.1 \ B
  let n (v : V) := (G.edgesBetween B {v}).card
  let H := W.filter (fun v => 10*r < n v)
  have hits (v : V) : v ∈ H ↔ v ∈ W ∧ 10*r < n v := mem_filter
  have five : W.card = 5 := initial.2.2.2.1
  have dis : Disjoint B W := disjoint_sdiff
  have sub : H ⊆ W := filter_subset _ _
  have low := (nine_shore_counts feasible.1 cap family initial).2
  change 4*D ≤ (G.edgesBetween B W).card+20*r at low
  rw [sum_to_singletons B W dis] at low
  change 4*D ≤ (∑ w ∈ W,n w)+20*r at low
  have degree (w : V) (hw : w ∈ W) : n w ≤ D := by
    have away : Disjoint ({w} : Finset V) B := by simpa using (mem_sdiff.mp hw).2
    have upper := card_le_card (G.edgesBetween_subset_boundary away)
    rw [G.boundary_singleton,G.edgesBetween_comm] at upper
    exact upper.trans (feasible.1 w)
  have heavy : ∑ w ∈ H,n w ≤ H.card*D := by
    calc _ ≤ ∑ _w ∈ H,D := sum_le_sum fun w hw => degree w (sub hw)
         _ = _ := by simp
  have light : ∑ w ∈ W \ H,n w ≤ (W \ H).card*(10*r) := by
    calc _ ≤ ∑ _w ∈ W \ H,10*r := sum_le_sum fun w hw =>
            le_of_not_gt fun h => (mem_sdiff.mp hw).2 ((hits w).mpr ⟨(mem_sdiff.mp hw).1,h⟩)
         _ = _ := by simp
  have count : 4 ≤ H.card := by
    by_contra! h
    have sum := sum_sdiff sub (f := n)
    have hcard := card_sdiff_add_card_eq_card sub
    have hD := Nat.mul_le_mul_right D (show H.card ≤ 3 by omega)
    have lD := Nat.mul_le_mul_right (10*r) (show (W \ H).card ≤ 5 by omega)
    nlinarith only [low,large,heavy,light,sum,hD,lD]
  obtain ⟨C,csub,size⟩ := exists_subset_card_eq count
  have cW := csub.trans sub
  refine ⟨C,size,dis.mono_right cW,?_⟩
  intro T desc
  have bT : B ⊆ T.1 := desc.2.2.1
  have cT : C ⊆ T.1 \ B := by
    intro w hw
    have h := (hits w).mp (csub hw)
    refine mem_sdiff.mpr ⟨?_,(mem_sdiff.mp h.1).2⟩
    by_contra no
    have one : ({w} : Finset V) ⊆ T.1ᶜ := singleton_subset_iff.mpr (mem_compl.mpr no)
    have upper := (card_le_card (G.edgesBetween_mono_right B one)).trans (nine_shore_counts feasible.1 cap family desc).1
    exact (Nat.not_le_of_lt h.2) upper
  have old := card_sdiff_add_card_eq_card cT
  rw [desc.2.2.2.1,size] at old
  obtain ⟨v,hv⟩ := card_eq_one.mp (show ((T.1 \ B) \ C).card = 1 by omega)
  have rem : T.1 \ (B ∪ C) = {v} := by rw [← hv]; ext x; simp [not_or,and_assoc]
  have present : v ∈ T.1 \ (B ∪ C) := rem ▸ mem_singleton_self v
  refine ⟨v,(mem_sdiff.mp present).2,?_⟩
  have both : B ∪ C ⊆ T.1 := union_subset bT (cT.trans sdiff_subset)
  exact (union_sdiff_of_subset both).symm.trans (by rw [rem,union_singleton])

end Overfull.V64.Multigraph
