import Overfull.V64SharpAttachmentExpansion
import Overfull.V64SharpDistribute
import Overfull.V64DetachmentCounts

/-! Separate w₄ into t vertices. Truncate only its two unexpanded
neighbor bundles and measure the boundary by its actual labeled edges. -/

namespace Overfull.V64.SharpExpansion

open Finset Multigraph
open scoped Classical

private theorem cross_le_original {V E I : Type*} [Fintype E] (G : Multigraph V E) (z : V)
    (A : Finset E) (assign : A → I) (a : {v : V // v ≠ z}) (i : I) :
    (G.detachVertex z A assign).multiplicity (.inl a) (.inr i) ≤ G.multiplicity z a.val := by
  rw [G.multiplicity_detachVertex_cross]
  exact card_le_card_of_injOn Subtype.val (fun e he => mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp he).2.2⟩) (fun _ _ _ _ eq => Subtype.ext eq)

theorem capped_detachment {n D r t : ℕ} (s : AttachmentStage n 0 D r t) (hn : 4 ≤ n)
    (hr : 0 < r) (ht : 0 < t) (large : 4*r ≤ D) :
    let R := s.T.graph
    let z := s.mark 0
    ∃ (A : Finset s.T.Edge) (assign : A → Fin t),
      R.inducedEdges (univ.erase z) ⊆ A ∧
      let H := R.detachVertex z A assign
      H.MultiplicityLE r ∧ H.maxDegree = D ∧
      (H.boundaryEdges (detachedTips z (Fin t))).card = min D (2*(t*r)+2*r-1) := by
  classical
  intro R z
  let w := s.mark 1
  let u := s.mark 2
  let B := R.parallelEdges z w
  let C := R.parallelEdges z u
  have zw : z ≠ w := fun eq => (by decide : (0 : Fin 3) ≠ 1) (s.mark.injective eq)
  have zu : z ≠ u := fun eq => (by decide : (0 : Fin 3) ≠ 2) (s.mark.injective eq)
  have wu : w ≠ u := fun eq => (by decide : (1 : Fin 3) ≠ 2) (s.mark.injective eq)
  have dis : Disjoint B C := disjoint_left.mpr (by
    intro e hb hc
    have b : R.Joins z w e := (mem_filter.mp hb).2
    have c : R.Joins z u e := (mem_filter.mp hc).2
    rcases b with b | b <;> rcases c with c | c <;> rw [b] at c <;> simp_all)
  obtain ⟨p⟩ := distribute dis ht hr
  let A := p.keep
  let assign := p.assign
  let H := R.detachVertex z A assign
  have atZ (e : s.T.Edge) (he : e ∈ B ∪ C) : R.Incident z e := by
    rcases mem_union.mp he with b | c
    · exact ((R.joins_iff_incident_distinct _ _ e).mp (mem_filter.mp b).2).2.1
    · exact ((R.joins_iff_incident_distinct _ _ e).mp (mem_filter.mp c).2).2.1
  have retain : R.inducedEdges (univ.erase z) ⊆ A := by
    intro e he
    apply p.other
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    have ends := R.mem_inducedEdges.mp he
    intro h
    rcases atZ e h with a | b
    · exact (mem_erase.mp ends.1).1 a.symm
    · exact (mem_erase.mp ends.2).1 b.symm
  have principal (a b : s.T.Vertex) (heavy : r < R.multiplicity a b) : ProtectedPair s.mark a b := by
    have empty : s.X = ∅ := card_eq_zero.mp s.size
    exact (s.heavy a b heavy).resolve_right (by simp [empty])
  have oldBound (a b : {v : s.T.Vertex // v ≠ z}) : R.multiplicity a.val b.val ≤ r := by
    by_contra! h
    rcases principal _ _ h with h | h
    · exact a.property h.1
    · exact b.property h.1
  have crossBound (a : {v : s.T.Vertex // v ≠ z}) (i : Fin t) :
      H.multiplicity (.inl a) (.inr i) ≤ r := by
    rw [R.multiplicity_detachVertex_cross]
    by_cases aw : a.val = w
    · have mem (e : A) : e.val ∈ B ↔ R.Joins z w e.val := by simp [B,parallelEdges]
      simpa only [aw,mem] using p.boundB i
    by_cases au : a.val = u
    · have mem (e : A) : e.val ∈ C ↔ R.Joins z u e.val := by simp [C,parallelEdges]
      simpa only [au,mem] using p.boundC i
    have bound : R.multiplicity z a.val ≤ r := by
      by_contra! h
      rcases principal _ _ h with ⟨_,h | h⟩ | ⟨h,_⟩
      · exact aw h
      · exact au h
      · exact a.property h
    rw [← R.multiplicity_detachVertex_cross z A assign a i]
    exact (cross_le_original R z A assign a i).trans bound
  have cap : H.MultiplicityLE r := by
    rintro (a | a) (b | b)
    · rw [R.multiplicity_detachVertex_old]
      apply le_trans _ (oldBound a b)
      exact card_le_card (fun e he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩)
    · exact crossBound a b
    · exact (swap_multiplicity H _ _).le.trans (crossBound b a)
    · rw [R.multiplicity_detachVertex_tips]
      omega
  have spare : ∃ v : s.T.Vertex, v ≠ z ∧ v ≠ w ∧ v ≠ u := by
    by_contra! none
    have inclusion : (univ : Finset s.T.Vertex) ⊆ {z,w,u} := by
      intro v _
      simp only [mem_insert,mem_singleton]
      by_cases a : v = z
      · exact Or.inl a
      by_cases b : v = w
      · exact Or.inr (Or.inl b)
      exact Or.inr (Or.inr (none v a b))
    have small := card_le_card inclusion
    have total : (univ : Finset s.T.Vertex).card = n := (card_univ.trans s.order_eq)
    have atMost : ({z,w,u} : Finset s.T.Vertex).card ≤ 3 := by
      exact (card_insert_le ..).trans (Nat.add_le_add_right (card_le_two ..) 1)
    omega
  obtain ⟨v,vz,vw,vu⟩ := spare
  have unchanged : R.incidentEdges v ⊆ A := by
    intro e he
    apply p.other
    have hv := R.mem_incidentEdges.mp he
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro bad
    rcases mem_union.mp bad with b | c
    · have join : R.Joins z w e := (mem_filter.mp b).2
      rcases join with eq | eq <;> simp [Incident,eq,vz,vw] at hv
    · have join : R.Joins z u e := (mem_filter.mp c).2
      rcases join with eq | eq <;> simp [Incident,eq,vz,vu] at hv
  obtain ⟨M,perfect,twice⟩ := s.cover
  have matchCover := R.matchingCover_detachVertex z A assign (show R.MatchingCover 2 (2*D) from
    ⟨M,fun j => (perfect j).1,twice⟩)
  have feasible := H.feasible_of_matchingCover (t := 2) (by decide) matchCover
  have maximum : H.maxDegree = D := by
    apply le_antisymm (Finset.sup_le (fun a _ => feasible.1 a))
    have full := (R.degree_detachVertex_old_of_retained z A assign ⟨v,vz⟩ unchanged).trans (s.reg v)
    exact full.symm.le.trans (H.degree_le_maxDegree _)
  refine ⟨A,assign,retain,cap,maximum,?_⟩
  rw [R.boundaryEdges_detachedTips]
  have eq : A.filter (R.Incident z) = A ∩ R.incidentEdges z := by ext; simp
  have bSub : B ⊆ R.incidentEdges z := fun e he => R.mem_incidentEdges.mpr (atZ e (mem_union_left _ he))
  have cSub : C ⊆ R.incidentEdges z := fun e he => R.mem_incidentEdges.mpr (atZ e (mem_union_right _ he))
  have count := p.retained _ bSub cSub
  rw [eq,count]
  have degree : (R.incidentEdges z).card = D := s.reg z
  let c := SharpPetersen.attachments D r t
  have b : B.card = SharpPetersen.copies c 14 := s.spoke
  have c' : C.card = SharpPetersen.copies c 9 := s.pentagon
  rw [degree,b,c']
  have pred : D - (SharpPetersen.copies c 14 + SharpPetersen.copies c 9) = 2*r-1 := by
    have balance := SharpPetersen.attachment_balance (t := t) hr large
    change 2*r-1 + (SharpPetersen.copies c 14 + SharpPetersen.copies c 9) = D at balance
    omega
  obtain ⟨_,seven,_,_,total⟩ := SharpPetersen.attachment_bundles hr ht large
  rw [pred]
  change SharpPetersen.copies c 7 = 2*r-1 at seven
  change SharpPetersen.copies c 7 + min (t*r) (SharpPetersen.copies c 9) +
    min (t*r) (SharpPetersen.copies c 14) = _ at total
  omega

end Overfull.V64.SharpExpansion
