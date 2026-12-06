import Overfull.V64ApplicationsDetachment
import Overfull.V64ContractionCounts

/-! The old shore after detachment contains exactly the retained labels
avoiding the split vertex. Its edge boundary consists of all retained
labels that formerly met the split vertex. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E I : Type*} (G : Overfull.V64.Multigraph V E) (z : V)

noncomputable def detachedOld [Fintype V] (I : Type*) : Finset (DetachedVertex z I) := univ.map .inl
noncomputable def detachedTips (I : Type*) [Fintype I] : Finset (DetachedVertex z I) := univ.map .inr

@[simp] theorem card_detachedOld [Fintype V] (I : Type*) :
    (detachedOld z I).card = Fintype.card V - 1 := by
  simp [detachedOld,Fintype.card_subtype_compl (· = z)]

@[simp] theorem card_detachedTips (I : Type*) [Fintype I] :
    (detachedTips z I).card = Fintype.card I := by simp [detachedTips]

theorem detachedOld_eq_compl [Fintype V] (I : Type*) [Fintype I] :
    detachedOld z I = (detachedTips z I)ᶜ := by
  ext x
  cases x <;> simp [detachedOld,detachedTips]

@[simp] theorem mem_detachedOld_end [Fintype V] (i : I) (v : V) :
    detachEnd z i v ∈ detachedOld z I ↔ v ≠ z := by
  by_cases h : v = z <;> simp [detachedOld,detachEnd,h]

@[simp] theorem mem_detachedTips_end [Fintype I] (i : I) (v : V) :
    detachEnd z i v ∈ detachedTips z I ↔ v = z := by
  by_cases h : v = z <;> simp [detachedTips,detachEnd,h]

variable (A : Finset E) (assign : A → I)
local notation "H" => G.detachVertex z A assign

theorem mem_induced_detachedOld [Fintype V] (e : A) :
    e ∈ (H).inducedEdges (detachedOld z I) ↔ ¬ G.Incident z e.val := by
  simp [detachVertex,Incident,eq_comm]

/-- Every old original label has the same two old endpoints. -/
noncomputable def detachedOldEdgesEquiv [Fintype V] [Fintype E]
    (retain : G.inducedEdges (univ.erase z) ⊆ A) :
    (H).inducedEdges (detachedOld z I) ≃ G.inducedEdges (univ.erase z) where
  toFun e := ⟨e.val.val,by
    have h := (G.mem_induced_detachedOld z A assign _).mp e.property
    simpa [Incident,eq_comm] using h⟩
  invFun e := ⟨⟨e.val,retain e.property⟩,by
    apply (G.mem_induced_detachedOld z A assign _).mpr
    obtain ⟨a,b⟩ := G.mem_inducedEdges.mp e.property
    rintro (eq | eq)
    · exact (mem_erase.mp a).1 eq.symm
    · exact (mem_erase.mp b).1 eq.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem colorable_vertexDeletion_of_detachedOld [Fintype V] [Fintype E] {d : ℕ}
    (retain : G.inducedEdges (univ.erase z) ⊆ A)
    (h : ((H).inducedOn (detachedOld z I)).Colorable d) : (G.vertexDeletion z).Colorable d := by
  let k := G.detachedOldEdgesEquiv z A assign retain
  obtain ⟨c,hc⟩ := h
  refine ⟨c ∘ k.symm,?_⟩
  intro v e f he hf same
  let a : {t : V // t ≠ z} := ⟨v.val,(mem_erase.mp v.property).1⟩
  let u : detachedOld z I := ⟨.inl a,by simp [detachedOld]⟩
  have hit (e : G.inducedEdges (univ.erase z)) (inc : (G.vertexDeletion z).Incident v e) :
      ((H).inducedOn (detachedOld z I)).Incident u (k.symm e) :=
    ((H).incident_inducedOn_iff u _).mpr ((G.incident_detachVertex_old z A assign a _).mpr
      ((G.incident_inducedOn_iff v e).mp inc))
  exact k.symm.injective (hc (hit e he) (hit f hf) same)

theorem inducedEdgeCount_detachedOld [Fintype V] [Fintype E]
    (retain : G.inducedEdges (univ.erase z) ⊆ A) :
    (H).inducedEdgeCount (detachedOld z I) = G.inducedEdgeCount (univ.erase z) := by
  simpa only [inducedEdgeCount,Fintype.card_coe] using
    Fintype.card_congr (G.detachedOldEdgesEquiv z A assign retain)

theorem crosses_detachedTips_iff [Fintype I] (e : A) :
    (H).Crosses (detachedTips z I) e ↔ G.Incident z e.val := by
  rw [crosses_iff_ends]
  simp only [detachVertex,Prod.map_fst,Prod.map_snd,mem_detachedTips_end,Incident]
  have ne := G.loopless e.val
  grind

theorem boundaryEdges_detachedTips [Fintype I] :
    ((H).boundaryEdges (detachedTips z I)).card = (A.filter (G.Incident z)).card := by
  apply card_bij (fun (e : A) _ => e.val)
  · intro e he
    exact mem_filter.mpr ⟨e.property,(G.crosses_detachedTips_iff z A assign e).mp (mem_filter.mp he).2⟩
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · intro e he
    let b : A := ⟨e,(mem_filter.mp he).1⟩
    exact ⟨b,mem_filter.mpr ⟨mem_univ _,(G.crosses_detachedTips_iff z A assign b).mpr (mem_filter.mp he).2⟩,rfl⟩

theorem degree_detachVertex_old_of_retained [Fintype E] (u : {v : V // v ≠ z})
    (retain : G.incidentEdges u.val ⊆ A) : (H).degree (.inl u) = G.degree u.val := by
  rw [G.degree_detachVertex_old,degree]
  congr 1
  ext e
  simp only [mem_filter,mem_incidentEdges,and_iff_right_iff_imp]
  exact fun h => retain (G.mem_incidentEdges.mpr h)

theorem multiplicity_detachVertex_old_of_retained [Fintype E] (u v : {w : V // w ≠ z})
    (retain : G.parallelEdges u.val v.val ⊆ A) :
    (H).multiplicity (.inl u) (.inl v) = G.multiplicity u.val v.val := by
  rw [G.multiplicity_detachVertex_old,multiplicity]
  congr 1
  ext e
  simp only [parallelEdges,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
  exact fun h => retain (mem_filter.mpr ⟨mem_univ _,h⟩)

end Overfull.V64.Multigraph
