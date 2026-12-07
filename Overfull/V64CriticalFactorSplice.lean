import Overfull.V64CriticalFactors
import Overfull.V64ContractionGluing

/-! Gluing selected internal and crossing copies of a two-factor through
the fibers of a vertex partition. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E W : Type*} [Fintype V] [Fintype E] [Fintype W] (G : Multigraph V E) (π : V → W)
local notation "B" => vertexFiber π
local notation "K" => G.contract π

noncomputable def factorSplice (C : Finset (G.SurvivingEdge π)) (A : ∀ w, Finset (G.inducedEdges (B w))) :
    Finset E := C.image Subtype.val ∪ univ.biUnion (fun w => (A w).image Subtype.val)

theorem degree_factorSplice (C : Finset (G.SurvivingEdge π)) (A : ∀ w, Finset (G.inducedEdges (B w))) (v : V) :
    (G.onEdges (G.factorSplice π C A)).degree v = (G.onEdges (C.image Subtype.val)).degree v +
      ((G.inducedOn (B (π v))).onEdges (A (π v))).degree ⟨v,mem_vertexFiber.mpr rfl⟩ := by
  let I := univ.biUnion (fun w => (A w).image Subtype.val)
  have no : Disjoint (C.image Subtype.val) I := by
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨f,_,rfl⟩ := mem_image.mp he
    obtain ⟨w,_,b⟩ := mem_biUnion.mp hf
    obtain ⟨a,_,eq⟩ := mem_image.mp b
    have old := G.mem_inducedEdges.mp (eq ▸ a.property)
    exact f.property ((mem_vertexFiber.mp old.1).trans (mem_vertexFiber.mp old.2).symm)
  rw [factorSplice,G.degree_onEdges_union no]
  congr 1
  rw [G.degree_onEdges,(G.inducedOn _).degree_onEdges]
  have same : I.filter (G.Incident v) = ((A (π v)).filter (fun a => G.Incident v a.val)).image Subtype.val := by
    ext e
    constructor
    · intro he
      obtain ⟨a,_,hit⟩ := mem_biUnion.mp (mem_filter.mp he).1
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hit
      have inc := (mem_filter.mp he).2
      have ends := G.mem_inducedEdges.mp f.property
      have eq : π v = a := by
        rcases inc with h | h
        · exact (congrArg π h).trans (mem_vertexFiber.mp ends.1)
        · exact (congrArg π h).trans (mem_vertexFiber.mp ends.2)
      subst a
      exact mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,inc⟩,rfl⟩
    · rintro he
      obtain ⟨f,hf,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨π v,mem_univ _,mem_image.mpr ⟨f,(mem_filter.mp hf).1,rfl⟩⟩,
        (mem_filter.mp hf).2⟩
  rw [same,card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext e
  simp [G.incident_inducedOn_iff]

noncomputable def selectedBoundary (C : Finset (G.SurvivingEdge π)) (w : W) :
    Finset (G.boundaryEdges (B w)) :=
  univ.filter (fun b => ((G.fiberBoundaryEquiv π w) b).val ∈ C)

omit [Fintype W] in
theorem selectedBoundary_card (C : Finset (G.SurvivingEdge π)) (w : W) :
    (G.selectedBoundary π C w).card = ((K).onEdges C).degree w := by
  rw [(K).degree_onEdges]
  apply card_bij (fun b _ => ((G.fiberBoundaryEquiv π w) b).val)
  · intro b hb
    exact mem_filter.mpr ⟨(mem_filter.mp hb).2,(K).mem_incidentEdges.mp ((G.fiberBoundaryEquiv π w) b).property⟩
  · intro a _ b _ eq
    exact (G.fiberBoundaryEquiv π w).injective (Subtype.ext eq)
  · intro e he
    let x := (G.fiberBoundaryEquiv π w).symm ⟨e,(K).mem_incidentEdges.mpr (mem_filter.mp he).2⟩
    have eq : ((G.fiberBoundaryEquiv π w) x).val = e := congrArg Subtype.val ((G.fiberBoundaryEquiv π w).apply_symm_apply _)
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,eq ▸ (mem_filter.mp he).1⟩,eq⟩

omit [Fintype W] in
theorem crossingDegree_at (C : Finset (G.SurvivingEdge π)) (v : V) :
    (G.onEdges (C.image Subtype.val)).degree v =
      ((G.selectedBoundary π C (π v)).filter (fun b => G.Incident v b.val)).card := by
  rw [G.degree_onEdges]
  symm
  apply card_bij (fun b _ => b.val)
  · intro b hb
    exact mem_filter.mpr ⟨mem_image.mpr ⟨((G.fiberBoundaryEquiv π (π v)) b).val,
      (mem_filter.mp (mem_filter.mp hb).1).2,rfl⟩,(mem_filter.mp hb).2⟩
  · intro a _ b _ eq
    exact Subtype.ext eq
  · intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp (mem_filter.mp he).1
    have inc := (mem_filter.mp he).2
    have qinc : (K).Incident (π v) f := inc.elim (fun h => Or.inl (congrArg π h)) (fun h => Or.inr (congrArg π h))
    let b := (G.fiberBoundaryEquiv π (π v)).symm ⟨f,(K).mem_incidentEdges.mpr qinc⟩
    have eq : ((G.fiberBoundaryEquiv π (π v)) b).val = f := congrArg Subtype.val
      ((G.fiberBoundaryEquiv π (π v)).apply_symm_apply _)
    exact ⟨b,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,eq ▸ hf⟩,inc⟩,rfl⟩

end Overfull.V64.Multigraph
