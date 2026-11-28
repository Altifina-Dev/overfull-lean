import Overfull.PaletteFinish

/-! A physical reserve or absorber has exactly the resources represented
by its original edges and vertex--colour incidences. -/
namespace Overfull.PaletteFinish
open Finset SimpleGraph PalettePacking PaletteBalance PhysicalPieces SwitchAssembly
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Finset C)

theorem resources_image (S : Finset (Req G (C:=C))) :
    resources G (S.image (physical G))=S := by
  ext a
  simp only [resources,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨e,he,eq⟩
    exact physical_injective G eq ▸ he
  · intro ha
    exact ⟨a,ha,rfl⟩

theorem image_resources (S : Finset (Sym2 (V ⊕ C))) (inside : S⊆(host G P).edgeFinset) :
    (resources G S).image (physical G)=S := by
  ext e
  constructor
  · rintro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hx).2
  · intro he
    let f : (host G P).edgeSet := ⟨e,SimpleGraph.mem_edgeFinset.mp (inside he)⟩
    obtain ⟨a,h,_⟩ := resource_of_edge G P f
    have eq : physical G a=e := h
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,eq ▸ he⟩,eq⟩

theorem tiled_sub {S : Finset (Req G (C:=C))} (ok : Tiled G P S) :
    S.image (physical G)⊆(host G P).edgeFinset := by
  obtain ⟨use,legal,_,cover⟩ := ok
  intro e he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  obtain ⟨t,⟨used,hit⟩,_⟩ := cover a ha
  apply SimpleGraph.mem_edgeFinset.mpr
  apply support_host G P t ((allowed_iff G P t).mpr (legal t used))
  change a∈(PalettePacking.support G t : Set _)
  rwa [support_eq]

theorem resource_gap {W K R D : Finset (Sym2 (V ⊕ C))} (sub : W \ (K∪R) ⊆ D) :
    resources G W \ (resources G K∪resources G R) ⊆ resources G D := by
  intro a h
  obtain ⟨inW,out⟩ := mem_sdiff.mp h
  refine mem_filter.mpr ⟨mem_univ _,sub (mem_sdiff.mpr ⟨(mem_filter.mp inW).2,?_⟩)⟩
  intro inside
  rcases mem_union.mp inside with hK|hR
  · exact out (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hK⟩))
  · exact out (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hR⟩))

end Overfull.PaletteFinish
