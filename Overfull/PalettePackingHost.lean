import Overfull.PalettePackingWeights

namespace Overfull.PalettePacking
open SimpleGraph Finset PhysicalPieces SwitchAssembly TriangleRemoval
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Finset C)

abbrev LegalTile := ↥(allowedTiles G P)

noncomputable def triangleEdges (t : LegalTile G P) : Finset (host G P).edgeSet :=
  (support G t.val).attach.image (fun a => ⟨physical G a.val,support_host G P t.val t.property a.val a.property⟩)

theorem mem_triangle (t : LegalTile G P) (e : (host G P).edgeSet) (a : Req G (C:=C))
    (ha : physical G a=e.val) : e∈triangleEdges G P t ↔ a∈support G t.val := by
  constructor
  · intro hit
    obtain ⟨w,_,eq⟩ := mem_image.mp hit
    have same := physical_injective G ((congrArg Subtype.val eq).trans ha.symm)
    exact same ▸ w.property
  · intro hit
    exact mem_image.mpr ⟨⟨a,hit⟩,mem_attach _ _,Subtype.ext ha⟩

theorem triangleEdges_injective : Function.Injective (triangleEdges G P) := by
  intro t u eq
  have same (a : Req G (C:=C)) (h : a∈support G t.val) : a∈support G u.val := by
    let e : (host G P).edgeSet := ⟨physical G a,support_host G P t.val t.property a h⟩
    apply (mem_triangle G P u e a rfl).mp
    rw [← eq]
    exact (mem_triangle G P t e a rfl).mpr h
  have re : t.val.1=u.val.1 := (support_left G _ _).mp (same _ ((support_left G _ _).mpr rfl))
  let v := (OrdinaryWeights.orient G t.val.1).val.1
  have hv : v∈t.val.1.val := by
    have h := congrArg Subtype.val (OrdinaryWeights.forget_orient G t.val.1)
    rw [← h]
    exact Sym2.mem_mk_left _ _
  have co := ((support_right G _ _ _).mp (same _ ((support_right G _ _ _).mpr ⟨hv,rfl⟩))).2
  exact Subtype.ext (Prod.ext re co)

theorem tile_is_triangle (t : LegalTile G P) : GraphTriangle (host G P) (triangleEdges G P t) := by
  let e := t.val.1
  let c := t.val.2
  let x := (OrdinaryWeights.orient G e).val.1
  let y := (OrdinaryWeights.orient G e).val.2
  have pair : s(x,y)=e.val := congrArg Subtype.val (OrdinaryWeights.forget_orient G e)
  have ne : x≠y := (OrdinaryWeights.orient G e).property.ne
  let a : V ⊕ C := .inl x
  let b : V ⊕ C := .inl y
  let z : V ⊕ C := .inr c
  refine ⟨a,b,z,fun h => ne (Sum.inl.inj h),Sum.inl_ne_inr,Sum.inr_ne_inl,?_⟩
  have phys : (triangleEdges G P t).image Subtype.val = (support G t.val).image (physical G) := by
    ext f
    constructor
    · rintro hf
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
      obtain ⟨v,_,rfl⟩ := mem_image.mp hg
      exact mem_image.mpr ⟨v.val,v.property,rfl⟩
    · intro hf
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
      let g : (host G P).edgeSet := ⟨physical G v,support_host G P t.val t.property v hv⟩
      exact mem_image.mpr ⟨g,(mem_triangle G P t g v rfl).mpr hv,rfl⟩
  rw [phys]
  change (insert (.inl e) (e.val.toFinset.image (fun v => Sum.inr (v,c)))).image (physical G) =
    {s(a,b),s(b,z),s(z,a)}
  simp only [Finset.image_insert]
  change insert (e.val.map Sum.inl) _ = _
  rw [← pair,Sym2.toFinset_mk_eq]
  simp only [image_insert,image_singleton,physical,Sym2.map_mk]
  rw [show s(z,a)=s(a,z) by exact Sym2.eq_swap ..]
  exact congrArg (insert s(a,b)) (Finset.pair_comm ..)

/-- The actual augmented graph now has the weighted family assumed by the
packing lemma. Every member still carries its original edge and colour. -/
theorem host_fractional (frac : SparsePaletteWeights.OrdinaryFractional G P) :
    ∃ W : Finset (host G P).edgeSet → ℝ,
      let F := univ.image (triangleEdges G P)
      (∀ t∈F, GraphTriangle (host G P) t ∧ 0≤W t ∧ W t≤2/(Fintype.card C:ℝ)) ∧
      (∀ e : (host G P).edgeSet, ∑ t∈F, (if e∈t then W t else 0)=1) := by
  classical
  obtain ⟨w,bound,mass⟩ := resource_weights G P frac
  let W (s : Finset (host G P).edgeSet) :=
    if found : ∃ t, triangleEdges G P t=s then w (Classical.choose found).val else 0
  have atTile (t : LegalTile G P) : W (triangleEdges G P t)=w t.val := by
    have ex : ∃ u, triangleEdges G P u=triangleEdges G P t := ⟨t,rfl⟩
    simp only [W,dite_eq_left ex]
    rw [triangleEdges_injective G P (Classical.choose_spec ex)]
  refine ⟨W,?_,?_⟩
  · intro s hs
    obtain ⟨t,_,rfl⟩ := mem_image.mp hs
    exact ⟨tile_is_triangle G P t,(atTile t) ▸ bound _ t.property⟩
  · intro e
    obtain ⟨a,ha,allowed⟩ := resource_of_edge G P e
    rw [sum_image (fun t _ u _ eq => triangleEdges_injective G P eq)]
    simp_rw [mem_triangle G P _ e a ha,atTile]
    exact (Finset.sum_attach (allowedTiles G P) (fun t => if a∈support G t then w t else 0)).trans (mass a allowed)

end Overfull.PalettePacking
