import Overfull.PalettePackingHost
import Overfull.ReserveCleanup

namespace Overfull.PalettePacking
open SimpleGraph Finset PhysicalPieces SwitchAssembly TriangleRemoval Reserve
open scoped Classical

noncomputable instance hostDec {V C : Type} (G : SimpleGraph V) (P : V → Finset C) :
    DecidableRel (host G P).Adj := fun _ _ => Classical.propDecidable _

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Finset C)

noncomputable def pairs (t : LegalTile G P) : Finset (Sym2 (V ⊕ C)) := (triangleEdges G P t).image Subtype.val

omit [DecidableRel G.Adj] in
private theorem uncovered_degree (T : Finset (Finset (host G P).edgeSet)) (v : V ⊕ C) :
    (atVertex ((host G P).edgeFinset \ (T.biUnion id).image Subtype.val) v).card =
    (starEdges (host G P) v \ T.biUnion id).card := by
  classical
  let H := host G P
  rw [← card_image_of_injective (starEdges H v \ T.biUnion id) Subtype.val_injective]
  apply congrArg card
  ext e
  constructor
  · intro he
    obtain ⟨hf,hv⟩ := mem_filter.mp he
    obtain ⟨hh,notCovered⟩ := mem_sdiff.mp hf
    let x : H.edgeSet := ⟨e,H.mem_edgeFinset.mp hh⟩
    refine mem_image.mpr ⟨x,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hv⟩,?_⟩,rfl⟩
    exact fun hx => notCovered (mem_image_of_mem Subtype.val hx)
  · intro he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    obtain ⟨hs,notCovered⟩ := mem_sdiff.mp hx
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨H.mem_edgeFinset.mpr x.property,?_⟩,(mem_filter.mp hs).2⟩
    intro covered
    obtain ⟨y,hy,eq⟩ := mem_image.mp covered
    exact notCovered ((Subtype.ext eq : y=x) ▸ hy)

/-- Apply the weighted packing theorem directly to legal palette triangles
of the residual augmented graph. Its output is indexed by actual original
edges and colours, and the remainder is measured on physical edges. -/
theorem near_full_palette (a lam μ : ℝ) (ha : 0<a) (hlam : 0≤lam) (hμ : 0<μ) :
    ∃ κ : ℝ, 0<κ ∧ ∃ m₀ : ℕ, 0<m₀ ∧ ∀ m : ℕ, m₀≤m →
      ∀ (V C : Type) [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
      (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Finset C),
      (Fintype.card (V ⊕ C):ℝ)≤μ*m → a*(m:ℝ)^2≤(host G P).edgeFinset.card →
      2/(Fintype.card C:ℝ) ≤ lam/m → SparsePaletteWeights.OrdinaryFractional G P →
      ∃ S : Finset (LegalTile G P), (S : Set (LegalTile G P)).PairwiseDisjoint (pairs G P) ∧
        ∀ v, ((atVertex ((host G P).edgeFinset \ S.biUnion (pairs G P)) v).card:ℝ)≤3*μ*(m:ℝ)^(1-κ) := by
  classical
  obtain ⟨κ,kp,m₀,mp,pack⟩ := weighted_graph_packing a lam μ ha hlam hμ
  refine ⟨κ,kp,m₀,mp,?_⟩
  intro m hm V C _ _ _ _ G _ P order dense weights frac
  obtain ⟨W,ok,unit⟩ := host_fractional G P frac
  obtain ⟨T,sub,apart,loss⟩ := pack m hm _ (host G P) _ W order dense
    (fun t ht => (ok t ht).1) (fun t ht => ⟨(ok t ht).2.1,(ok t ht).2.2.trans weights⟩) unit
  let S := univ.filter (fun t : LegalTile G P => triangleEdges G P t∈T)
  have S_eq : S.image (triangleEdges G P)=T := by
    ext x
    constructor
    · intro h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp ht).2
    · intro h
      obtain ⟨t,_,rfl⟩ := mem_image.mp (sub h)
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  refine ⟨S,?_,?_⟩
  · intro t ht u hu ne
    apply Finset.disjoint_left.mpr
    intro e et eu
    obtain ⟨x,hx,ex⟩ := mem_image.mp et
    obtain ⟨y,hy,ey⟩ := mem_image.mp eu
    have same : x=y := Subtype.ext (ex.trans ey.symm)
    exact Finset.disjoint_left.mp (apart (mem_filter.mp ht).2 (mem_filter.mp hu).2
      (fun eq => ne (triangleEdges_injective G P eq))) hx (same ▸ hy)
  · intro v
    have eq : S.biUnion (pairs G P)=(T.biUnion id).image Subtype.val := by
      ext e
      constructor
      · intro he
        obtain ⟨t,ht,et⟩ := mem_biUnion.mp he
        obtain ⟨x,hx,rfl⟩ := mem_image.mp et
        exact mem_image.mpr ⟨x,mem_biUnion.mpr ⟨_,(mem_filter.mp ht).2,hx⟩,rfl⟩
      · intro he
        obtain ⟨x,hx,rfl⟩ := mem_image.mp he
        obtain ⟨z,hz,inside⟩ := mem_biUnion.mp hx
        obtain ⟨t,ht,rfl⟩ := mem_image.mp (S_eq.symm ▸ hz)
        exact mem_biUnion.mpr ⟨t,ht,mem_image.mpr ⟨x,inside,rfl⟩⟩
    rw [eq,uncovered_degree]
    exact loss v

end Overfull.PalettePacking
