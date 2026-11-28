import Overfull.PhysicalPieces
import Overfull.SparsePaletteWeights
import Overfull.GraphPacking

/-! The fractional palette weights on original edges give fractional
triangle weights on the actual augmented simple graph. -/

namespace Overfull.PalettePacking
open Finset SimpleGraph SwitchAssembly PhysicalPieces
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Finset C)

abbrev Req := Resource G C
abbrev Tile := G.edgeSet × C

noncomputable def allowedTiles : Finset (Tile G (C:=C)) :=
  univ.filter (fun t => t.2 ∈ OrdinaryWeights.allowed G P t.1)

noncomputable def support (t : Tile G (C:=C)) : Finset (Req G (C:=C)) :=
  insert (.inl t.1) (t.1.val.toFinset.image (fun v => Sum.inr (v,t.2)))

omit [Fintype V] [Fintype C] [DecidableRel G.Adj] in
theorem support_left (t : Tile G (C:=C)) (e : G.edgeSet) :
    Sum.inl e ∈ support G t ↔ e=t.1 := by simp [support]

omit [Fintype V] [Fintype C] [DecidableRel G.Adj] in
theorem support_right (t : Tile G (C:=C)) (v : V) (c : C) :
    Sum.inr (v,c) ∈ support G t ↔ v∈t.1.val ∧ c=t.2 := by
  simp [support,eq_comm]

omit [DecidableEq V] in
theorem allowed_iff (t : Tile G (C:=C)) :
    t∈allowedTiles G P ↔ ∀ v∈t.1.val, t.2∈P v := by
  have e := congrArg Subtype.val (OrdinaryWeights.forget_orient G t.1)
  change s((OrdinaryWeights.orient G t.1).val.1,(OrdinaryWeights.orient G t.1).val.2)=t.1.val at e
  simp only [allowedTiles,mem_filter,mem_univ,true_and,OrdinaryWeights.allowed,mem_inter]
  rw [← e]
  simp [Sym2.mem_iff]

theorem support_host (t : Tile G (C:=C)) (ht : t∈allowedTiles G P) (a : Req G (C:=C))
    (ha : a∈support G t) : physical G a ∈ (host G P).edgeSet := by
  rcases a with e|⟨v,c⟩
  · have eq := (support_left G t e).mp ha
    obtain ⟨⟨x,y⟩,pair⟩ := Sym2.mk_surjective e.val
    have hv := e.property
    rw [← pair] at hv
    change e.val.map Sum.inl ∈ (host G P).edgeSet
    rw [← pair]
    exact G.mem_edgeSet.mp hv
  · obtain ⟨hv,rfl⟩ := (support_right G t v c).mp ha
    exact (allowed_iff G P t).mp ht _ hv

omit [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [DecidableRel G.Adj] in
theorem resource_of_edge (e : (host G P).edgeSet) :
    ∃ a : Req G (C:=C), physical G a=e.val ∧ a∈augmentedEdges G (fun v => (P v:Set C)) := by
  obtain ⟨s,h⟩ := Sym2.mk_surjective e.val
  have he := e.property
  rw [← h] at he
  rcases s with ⟨(x|x),(y|y)⟩
  · exact ⟨.inl ⟨s(x,y),G.mem_edgeSet.mpr he⟩,h,trivial⟩
  · exact ⟨.inr (x,y),h,he⟩
  · exact ⟨.inr (y,x),(Sym2.eq_swap ..).trans h,he⟩
  · exact he.elim

/-- The identities for original edges and for vertex-colour incidences are
the two cases of the same incidence equation. -/
theorem resource_weights (frac : SparsePaletteWeights.OrdinaryFractional G P) :
    ∃ w : Tile G (C:=C) → ℝ, (∀ t ∈ allowedTiles G P, 0≤w t ∧ w t≤2/(Fintype.card C:ℝ)) ∧
      ∀ a ∈ augmentedEdges G (fun v => (P v:Set C)),
        ∑ t ∈ allowedTiles G P, (if a∈support G t then w t else 0)=1 := by
  classical
  obtain ⟨w,rows,cols,bounds⟩ := frac
  refine ⟨fun t => w t.1 t.2,fun t ht => bounds t.1 t.2 (mem_filter.mp ht).2,?_⟩
  intro a ha
  have extendSum : (∑ t ∈ allowedTiles G P, (if a∈support G t then w t.1 t.2 else 0)) =
      ∑ t : Tile G (C:=C), (if a∈support G t then w t.1 t.2 else 0) := by
    apply sum_subset (subset_univ _)
    intro t _ ht
    have h : t.2∉OrdinaryWeights.allowed G P t.1 := fun hc => ht (mem_filter.mpr ⟨mem_univ _,hc⟩)
    simp [(rows t.1).2 _ h]
  rw [extendSum,Fintype.sum_prod_type]
  rcases a with e|⟨v,c⟩
  · simp only [support_left]
    simpa [Finset.sum_ite_irrel] using (rows e).1
  · simp only [support_right]
    simp_rw [ite_and]
    simpa [OrdinaryWeights.star,Finset.sum_filter] using cols v c ha

end Overfull.PalettePacking
