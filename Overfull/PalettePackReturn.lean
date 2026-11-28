import Overfull.PaletteFinish
import Overfull.PaletteResidual
import Overfull.ReserveCleanup

/-! The near-full packing and the greedy cleanup can be used together on
the original host, even though the packing was constructed after deletion. -/
namespace Overfull.PalettePackReturn
open Finset SimpleGraph PalettePacking PaletteFinish PaletteResidual PhysicalPieces Reserve SwitchAssembly
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Finset C)

theorem pairs_formula (t : LegalTile G P) :
    pairs G P t=insert (t.val.1.val.map Sum.inl)
      (t.val.1.val.toFinset.image fun v => s(Sum.inl v,Sum.inr t.val.2)) := by
  rw [pairs_eq_image]
  simp [PalettePacking.support,physical,image_image,Function.comp_def]

theorem lift_tile (H : SimpleGraph V) [DecidableRel H.Adj] (Q : V → Finset C)
    (le : H≤G) (sub : ∀ v, Q v ⊆ P v) (t : LegalTile H Q) :
    ∃ u : LegalTile G P, pairs G P u=pairs H Q t := by
  let e : G.edgeSet := ⟨t.val.1.val,edgeSet_mono le t.val.1.property⟩
  have adm : (e,t.val.2)∈allowedTiles G P :=
    (allowed_iff G P _).mpr (fun v hv => sub v ((allowed_iff H Q _).mp t.property v hv))
  refine ⟨⟨(e,t.val.2),adm⟩,?_⟩
  rw [pairs_formula,pairs_formula]

theorem pack_sub (S : Finset (LegalTile G P)) :
    S.biUnion (pairs G P)⊆(host G P).edgeFinset := by
  intro e he
  obtain ⟨t,_,ht⟩ := mem_biUnion.mp he
  obtain ⟨u,_,rfl⟩ := mem_image.mp ht
  exact (host G P).mem_edgeFinset.mpr u.property

theorem res_subset {A B : Finset (Sym2 (V ⊕ C))} (sub : A⊆B) :
    resources G A ⊆ resources G B := fun _ h => mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp h).2⟩

theorem res_disjoint {A B : Finset (Sym2 (V ⊕ C))} (dis : Disjoint A B) :
    Disjoint (resources G A) (resources G B) :=
  Finset.disjoint_left.mpr fun _ ha hb => Finset.disjoint_left.mp dis (mem_filter.mp ha).2 (mem_filter.mp hb).2

theorem res_union (A B : Finset (Sym2 (V ⊕ C))) :
    resources G (A∪B)=resources G A∪resources G B := by ext a; simp [resources]

/-- The union of the two actual packings misses only the absorber and
some reserve edges. It is tiled in the original palettes and avoids the
absorber, with no hypothesis on the parity of the intermediate packing. -/
theorem recombine (D R : Finset (Sym2 (V ⊕ C)))
    (Dsub : D ⊆ (host G P).edgeFinset) (dr : Disjoint D R)
    (S : Finset (LegalTile (remainder G (D∪R)) (remainingPalette P (D∪R))))
    (apart : (S:Set _).PairwiseDisjoint (pairs (remainder G (D∪R)) (remainingPalette P (D∪R))))
    (tip : Sym2 (V ⊕ C) → V ⊕ C)
    (valid : let H := (host G P).edgeFinset
     let T := S.biUnion (pairs (remainder G (D∪R)) (remainingPalette P (D∪R)))
     let J := (H \ (D∪R)) \ T
     ∀ e∈J, tip e∈tips G P e ∧ sides Sym2.toFinset e (tip e)⊆D)
    (disjoint : let H := (host G P).edgeFinset
     let T := S.biUnion (pairs (remainder G (D∪R)) (remainingPalette P (D∪R)))
     let J := (H \ (D∪R)) \ T
     (J : Set _).PairwiseDisjoint (triangleAt tip)) :
    ∃ K, K⊆(host G P).edgeFinset ∧ Disjoint K R ∧ (host G P).edgeFinset \ (K∪R)⊆D ∧
      Tiled G P (resources G K) := by
  classical
  let H := (host G P).edgeFinset
  let T := S.biUnion (pairs (remainder G (D∪R)) (remainingPalette P (D∪R)))
  let J := (H \ (D∪R)) \ T
  let U := J.biUnion (triangleAt tip)
  have tr : T⊆H \ (D∪R) := by
    have tsub := pack_sub (remainder G (D∪R)) (remainingPalette P (D∪R)) S
    intro e he
    have hh : e∈(host (remainder G (D∪R)) (remainingPalette P (D∪R))).edgeSet :=
      SimpleGraph.mem_edgeFinset.mp (tsub he)
    rw [residual_host,SimpleGraph.edgeSet_deleteEdges] at hh
    exact mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hh.1,hh.2⟩
  have first : Tiled G P (resources G T) := by
    apply physical_packing G P S _ apart
    intro t _
    exact lift_tile G P (remainder G (D∪R)) (remainingPalette P (D∪R))
      (G.deleteEdges_le _) (fun v => filter_subset _ _) t
  have second : Tiled G P (resources G U) := by
    apply physical_packing G P J _ disjoint
    intro e he
    exact tip_to_tile G P e (mem_sdiff.mp (mem_sdiff.mp he).1).1 _ (valid e he).1
  have uSub : U⊆J∪D := by
    intro e he
    obtain ⟨x,hx,ei⟩ := mem_biUnion.mp he
    rcases mem_insert.mp ei with rfl|h
    · exact mem_union_left _ hx
    · exact mem_union_right _ ((valid x hx).2 h)
  have tu : Disjoint T U := Finset.disjoint_left.mpr (by
    intro e ht hu
    rcases mem_union.mp (uSub hu) with hj|hd
    · exact (mem_sdiff.mp hj).2 ht
    · exact (mem_sdiff.mp (tr ht)).2 (mem_union_left _ hd))
  refine ⟨T∪U,?_,?_,?_,?_⟩
  · intro e he
    rcases mem_union.mp he with ht|hu
    · exact (mem_sdiff.mp (tr ht)).1
    · rcases mem_union.mp (uSub hu) with hj|hd
      · exact (mem_sdiff.mp (mem_sdiff.mp hj).1).1
      · exact Dsub hd
  · apply Finset.disjoint_left.mpr
    intro e he hr
    rcases mem_union.mp he with ht|hu
    · exact (mem_sdiff.mp (tr ht)).2 (mem_union_right _ hr)
    · rcases mem_union.mp (uSub hu) with hj|hd
      · exact (mem_sdiff.mp (mem_sdiff.mp hj).1).2 (mem_union_right _ hr)
      · exact Finset.disjoint_left.mp dr hd hr
  · intro e he
    obtain ⟨hh,off⟩ := mem_sdiff.mp he
    by_contra hd
    have hj : e∈J := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hh,by
      rintro h
      rcases mem_union.mp h with h|h
      exacts [hd h,off (mem_union_right _ h)]⟩,fun ht => off (mem_union_left _ (mem_union_left _ ht))⟩
    exact off (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨e,hj,mem_insert_self _ _⟩)))
  · rw [res_union]
    exact tiled_union G P (res_disjoint G tu) first second

end Overfull.PalettePackReturn
