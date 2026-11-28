import Overfull.PaletteBalanceCounts
import Overfull.PaletteTips

/-! Converting physical packings back into prescribed edge colours.
Every selected triangle consumes one edge and two palette entries. -/
namespace Overfull.PaletteFinish
open Finset SimpleGraph PalettePacking PaletteBalance SwitchAssembly
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Finset C)

noncomputable def resources (F : Finset (Sym2 (V ⊕ C))) : Finset (Req G (C:=C)) :=
  univ.filter (fun a => physical G a∈F)

abbrev Tiled (s : Finset (Req G (C:=C))) :=
  Decomposable (triangleSupport G) (allowedTriangle G (fun v => (P v:Set C))) (s:Set _)

theorem resources_host : (resources G (PhysicalPieces.host G P).edgeFinset : Set (Req G (C:=C))) =
    augmentedEdges G (fun v => (P v:Set C)) := by
  ext a
  simp only [resources,mem_coe,mem_filter,mem_univ,true_and,SimpleGraph.mem_edgeFinset]
  rcases a with e|⟨v,c⟩
  · obtain ⟨⟨x,y⟩,eq⟩ := Sym2.mk_surjective e.val
    change e.val.map Sum.inl ∈ (PhysicalPieces.host G P).edgeSet ↔ True
    change s(x,y)=e.val at eq
    rw [←eq]
    have adj : G.Adj x y := G.mem_edgeSet.mp (by rw [eq]; exact e.property)
    exact iff_true_intro adj
  · rfl

/-- A packing on the physical graph gives an exact cover on the
original-edge and colour-incidence sets, including a packing indexed by
the leftover edges after the greedy cleanup. -/
theorem physical_packing {I : Type} [DecidableEq I] (S : Finset I)
    (K : I → Finset (Sym2 (V ⊕ C))) (apart : (S:Set I).PairwiseDisjoint K)
    (each : ∀ i∈S, ∃ t : LegalTile G P, pairs G P t=K i) :
    Tiled G P (resources G (S.biUnion K)) := by
  classical
  choose t eq using fun i : ↥S => each i.val i.property
  have belongs (i : ↥S) (a : Req G (C:=C)) :
      physical G a∈K i.val ↔ a∈triangleSupport G (t i).val := by
    rw [←eq i,pairs_eq_image,mem_image]
    rw [←support_eq]
    constructor
    · rintro ⟨b,hb,h⟩
      exact physical_injective G h ▸ hb
    · intro ha
      exact ⟨a,ha,rfl⟩
  refine ⟨fun tile => ∃ i : ↥S, (t i).val=tile,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (allowed_iff G P _).mp (t i).property
  · rintro _ ⟨i,rfl⟩ a ha
    exact mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨_,i.property,(belongs i a).mpr ha⟩⟩
  · intro a ha
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp (mem_filter.mp ha).2
    let u : ↥S := ⟨i,hi⟩
    refine ⟨(t u).val,⟨⟨u,rfl⟩,(belongs u a).mp hit⟩,?_⟩
    rintro _ ⟨⟨j,rfl⟩,hj⟩
    have hji : j.val=i := by
      by_contra ne
      exact Finset.disjoint_left.mp (apart j.property hi ne) ((belongs j a).mpr hj) hit
    exact congrArg (fun (k : ↥S) => (t k).val) (Subtype.ext hji)

omit [Fintype V] [Fintype C] [DecidableRel G.Adj] in
theorem tiled_union {s t : Finset (Req G (C:=C))} (apart : Disjoint s t)
    (hs : Tiled G P s) (ht : Tiled G P t) : Tiled G P (s∪t) := by
  let part (b : Bool) : Set (Req G (C:=C)) := if b then s else t
  apply decomposable_of_partition (part:=part) (active:=fun _ => True)
  · constructor
    · intro b _ e h
      cases b
      · exact mem_union_right _ h
      · exact mem_union_left _ h
    · intro e he
      rcases mem_union.mp he with h|h
      · refine ⟨true,⟨trivial,h⟩,?_⟩
        rintro b ⟨_,h'⟩
        cases b
        · exact (Finset.disjoint_left.mp apart h h').elim
        · rfl
      · refine ⟨false,⟨trivial,h⟩,?_⟩
        rintro b ⟨_,h'⟩
        cases b
        · rfl
        · exact (Finset.disjoint_left.mp apart h' h).elim
  · intro b _
    cases b
    exacts [ht,hs]

/-- Only the uncovered part of the reserve is submitted to the universal
absorber. Its row and colour constraints follow from the two packings. -/
theorem finish (shore : Option (Finset V)) (whole reserve absorber packed : Finset (Req G (C:=C)))
    (cross : ∀ A, shore=some A → ∀ e, Crosses G A e)
    (original : (whole : Set (Req G (C:=C)))=augmentedEdges G (fun v => (P v:Set C)))
    (bal : Balanced G shore whole) (ab : absorber ⊆ whole) (pk : packed ⊆ whole)
    (sep : Disjoint packed absorber) (packedOK : Tiled G P packed)
    (leftover : whole \ (packed∪absorber) ⊆ reserve)
    (absorb : ∀ J⊆reserve, Balanced G shore J → Tiled G P (absorber∪J)) :
    ∃ f : G.lineGraph.Coloring C, Realizes G (fun v => (P v:Set C)) f := by
  classical
  have a : Tiled G P absorber := by simpa using absorb ∅ (empty_subset _) (blank (C:=C) G shore)
  let J := whole \ (packed∪absorber)
  have partBal := PaletteBalance.union G sep
    (of_decomposable G shore packed _ packedOK cross) (of_decomposable G shore absorber _ a cross)
  have bj : Balanced G shore J := difference G (union_subset pk ab) bal partBal
  have covers : packed∪(absorber∪J)=whole := by
    ext e
    simp only [J,mem_union,mem_sdiff]
    constructor
    · rintro (h|h|h)
      exacts [pk h,ab h,h.1]
    · intro h
      by_cases p : e∈packed <;> by_cases a : e∈absorber <;> simp [h,p,a]
  have dis : Disjoint packed (absorber∪J) := by
    apply Finset.disjoint_left.mpr
    intro e hp ha
    rcases mem_union.mp ha with h|h
    · exact Finset.disjoint_left.mp sep hp h
    · exact (mem_sdiff.mp h).2 (mem_union_left _ hp)
  have tiled := tiled_union G P dis packedOK (absorb J leftover bj)
  rw [covers] at tiled
  apply (palette_decomposition_iff G _).mp
  apply (decomposable_iff_palette G _).mp
  exact original ▸ tiled

end Overfull.PaletteFinish
