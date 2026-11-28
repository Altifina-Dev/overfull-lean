import Overfull.PhysicalPieces
import Overfull.ReserveTriangles
import Overfull.SparsePaletteWeights

/-! Removing a set of physical edges from the augmented graph deletes
original edges and removes the corresponding palette requests. -/

namespace Overfull.PaletteResidual
open SimpleGraph Finset PhysicalPieces Reserve
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Finset C)

def missingGraph (F : Finset (Sym2 (V ⊕ C))) := SwitchAssembly.restricted G F

noncomputable def remainder (F : Finset (Sym2 (V ⊕ C))) :=
  G.deleteEdges (missingGraph G F).edgeSet

noncomputable def remainingPalette (F : Finset (Sym2 (V ⊕ C))) (v : V) :=
  (P v).filter (fun c => s(Sum.inl v,Sum.inr c)∉F)

omit [Fintype V] [Fintype C] [DecidableRel G.Adj] in
theorem residual_host (F : Finset (Sym2 (V ⊕ C))) :
    host (remainder G F) (remainingPalette P F)=(host G P).deleteEdges F := by
  ext (x|x) (y|y) <;> simp [host,hostAdj,remainder,missingGraph,SwitchAssembly.restricted,
    SimpleGraph.deleteEdges_adj,remainingPalette,Sym2.eq_swap (a:=Sum.inr _) (b:=Sum.inl _)]
  exact Or.inl

omit [Fintype V] [Fintype C] [DecidableRel G.Adj] in
theorem removed_color_bound (F : Finset (Sym2 (V ⊕ C))) (v : V) :
    ((P v) \ remainingPalette P F v).card ≤ (atVertex F (.inl v)).card := by
  classical
  let f (c : C) := s(Sum.inl v,Sum.inr c)
  have inj : Function.Injective f := by
    intro a b eq
    rcases Sym2.eq_iff.mp eq with same|opp
    · exact Sum.inr.inj same.2
    · cases opp.1
  rw [← card_image_of_injective _ inj]
  apply card_le_card
  rintro e he
  obtain ⟨c,hc,rfl⟩ := mem_image.mp he
  have hp := mem_sdiff.mp hc
  have hf : f c ∈ F := by
    by_contra absent
    exact hp.2 (mem_filter.mpr ⟨hp.1,absent⟩)
  exact mem_filter.mpr ⟨hf,Sym2.mem_mk_left _ _⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem row_omissions (F : Finset (Sym2 (V ⊕ C))) (v : V) :
    (remainingPalette P F v)ᶜ.card ≤ (P v)ᶜ.card + (atVertex F (.inl v)).card := by
  have sub : (remainingPalette P F v)ᶜ ⊆ (P v)ᶜ ∪ ((P v) \ remainingPalette P F v) := by
    intro c hc
    by_cases hv : c∈P v
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hv,mem_compl.mp hc⟩)
    · exact mem_union_left _ (mem_compl.mpr hv)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (removed_color_bound P F v) _))

omit [Fintype V] [Fintype C] [DecidableRel G.Adj] in
theorem column_omissions (F : Finset (Sym2 (V ⊕ C))) (A : Finset V) (c : C) :
    (A.filter (fun v => c∉remainingPalette P F v)).card ≤
      (A.filter (fun v => c∉P v)).card+(atVertex F (.inr c)).card := by
  classical
  let lost := A.filter (fun v => c∈P v ∧ c∉remainingPalette P F v)
  have sub : A.filter (fun v => c∉remainingPalette P F v) ⊆ A.filter (fun v => c∉P v) ∪ lost := by
    intro v hv
    by_cases h : c∈P v
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hv).1,h,(mem_filter.mp hv).2⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hv).1,h⟩)
  let f (v : V) := s(Sum.inl v,Sum.inr c)
  have inj : Function.Injective f := by
    intro a b eq
    rcases Sym2.eq_iff.mp eq with same|opp
    · exact Sum.inl.inj same.1
    · cases opp.1
  have card : lost.card ≤ (atVertex F (.inr c)).card := by
    rw [← card_image_of_injective _ inj]
    apply card_le_card
    rintro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    have hp := (mem_filter.mp hv).2
    have hf : f v ∈ F := by
      by_contra absent
      exact hp.2 (mem_filter.mpr ⟨hp.1,absent⟩)
    exact mem_filter.mpr ⟨hf,Sym2.mem_mk_right _ _⟩
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card _))

noncomputable instance instDecMiss (F : Finset (Sym2 (V ⊕ C))) : DecidableRel (missingGraph G F).Adj :=
  fun _ _ => Classical.propDecidable _

noncomputable instance instDecRem (F : Finset (Sym2 (V ⊕ C))) : DecidableRel (remainder G F).Adj :=
  fun _ _ => Classical.propDecidable _

omit [Fintype C] [DecidableRel G.Adj] in
theorem removed_degree (F : Finset (Sym2 (V ⊕ C))) (v : V) :
    (missingGraph G F).degree v ≤ (atVertex F (.inl v)).card := by
  classical
  rw [← (missingGraph G F).card_neighborFinset_eq_degree]
  let f (w : V) : Sym2 (V ⊕ C) := s(.inl v,.inl w)
  have inj : Function.Injective f := by
    intro a b eq
    rcases Sym2.eq_iff.mp eq with same|opp
    · exact Sum.inl.inj same.2
    · exact Sum.inl.inj (opp.2.trans opp.1)
  rw [← card_image_of_injective _ inj]
  apply card_le_card
  rintro e he
  obtain ⟨w,hw,rfl⟩ := mem_image.mp he
  have h := (missingGraph G F).mem_neighborFinset v w |>.mp hw
  exact mem_filter.mpr ⟨h.2,Sym2.mem_mk_left _ _⟩

omit [Fintype C] in
/-- The same sparse deletion controls the loss of odd walks at every
admissible pair, including prescribed equal endpoints. The comparison is
between the actual walk types of the two graphs. -/
theorem remaining_walks (F : Finset (Sym2 (V ⊕ C))) (m d k : ℕ)
    (hdeg : ∀ x, G.degree x≤m) (lost : ∀ x : V, (atVertex F (.inl x)).card≤d)
    (u v : V) :
    (G.finsetWalkLength (k+2) u v).card ≤ ((remainder G F).finsetWalkLength (k+2) u v).card+
      (k+2)*d*m^k := by
  classical
  let D := missingGraph G F
  let H := remainder G F
  let all := G.finsetWalkLength (k+2) u v
  let bad := walksUsingEdge G D (k+2) u v
  have badSub : bad⊆all := filter_subset _ _
  have ok (p : ↥(all \ bad)) (e : Sym2 V) (he : e∈p.val.edges) : e∈H.edgeSet := by
    rw [show H=G.deleteEdges D.edgeSet from rfl,SimpleGraph.edgeSet_deleteEdges]
    exact ⟨p.val.edges_subset_edgeSet he,fun h => (mem_sdiff.mp p.property).2
      (mem_filter.mpr ⟨(mem_sdiff.mp p.property).1,e,he,h⟩)⟩
  let pick (p : ↥(all \ bad)) := p.val.transfer H (ok p)
  have recover {a b : V} (p : G.Walk a b) (safe : ∀ e∈p.edges,e∈H.edgeSet) :
      (p.transfer H safe).mapLe (G.deleteEdges_le _) = p := by
    induction p with
    | nil => rfl
    | cons adj p ih => simp [Walk.transfer,Walk.mapLe,Walk.map,ih]
  have inj : Function.Injective pick := by
    intro p q eq
    apply Subtype.ext
    exact (recover _ (ok p)).symm.trans ((congrArg (fun w : H.Walk u v => w.mapLe (G.deleteEdges_le _)) eq).trans (recover _ (ok q)))
  have count : (all \ bad).card ≤ (H.finsetWalkLength (k+2) u v).card := by
    have bound := Fintype.card_le_of_injective (fun p : ↥(all \ bad) =>
      (⟨pick p,mem_finsetWalkLength_iff.mpr ((p.val.length_transfer (ok p)).trans
        (mem_finsetWalkLength_iff.mp (mem_sdiff.mp p.property).1))⟩ : H.finsetWalkLength (k+2) u v))
      (fun _ _ eq => inj (congrArg Subtype.val eq))
    simpa using bound
  have add := card_sdiff_add_card_eq_card badSub
  have bound := walkCount_using_deleted_edge_le G D m d hdeg (fun x => (removed_degree G F x).trans (lost x)) k u v
  change bad.card≤_ at bound
  change all.card≤(H.finsetWalkLength (k+2) u v).card+(k+2)*d*m^k
  omega

end Overfull.PaletteResidual
