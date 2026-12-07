import Overfull.V64BoundarySelectedParity

/-! The first conclusion of Theorem 4.1 when the uncolored remainder `H` has
a compatible circuit decomposition (TeX lines 2576–2708). The selected colors
are put on the selected crossing copies of `J*` by the circuits, "keep every
other color in place". The result is a coloring of the crossing copies of
`J*` that is proper, in which every color has coverage parity `p_j` at every
combined label `j`, and in which the copies with selected colors lie in a
graph of maximum degree `d`. The edges set aside are then returned and the
coloring is completed as in `Valid.boundaryColoring_of_crossing`. -/

namespace Overfull.V64

open Finset ContractCircuit Forbidden ColorCircuits
open scoped Classical

/-- For a proper coloring of crossing copies, the vertices of a label covered
by a color correspond to the copies of the color with an end at the label. -/
theorem Multigraph.card_coveredIn_crossing {W F L C : Type*} [Fintype W] (Js : Multigraph W F)
    (lab : W → L) (X : Finset F) (crossing : ∀ e ∈ X, lab (Js.ends e).1 ≠ lab (Js.ends e).2)
    (c : F → C) (proper : Js.ProperOn X c) (x : C) (ℓ : L) (T : Finset W)
    (hT : ∀ w, w ∈ T ↔ lab w = ℓ) :
    (Js.coveredIn X c x T).card =
      (X.filter fun e => c e = x ∧ (lab (Js.ends e).1 = ℓ ∨ lab (Js.ends e).2 = ℓ)).card := by
  have inc : ∀ f : F,
      Js.Incident (if lab (Js.ends f).1 = ℓ then (Js.ends f).1 else (Js.ends f).2) f := by
    intro f
    by_cases first : lab (Js.ends f).1 = ℓ
    · rw [ite_eq_left first]
      exact Or.inl rfl
    · rw [ite_eq_right first]
      exact Or.inr rfl
  symm
  apply card_bij (fun e _ => if lab (Js.ends e).1 = ℓ then (Js.ends e).1 else (Js.ends e).2)
  · intro e he
    obtain ⟨eX,ce,meets⟩ := mem_filter.mp he
    refine Js.mem_coveredIn.mpr ⟨(hT _).mpr ?_,e,eX,inc e,ce⟩
    by_cases first : lab (Js.ends e).1 = ℓ
    · rw [ite_eq_left first]
      exact first
    · rw [ite_eq_right first]
      exact meets.resolve_left first
  · intro e he e' he' same
    obtain ⟨eX,ce,_⟩ := mem_filter.mp he
    obtain ⟨eX',ce',_⟩ := mem_filter.mp he'
    have same' : (if lab (Js.ends e).1 = ℓ then (Js.ends e).1 else (Js.ends e).2) =
        (if lab (Js.ends e').1 = ℓ then (Js.ends e').1 else (Js.ends e').2) := same
    have i1 := inc e
    rw [same'] at i1
    exact proper eX eX' i1 (inc e') (ce.trans ce'.symm)
  · intro w hw
    obtain ⟨wT,f,fX,incW,cf⟩ := Js.mem_coveredIn.mp hw
    have lw := (hT w).mp wT
    rcases incW with eq | eq
    · have first : lab (Js.ends f).1 = ℓ := eq ▸ lw
      refine ⟨f,mem_filter.mpr ⟨fX,cf,Or.inl first⟩,?_⟩
      rw [ite_eq_left first]
      exact eq.symm
    · have second : lab (Js.ends f).2 = ℓ := eq ▸ lw
      have notFirst : lab (Js.ends f).1 ≠ ℓ :=
        fun first => crossing f fX (first.trans second.symm)
      refine ⟨f,mem_filter.mpr ⟨fX,cf,Or.inr second⟩,?_⟩
      rw [ite_eq_right notFirst]
      exact eq.symm

namespace BoundaryData

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {k : ℕ}
  {part : V → Option (Fin k)} {a : ℝ} {D : ℕ} {S : BoundaryData G part a D} {r : ℕ}
  {paths : List (Σ x y : G.CombinedLabel part a D, (Crossings.recordGraph S.T₀).Walk x y)}

local notation "𝒬" =>
  Multigraph.augmentedQuotient (crossingGraph S) (final S) (pairOf paths) D

local notation "𝒥" => Multigraph.detachedBoundary G part a D

/-- If `H` has a compatible circuit decomposition, the first conclusion of
Theorem 4.1 holds. -/
theorem Valid.boundaryColoring_of_decomposition (h : S.Valid r) (hD : 0 < D) (k5 : k ≤ 5)
    (reg : G.Regular D) (mult : G.MultiplicityLE r) (one : 1 ≤ a * D)
    (smallU : (r : ℝ) * (univ.filter fun v => part v = none).card ≤ a * D)
    (lowJ : ∀ v, part v ≠ none → ((G.boundaryGraph part).degree v : ℝ) ≤ a * D)
    (fewEdges : (r : ℝ) * (G.boundaryCopies part).card ≤ a * (D : ℝ) ^ 2)
    (ratio : 5 * (r : ℝ) < a * D) (small : 2 * a * D < D)
    (isPath : ∀ P ∈ paths, P.2.2.IsPath ∧ P.1 ≠ P.2.1)
    (onePath : ∀ s, Sum.inr s ∈ S.T₀ → ∃! P, P ∈ paths ∧ s ∈ P.2.2.edges)
    (oddEnd : ∀ j, S.parity j = 1 → ∃! P, P ∈ paths ∧ (j = P.1 ∨ j = P.2.1))
    (ends : ∀ P ∈ paths, S.parity P.1 = 1 ∧ S.parity P.2.1 = 1)
    (dec : HasDecomposition 𝒬 (S.remainder paths).val) :
    G.BoundaryColoring D part := by
  obtain ⟨edgeColor,legal,parSel⟩ := h.selected_coloring hD k5 isPath onePath oddEnd ends dec
  -- the coloring of the copies of `J*`
  obtain ⟨c,hc⟩ : ∃ c : ↥(G.boundaryCopies part) → Fin D, ∀ e, c e =
      if hs : ∃ he : e ∈ S.crossing, Sum.inl (⟨e,he⟩ : ↥S.crossing) ∈ S.selected paths then
        (edgeColor ⟨Sum.inl ⟨e,hs.choose⟩,hs.choose_spec⟩).val
      else if hx : ∃ x, e ∈ S.cls x then hx.choose else ⟨0,hD⟩ := ⟨_,fun _ => rfl⟩
  have cSel : ∀ (f : ↥S.crossing) (sel : Sum.inl f ∈ S.selected paths),
      c f.val = (edgeColor ⟨Sum.inl f,sel⟩).val := by
    intro f sel
    have hs : ∃ he : f.val ∈ S.crossing,
        Sum.inl (⟨f.val,he⟩ : ↥S.crossing) ∈ S.selected paths := ⟨f.property,sel⟩
    rw [hc,dite_eq_left hs]
  have cCls : ∀ (e : ↥(G.boundaryCopies part)) (x : Fin D) (T : Finset
      (Crossings.Cat (G.DetachedBoundaryVertex part a D) (G.CombinedLabel part a D))),
      e ∈ S.cls x → S.recOf x = some T → T ≠ S.T₀ → c e = x := by
    intro e x T ex hx nx
    have notSel : ¬ ∃ he : e ∈ S.crossing,
        Sum.inl (⟨e,he⟩ : ↥S.crossing) ∈ S.selected paths := by
      rintro ⟨he,sel⟩
      exact nx (Option.some.inj (hx.symm.trans (inl_mem_selected.mp sel x ex)))
    have colored : ∃ y, e ∈ S.cls y := ⟨x,ex⟩
    rw [hc,dite_eq_right notSel,dite_eq_left colored]
    by_contra ne
    exact disjoint_left.mp (h.coloring.system.disjoint _ _ ne) colored.choose_spec ex
  have classify : ∀ (e : ↥(G.boundaryCopies part)) (he : e ∈ S.crossing),
      Sum.inl (⟨e,he⟩ : ↥S.crossing) ∈ S.selected paths ∨
        ∃ x T, e ∈ S.cls x ∧ S.recOf x = some T ∧ T ≠ S.T₀ := by
    intro e he
    by_cases sel : Sum.inl (⟨e,he⟩ : ↥S.crossing) ∈ S.selected paths
    · exact Or.inl sel
    · right
      have notAll : ¬ ∀ x, e ∈ S.cls x → S.recOf x = some S.T₀ :=
        fun all => sel (inl_mem_selected.mpr all)
      obtain ⟨x,hx⟩ := not_forall.mp notAll
      have ex : e ∈ S.cls x := by
        by_contra no
        exact hx fun yes => (no yes).elim
      have notRes : S.recOf x ≠ some S.T₀ := fun res => hx fun _ => res
      have notBlank : S.recOf x ≠ none := by
        intro blank
        rw [h.coloring.system.blank x blank] at ex
        exact notMem_empty _ ex
      obtain ⟨T,hT⟩ := Option.ne_none_iff_exists'.mp notBlank
      exact ⟨x,T,ex,hT,fun eq => notRes (hT.trans (congrArg some eq))⟩
  have selColor : ∀ (f : ↥S.crossing), Sum.inl f ∈ S.selected paths →
      (S.recOf (c f.val) = none ∨ S.recOf (c f.val) = some S.T₀) := by
    intro f sel
    rw [cSel f sel]
    exact (edgeColor ⟨Sum.inl f,sel⟩).property
  -- a color is selected or kept in place, not both
  have apart : ∀ (y : Fin D) (T : Finset
      (Crossings.Cat (G.DetachedBoundaryVertex part a D) (G.CombinedLabel part a D))),
      S.recOf y = some T → T ≠ S.T₀ → ¬ (S.recOf y = none ∨ S.recOf y = some S.T₀) := by
    intro y T hy ny sel
    rw [hy] at sel
    rcases sel with p | p
    · exact Option.some_ne_none _ p
    · exact ny (Option.some.inj p)
  obtain ⟨Sel,memSel⟩ : ∃ Sel : Finset (Fin D),
      ∀ x, x ∈ Sel ↔ (S.recOf x = none ∨ S.recOf x = some S.T₀) := exists_finset_mem_iff _
  have cardSel : Fintype.card S.SelectedColor = Sel.card := Fintype.card_of_subtype Sel memSel
  have hits : ∀ (w : G.DetachedBoundaryVertex part a D) (f : ↥S.crossing),
      Multigraph.Incident 𝒥 w f.val → Hits 𝒬 (S.final w,Sum.inl w) (Sum.inl f) := by
    intro w f inc
    rcases inc with eq | eq
    · subst eq
      exact Or.inl rfl
    · subst eq
      exact Or.inr rfl
  have proper : Multigraph.ProperOn 𝒥 S.crossing c := by
    intro w e f he hf ie i same
    rcases classify e he with selE | ⟨x,T,ex,hx,nx⟩
    · rcases classify f hf with selF | ⟨y,T',fy,hy,ny⟩
      · have ce : c e = (edgeColor ⟨Sum.inl ⟨e,he⟩,selE⟩).val := cSel ⟨e,he⟩ selE
        have cf : c f = (edgeColor ⟨Sum.inl ⟨f,hf⟩,selF⟩).val := cSel ⟨f,hf⟩ selF
        have eqColor : edgeColor ⟨Sum.inl ⟨e,he⟩,selE⟩ = edgeColor ⟨Sum.inl ⟨f,hf⟩,selF⟩ :=
          Subtype.ext (ce.symm.trans (same.trans cf))
        have eq := legal _ _ (S.final w,Sum.inl w) (hits w ⟨e,he⟩ ie) (hits w ⟨f,hf⟩ i) eqColor
        exact congrArg Subtype.val (Sum.inl.inj (congrArg Subtype.val eq))
      · exfalso
        have col : S.recOf (c e) = none ∨ S.recOf (c e) = some S.T₀ := selColor ⟨e,he⟩ selE
        rw [same,cCls f y T' fy hy ny] at col
        exact apart y T' hy ny col
    · have ce := cCls e x T ex hx nx
      rcases classify f hf with selF | ⟨y,T',fy,hy,ny⟩
      · exfalso
        have col : S.recOf (c f) = none ∨ S.recOf (c f) = some S.T₀ := selColor ⟨f,hf⟩ selF
        rw [← same,ce] at col
        exact apart x T hx nx col
      · have cf := cCls f y T' fy hy ny
        have xy : y = x := cf.symm.trans (same.symm.trans ce)
        rw [xy] at fy
        exact (h.coloring.system.realizes x T hx).matching ex fy ie i
  have selectedDegree : ∀ w, ((S.crossing.filter fun e => c e ∈ Sel).filter
      (Multigraph.Incident 𝒥 w)).card ≤ S.restDegree := by
    intro w
    refine (card_le_card ?_).trans (h.rest_card_le w)
    intro e he
    obtain ⟨he',inc⟩ := mem_filter.mp he
    obtain ⟨eX,eSel⟩ := mem_filter.mp he'
    unfold Crossings.restAt
    rw [mem_filter_inst,Crossings.mem_crossingAt]
    refine ⟨⟨inc,mem_crossing.mp eX⟩,?_⟩
    rcases classify e eX with sel | ⟨x,T,ex,hx,nx⟩
    · exact inl_mem_selected.mp sel
    · exfalso
      have col := (memSel _).mp eSel
      rw [cCls e x T ex hx nx] at col
      exact apart x T hx nx col
  have enough : S.reserve r ≤ Sel.card := by
    rw [← cardSel]
    exact h.reserve_le_selected
  refine h.boundaryColoring_of_crossing hD k5 reg mult one smallU lowJ fewEdges ratio small Sel
    S.restDegree (S.reserve r) c proper selectedDegree enough h.room ?_
  -- the coverage parities
  intro ℓ x
  refine (congrArg (fun n : ℕ => n % 2)
    (Multigraph.card_coveredIn_crossing 𝒥 S.final S.crossing (fun e he => mem_crossing.mp he)
      c proper x ℓ _ (fun w => mem_filter_inst.trans (and_iff_right (mem_univ _))))).trans ?_
  by_cases sel : S.recOf x = none ∨ S.recOf x = some S.T₀
  · -- a selected color
    have selOf : ∀ (e : ↥(G.boundaryCopies part)) (he : e ∈ S.crossing), c e = x →
        Sum.inl (⟨e,he⟩ : ↥S.crossing) ∈ S.selected paths := by
      intro e he ce
      rcases classify e he with s | ⟨y,T,ey,hy,ny⟩
      · exact s
      · exfalso
        have xy : x = y := ce.symm.trans (cCls e y T ey hy ny)
        rw [xy] at sel
        exact apart y T hy ny sel
    rw [← parSel ⟨x,sel⟩ ℓ]
    congr 1
    apply card_bij (fun e he => (⟨Sum.inl ⟨e,(mem_filter_inst.mp he).1⟩,
      selOf e (mem_filter_inst.mp he).1 (mem_filter_inst.mp he).2.1⟩ : ↥(S.selected paths)))
    · intro e he
      refine mem_filter_inst.mpr ⟨mem_univ _,Subtype.ext ?_,(mem_filter_inst.mp he).2.2⟩
      exact (cSel ⟨e,(mem_filter_inst.mp he).1⟩
        (selOf e (mem_filter_inst.mp he).1 (mem_filter_inst.mp he).2.1)).symm.trans
          (mem_filter_inst.mp he).2.1
    · intro e he e' he' eq
      exact congrArg Subtype.val (Sum.inl.inj (congrArg Subtype.val eq))
    · intro e' he'
      obtain ⟨_,col,meets⟩ := mem_filter_inst.mp he'
      rcases e' with ⟨f | tn,sel'⟩
      · have cf : c f.val = x := (cSel f sel').trans (congrArg Subtype.val col)
        exact ⟨f.val,mem_filter_inst.mpr ⟨f.property,cf,meets⟩,rfl⟩
      · exact (inr_notMem_selected sel').elim
  · -- a color kept in place
    have notBlank : S.recOf x ≠ none := fun blank => sel (Or.inl blank)
    obtain ⟨T,hT⟩ := Option.ne_none_iff_exists'.mp notBlank
    have nT : T ≠ S.T₀ := fun eq => sel (Or.inr (hT.trans (congrArg some eq)))
    rw [← h.coloring.parity x T hT ℓ]
    unfold Crossings.crossCount
    have eq : (S.crossing.filter fun e => c e = x ∧
        (S.final ((𝒥).ends e).1 = ℓ ∨ S.final ((𝒥).ends e).2 = ℓ)) =
        (S.cls x).filter (Crossings.InCut 𝒥 S.final {ℓ}) := by
      ext e
      rw [mem_filter,mem_filter,Crossings.inCut_singleton]
      constructor
      · rintro ⟨eX,ce,meets⟩
        rcases classify e eX with s | ⟨y,T',ey,hy,ny⟩
        · exfalso
          have col : S.recOf (c e) = none ∨ S.recOf (c e) = some S.T₀ := selColor ⟨e,eX⟩ s
          rw [ce] at col
          exact sel col
        · have xy : x = y := ce.symm.trans (cCls e y T' ey hy ny)
          rw [← xy] at ey
          exact ⟨ey,mem_crossing.mp eX,meets⟩
      · rintro ⟨ex,cross,meets⟩
        exact ⟨mem_crossing.mpr cross,cCls e x T ex hT nT,meets⟩
    exact congrArg (fun n : ℕ => n % 2) ((card_filter_inst _ _).trans (congrArg Finset.card eq))

end BoundaryData

end Overfull.V64
