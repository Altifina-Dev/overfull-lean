import Overfull.V64CrossingsCategories
import Overfull.V64CrossingsMoves

/-! The discarded samples (TeX lines 2297–2316). In the full distribution a
sample is discarded if it uses a crossing edge inside `W`, an edge of a
category meeting `W` with at most `3(|W|+4)r/θ` edges, an edge of a category
avoiding `W` with at most `9δΔ/θ` edges, or an edge of an edge cut of labels
with at most `3δΔ/θ` crossing edges. There are at most `5|W|` and ten
categories of the two kinds and at most fifteen edge cuts up to complement,
so the discarded probability is at most
`r·C(|W|,2)/Δ + 15|W|(|W|+4)r/(θΔ) + 135δ/θ`, which is less than `θ/2`. -/

namespace Overfull.V64.Crossings

open Finset
open scoped Classical

variable {V E L ι : Type*}

/-- The edge cut of a set `S` of labels: the edges between a vertex with
label in `S` and a vertex with label outside `S`. -/
noncomputable def labelCut [Fintype E] (G : Multigraph V E) (lab : V → L) (S : Finset L) :
    Finset E :=
  univ.filter (InCut G lab S)

theorem mem_labelCut [Fintype E] {G : Multigraph V E} {lab : V → L} {S : Finset L} {e : E} :
    e ∈ labelCut G lab S ↔ InCut G lab S e := by
  rw [labelCut,mem_filter]
  exact and_iff_right (mem_univ e)

theorem labelCut_compl [Fintype E] [Fintype L] (G : Multigraph V E) (lab : V → L)
    (S : Finset L) : labelCut G lab Sᶜ = labelCut G lab S := by
  ext e
  rw [mem_labelCut,mem_labelCut]
  unfold InCut
  rw [mem_compl,mem_compl]
  tauto

theorem labelCut_empty [Fintype E] (G : Multigraph V E) (lab : V → L) :
    labelCut G lab ∅ = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  exact mem_labelCut.mp he
    ⟨fun h => absurd h (notMem_empty _),fun h => absurd h (notMem_empty _)⟩

/-- The nonempty edge cuts of labels, each counted once. -/
noncomputable def cutSets [Fintype E] [Fintype L] (G : Multigraph V E) (lab : V → L) :
    Finset (Finset E) :=
  (univ.image (labelCut G lab)).erase ∅

/-- There are "at most fifteen edge cuts up to complement" (line 2302). -/
theorem card_cutSets_le [Fintype E] [Fintype L] (G : Multigraph V E) (lab : V → L)
    (hL : Fintype.card L ≤ 5) : (cutSets G lab).card ≤ 15 := by
  have memEmpty : (∅ : Finset E) ∈ univ.image (labelCut G lab) :=
    mem_image.mpr ⟨∅,mem_univ _,labelCut_empty G lab⟩
  have c : (univ.image (labelCut G lab)).card ≤ 16 := by
    rcases isEmpty_or_nonempty L with hE | ⟨⟨j₀⟩⟩
    · calc (univ.image (labelCut G lab)).card ≤ (univ : Finset (Finset L)).card := card_image_le
        _ = 2 ^ Fintype.card L := by rw [card_univ,Fintype.card_finset]
        _ ≤ 16 := by
          rw [Fintype.card_eq_zero]
          norm_num
    · have sub : univ.image (labelCut G lab) ⊆
          ((univ.erase j₀).powerset).image (labelCut G lab) := by
        intro B hB
        obtain ⟨S,_,rfl⟩ := mem_image.mp hB
        by_cases hj : j₀ ∈ S
        · refine mem_image.mpr ⟨Sᶜ,mem_powerset.mpr ?_,labelCut_compl G lab S⟩
          intro x hx
          refine mem_erase.mpr ⟨?_,mem_univ _⟩
          intro eq
          rw [eq] at hx
          exact mem_compl.mp hx hj
        · refine mem_image.mpr ⟨S,mem_powerset.mpr ?_,rfl⟩
          intro x hx
          refine mem_erase.mpr ⟨?_,mem_univ _⟩
          intro eq
          rw [eq] at hx
          exact hj hx
      calc (univ.image (labelCut G lab)).card
          ≤ (((univ.erase j₀).powerset).image (labelCut G lab)).card := card_le_card sub
        _ ≤ ((univ.erase j₀).powerset).card := card_image_le
        _ = 2 ^ (Fintype.card L - 1) := by
          rw [card_powerset,card_erase_of_mem (mem_univ _),card_univ]
        _ ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 16 := by norm_num
  unfold cutSets
  rw [card_erase_of_mem memEmpty]
  omega

/-- A category is small if it meets `W` and has at most `3(|W|+4)r/θ` edges,
or avoids `W` and has at most `9δΔ/θ` edges (lines 2298–2299). -/
def SmallCat [Fintype E] (G : Multigraph V E) (lab : V → L) (W : Finset V) (D r : ℕ)
    (θ δ : ℝ) : Cat V L → Prop
  | Sum.inl z => ((catClass G lab W (Sum.inl z)).card : ℝ) ≤ 3 * (W.card + 4) * r / θ
  | Sum.inr s => ((catClass G lab W (Sum.inr s)).card : ℝ) ≤ 9 * δ * D / θ

/-- The discard rule for a sampled matching `N` (lines 2297–2301): "discard
samples using a crossing edge inside `W`, a category meeting `W` with at
most `3(|W|+4)r/θ` edges, or a category avoiding `W` with at most `9δΔ/θ`
edges. Also discard samples that meet an edge cut of assigned labels
containing at most `3δΔ/θ` crossing edges." -/
def Discards [Fintype E] (G : Multigraph V E) (lab : V → L) (W : Finset V) (D r : ℕ)
    (θ δ : ℝ) (N : Finset E) : Prop :=
  (∃ e ∈ N, Crossing G lab e ∧ (G.ends e).1 ∈ W ∧ (G.ends e).2 ∈ W) ∨
  (∃ e ∈ N, Categorized G lab W e ∧ SmallCat G lab W D r θ δ (category G lab W e)) ∨
  (∃ S : Finset L, ((labelCut G lab S).card : ℝ) ≤ 3 * δ * D / θ ∧ ∃ e ∈ N, InCut G lab S e)

/-- The discarded samples. -/
noncomputable def discarded [Fintype E] [Fintype ι] (G : Multigraph V E) (lab : V → L)
    (W : Finset V) (D r : ℕ) (θ δ : ℝ) (M : ι → Finset E) : Finset ι :=
  univ.filter fun i => Discards G lab W D r θ δ (M i)

/-- The retained samples. -/
noncomputable def retained [Fintype E] [Fintype ι] (G : Multigraph V E) (lab : V → L)
    (W : Finset V) (D r : ℕ) (θ δ : ℝ) (M : ι → Finset E) : Finset ι :=
  univ.filter fun i => ¬ Discards G lab W D r θ δ (M i)

theorem mem_discarded [Fintype E] [Fintype ι] {G : Multigraph V E} {lab : V → L}
    {W : Finset V} {D r : ℕ} {θ δ : ℝ} {M : ι → Finset E} {i : ι} :
    i ∈ discarded G lab W D r θ δ M ↔ Discards G lab W D r θ δ (M i) := by
  rw [discarded,mem_filter]
  exact and_iff_right (mem_univ i)

theorem mem_retained [Fintype E] [Fintype ι] {G : Multigraph V E} {lab : V → L}
    {W : Finset V} {D r : ℕ} {θ δ : ℝ} {M : ι → Finset E} {i : ι} :
    i ∈ retained G lab W D r θ δ M ↔ ¬ Discards G lab W D r θ δ (M i) := by
  rw [retained,mem_filter]
  exact and_iff_right (mem_univ i)

/-- Every sample is retained or discarded. -/
theorem mass_retained_add [Fintype E] [Fintype ι] (G : Multigraph V E) (lab : V → L)
    (W : Finset V) (D r : ℕ) (θ δ : ℝ) (M : ι → Finset E) (p : ι → ℝ) :
    mass p (discarded G lab W D r θ δ M) + mass p (retained G lab W D r θ δ M) =
      mass p univ :=
  mass_filter_add_mass_filter_not p univ fun i => Discards G lab W D r θ δ (M i)

/-- A retained sample uses no crossing edge inside `W`: each of its crossing
edges has a category. -/
theorem categorized_of_not_discards [Fintype E] {G : Multigraph V E} {lab : V → L}
    {W : Finset V} {D r : ℕ} {θ δ : ℝ} {N : Finset E} (h : ¬ Discards G lab W D r θ δ N)
    {e : E} (he : e ∈ N) (cross : Crossing G lab e) : Categorized G lab W e :=
  ⟨cross,fun both => h (Or.inl ⟨e,he,cross,both.1,both.2⟩)⟩

/-- A retained sample uses no edge of a small category. -/
theorem not_small_of_not_discards [Fintype E] {G : Multigraph V E} {lab : V → L}
    {W : Finset V} {D r : ℕ} {θ δ : ℝ} {N : Finset E} (h : ¬ Discards G lab W D r θ δ N)
    {e : E} (he : e ∈ N) (hc : Categorized G lab W e) :
    ¬ SmallCat G lab W D r θ δ (category G lab W e) :=
  fun small => h (Or.inr (Or.inl ⟨e,he,hc,small⟩))

/-- A retained sample meets no edge cut of labels with at most `3δΔ/θ`
edges. -/
theorem large_cut_of_not_discards [Fintype E] {G : Multigraph V E} {lab : V → L}
    {W : Finset V} {D r : ℕ} {θ δ : ℝ} {N : Finset E} (h : ¬ Discards G lab W D r θ δ N)
    {e : E} (he : e ∈ N) {S : Finset L} (cut : InCut G lab S e) :
    3 * δ * D / θ < ((labelCut G lab S).card : ℝ) := by
  by_contra small
  exact h (Or.inr (Or.inr ⟨S,not_lt.mp small,e,he,cut⟩))

private theorem card_biUnion_le_mul {κ : Type*} (C : Finset κ) (f : κ → Finset E) (B : ℝ)
    (n : ℕ) (hB : 0 ≤ B) (hf : ∀ A ∈ C, ((f A).card : ℝ) ≤ B) (hn : C.card ≤ n) :
    ((C.biUnion f).card : ℝ) ≤ n * B := by
  have h1 : ((C.biUnion f).card : ℝ) ≤ ∑ A ∈ C, ((f A).card : ℝ) := by
    exact_mod_cast card_biUnion_le (s := C) (t := f)
  have h2 : ∑ A ∈ C, ((f A).card : ℝ) ≤ C.card • B := sum_le_card_nsmul _ _ _ hf
  rw [nsmul_eq_mul] at h2
  have h3 : (C.card : ℝ) * B ≤ n * B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hB
  linarith

/-- The discarded probability (lines 2303–2312). "Each edge occurs with
probability `1/Δ`. The categories meeting `W` contribute at most
`5|W|·3(|W|+4)r/(θΔ)`; the ten other categories and fifteen edge cuts
contribute at most `(10·9+15·3)δ/θ = 135δ/θ`." -/
theorem Sampled.mass_discarded_le [Fintype E] [Fintype L] [Fintype ι] {G : Multigraph V E}
    {D : ℕ} {M : ι → Finset E} {p : ι → ℝ} (hS : Sampled G D M p) {r : ℕ}
    (hr : G.MultiplicityLE r) (lab : V → L) (W : Finset V) (hL : Fintype.card L ≤ 5) {θ δ : ℝ}
    (hθ : 0 < θ) (hδ : 0 ≤ δ) :
    mass p (discarded G lab W D r θ δ M) ≤
      (r : ℝ) * (W.card.choose 2 : ℝ) / D + 15 * W.card * (W.card + 4) * r / (θ * D) +
        135 * δ / θ := by
  obtain ⟨F2,hF2⟩ : ∃ F2 : Finset E, F2 =
      ((wCats W).filter (SmallCat G lab W D r θ δ)).biUnion (catClass G lab W) := ⟨_,rfl⟩
  obtain ⟨F3,hF3⟩ : ∃ F3 : Finset E, F3 =
      ((fCats V).filter (SmallCat G lab W D r θ δ)).biUnion (catClass G lab W) := ⟨_,rfl⟩
  obtain ⟨F4,hF4⟩ : ∃ F4 : Finset E, F4 =
      ((cutSets G lab).filter fun B => (B.card : ℝ) ≤ 3 * δ * D / θ).biUnion id := ⟨_,rfl⟩
  have sub : discarded G lab W D r θ δ M ⊆
      univ.filter fun i => ∃ e ∈ G.inducedEdges W ∪ F2 ∪ F3 ∪ F4, e ∈ M i := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_discarded.mp hi with ⟨e,he,_,h1,h2⟩ | ⟨e,he,hc,small⟩ | ⟨S,small,e,he,cut⟩
    · exact ⟨e,mem_union_left _ (mem_union_left _ (mem_union_left _
        (G.mem_inducedEdges.mpr ⟨h1,h2⟩))),he⟩
    · rcases category_mem hc with ⟨_,hw⟩ | ⟨_,hf⟩
      · refine ⟨e,mem_union_left _ (mem_union_left _ (mem_union_right _ ?_)),he⟩
        rw [hF2]
        exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hw,small⟩,mem_catClass.mpr ⟨hc,rfl⟩⟩
      · refine ⟨e,mem_union_left _ (mem_union_right _ ?_),he⟩
        rw [hF3]
        exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hf,small⟩,mem_catClass.mpr ⟨hc,rfl⟩⟩
    · refine ⟨e,mem_union_right _ ?_,he⟩
      rw [hF4]
      have inCut : e ∈ labelCut G lab S := mem_labelCut.mpr cut
      have isCut : labelCut G lab S ∈ cutSets G lab :=
        mem_erase.mpr ⟨ne_empty_of_mem inCut,mem_image.mpr ⟨S,mem_univ _,rfl⟩⟩
      exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨isCut,small⟩,inCut⟩
  have c1 : ((G.inducedEdges W).card : ℝ) ≤ (r : ℝ) * (W.card.choose 2 : ℝ) := by
    exact_mod_cast card_inducedEdges_le G hr W
  have c2 : (F2.card : ℝ) ≤ ((5 * W.card : ℕ) : ℝ) * (3 * (W.card + 4) * r / θ) := by
    rw [hF2]
    apply card_biUnion_le_mul _ _ _ _ (by positivity) ?_
      ((card_le_card (filter_subset _ _)).trans (card_wCats_le hL W))
    intro A hA
    obtain ⟨hw,small⟩ := mem_filter.mp hA
    obtain ⟨w,j,_,rfl⟩ := mem_wCats.mp hw
    exact small
  have c3 : (F3.card : ℝ) ≤ ((10 : ℕ) : ℝ) * (9 * δ * D / θ) := by
    rw [hF3]
    apply card_biUnion_le_mul _ _ _ _ (by positivity) ?_
      ((card_le_card (filter_subset _ _)).trans (card_fCats_le hL))
    intro A hA
    obtain ⟨hf,small⟩ := mem_filter.mp hA
    obtain ⟨s,_,rfl⟩ := mem_fCats.mp hf
    exact small
  have c4 : (F4.card : ℝ) ≤ ((15 : ℕ) : ℝ) * (3 * δ * D / θ) := by
    rw [hF4]
    apply card_biUnion_le_mul _ _ _ _ (by positivity) ?_
      ((card_le_card (filter_subset _ _)).trans (card_cutSets_le G lab hL))
    intro B hB
    exact (mem_filter.mp hB).2
  have total : ((G.inducedEdges W ∪ F2 ∪ F3 ∪ F4).card : ℝ) ≤
      ((G.inducedEdges W).card : ℝ) + F2.card + F3.card + F4.card := by
    have u1 := card_union_le (G.inducedEdges W ∪ F2 ∪ F3) F4
    have u2 := card_union_le (G.inducedEdges W ∪ F2) F3
    have u3 := card_union_le (G.inducedEdges W) F2
    have nat : (G.inducedEdges W ∪ F2 ∪ F3 ∪ F4).card ≤
        (G.inducedEdges W).card + F2.card + F3.card + F4.card := by omega
    exact_mod_cast nat
  have m := (mass_mono hS.nonneg sub).trans (hS.mass_meets_le _)
  have Dpos := hS.cast_pos
  have hθ' : θ ≠ 0 := hθ.ne'
  have hD' : (D : ℝ) ≠ 0 := Dpos.ne'
  push_cast at c2 c3 c4
  have bound : ((G.inducedEdges W ∪ F2 ∪ F3 ∪ F4).card : ℝ) / D ≤
      ((r : ℝ) * (W.card.choose 2 : ℝ) + 5 * W.card * (3 * (W.card + 4) * r / θ) +
        10 * (9 * δ * D / θ) + 15 * (3 * δ * D / θ)) / D :=
    div_le_div_of_nonneg_right (by linarith) Dpos.le
  have same : ((r : ℝ) * (W.card.choose 2 : ℝ) + 5 * W.card * (3 * (W.card + 4) * r / θ) +
      10 * (9 * δ * D / θ) + 15 * (3 * δ * D / θ)) / D =
      (r : ℝ) * (W.card.choose 2 : ℝ) / D + 15 * W.card * (W.card + 4) * r / (θ * D) +
        135 * δ / θ := by
    field_simp
    ring
  linarith

/-- "The discarded probability is at most
`r·C(|W|,2)/Δ + 15|W|(|W|+4)r/(θΔ) + 135δ/θ < θ/2`. Since `δ = θ²/10³`, the
latter quantity is `0.135θ`. The remaining terms are less than `0.365θ` for
sufficiently large `Δ/r`" (lines 2303–2316). -/
theorem Sampled.mass_discarded_lt [Fintype E] [Fintype L] [Fintype ι] {G : Multigraph V E}
    {D : ℕ} {M : ι → Finset E} {p : ι → ℝ} (hS : Sampled G D M p) {r : ℕ}
    (hr : G.MultiplicityLE r) (lab : V → L) (W : Finset V) (hL : Fintype.card L ≤ 5) {θ δ : ℝ}
    (hθ : 0 < θ) (hδ : δ = θ ^ 2 / 1000)
    (hbig : (r : ℝ) * (W.card.choose 2 : ℝ) / D + 15 * W.card * (W.card + 4) * r / (θ * D) <
      365 / 1000 * θ) :
    mass p (discarded G lab W D r θ δ M) < θ / 2 := by
  have δnn : 0 ≤ δ := by
    rw [hδ]
    positivity
  have h := hS.mass_discarded_le hr lab W hL hθ δnn
  have e : 135 * δ / θ = 135 / 1000 * θ := by
    rw [hδ]
    field_simp
  linarith

end Overfull.V64.Crossings
