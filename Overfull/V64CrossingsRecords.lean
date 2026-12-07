import Overfull.V64CrossingsDiscard
import Overfull.V64CrossingsForest
import Mathlib.Data.Nat.Choose.Bounds

/-! The kept submatchings and their records (TeX lines 2318–2333). "From
each retained sample, we keep a submatching with the same crossing parities
and at most `|W|+4` edges. Keep all crossing edges incident with `W`." The
other crossing edges are reduced to a forest of the quotient by removing
circuits. The record of the kept submatching is the list of the categories
of its edges; these categories are distinct, so the record is given here as
a set of categories. There are at most `|W|+4` entries from at most
`5|W|+10` categories, and the number of possible records is at most
`∑_{j=0}^{|W|+4} (5|W|+10)^j`. -/

namespace Overfull.V64.Crossings

open Finset
open scoped Classical

variable {V E L ι : Type*}

/-- `K` is a kept submatching of the sample `N` (lines 2318–2327): it
consists of crossing edges of `N` that are not inside `W`, it contains all
crossing edges of `N` incident with `W`, its edges avoiding `W` form a
forest in the quotient on the labels, and it has the same crossing parities
as `N`. -/
structure KeptOf (G : Multigraph V E) (lab : V → L) (W : Finset V) (N K : Finset E) : Prop where
  sub : K ⊆ N
  cat : ∀ e ∈ K, Categorized G lab W e
  atW : ∀ e ∈ N, Crossing G lab e → ((G.ends e).1 ∈ W ∨ (G.ends e).2 ∈ W) → e ∈ K
  forest : LabelForest G lab (K.filter fun e => (G.ends e).1 ∉ W ∧ (G.ends e).2 ∉ W)
  parity : ∀ j, crossCount G lab K j % 2 = crossCount G lab N j % 2

/-- A sample without crossing edges inside `W` has a kept submatching
(lines 2318–2327). -/
theorem exists_kept (G : Multigraph V E) (lab : V → L) (W : Finset V) {N : Finset E}
    (hN : ∀ e ∈ N, Crossing G lab e → Categorized G lab W e) : ∃ K, KeptOf G lab W N K := by
  obtain ⟨A,hA⟩ : ∃ A : Finset E, A = N.filter fun e =>
      Crossing G lab e ∧ ((G.ends e).1 ∈ W ∨ (G.ends e).2 ∈ W) := ⟨_,rfl⟩
  obtain ⟨F,hF⟩ : ∃ F : Finset E, F = N.filter fun e =>
      Crossing G lab e ∧ (G.ends e).1 ∉ W ∧ (G.ends e).2 ∉ W := ⟨_,rfl⟩
  have memA (e : E) : e ∈ A ↔
      e ∈ N ∧ Crossing G lab e ∧ ((G.ends e).1 ∈ W ∨ (G.ends e).2 ∈ W) := by
    rw [hA,mem_filter]
  have memF (e : E) : e ∈ F ↔
      e ∈ N ∧ Crossing G lab e ∧ (G.ends e).1 ∉ W ∧ (G.ends e).2 ∉ W := by
    rw [hF,mem_filter]
  obtain ⟨K₀,sub₀,forest₀,par₀⟩ := exists_forest_sub G lab F.card F rfl
    fun e he => ((memF e).mp he).2.1
  have avoid₀ : ∀ e ∈ K₀, (G.ends e).1 ∉ W ∧ (G.ends e).2 ∉ W :=
    fun e he => ((memF e).mp (sub₀ he)).2.2
  have same : ((A ∪ K₀).filter fun e => (G.ends e).1 ∉ W ∧ (G.ends e).2 ∉ W) = K₀ := by
    ext e
    rw [mem_filter,mem_union]
    constructor
    · rintro ⟨inA | inK,av⟩
      · rcases ((memA e).mp inA).2.2 with h | h
        · exact (av.1 h).elim
        · exact (av.2 h).elim
      · exact inK
    · intro inK
      exact ⟨Or.inr inK,avoid₀ e inK⟩
  have dis : Disjoint A K₀ := by
    rw [disjoint_left]
    intro e inA inK
    rcases ((memA e).mp inA).2.2 with h | h
    · exact (avoid₀ e inK).1 h
    · exact (avoid₀ e inK).2 h
  have disF : Disjoint A F := by
    rw [disjoint_left]
    intro e inA inF
    rcases ((memA e).mp inA).2.2 with h | h
    · exact ((memF e).mp inF).2.2.1 h
    · exact ((memF e).mp inF).2.2.2 h
  have split : ∀ j, crossCount G lab N j = crossCount G lab A j + crossCount G lab F j := by
    intro j
    unfold crossCount
    rw [← card_union_of_disjoint (disjoint_filter_filter disF),← filter_union]
    congr 1
    ext e
    rw [mem_filter,mem_filter,mem_union,memA,memF]
    constructor
    · rintro ⟨he,cut⟩
      refine ⟨?_,cut⟩
      by_cases h : (G.ends e).1 ∈ W ∨ (G.ends e).2 ∈ W
      · exact Or.inl ⟨he,cut.crossing,h⟩
      · exact Or.inr ⟨he,cut.crossing,fun h1 => h (Or.inl h1),fun h2 => h (Or.inr h2)⟩
    · rintro ⟨h | h,cut⟩
      · exact ⟨h.1,cut⟩
      · exact ⟨h.1,cut⟩
  refine ⟨A ∪ K₀,?_,?_,?_,?_,?_⟩
  · exact union_subset (fun e he => ((memA e).mp he).1) fun e he => ((memF e).mp (sub₀ he)).1
  · intro e he
    rcases mem_union.mp he with inA | inK
    · exact hN e ((memA e).mp inA).1 ((memA e).mp inA).2.1
    · exact ⟨((memF e).mp (sub₀ inK)).2.1,fun both => (avoid₀ e inK).1 both.1⟩
  · intro e he cross meets
    exact mem_union_left _ ((memA e).mpr ⟨he,cross,meets⟩)
  · rw [same]
    exact forest₀
  · intro j
    have k : crossCount G lab (A ∪ K₀) j = crossCount G lab A j + crossCount G lab K₀ j := by
      unfold crossCount
      rw [filter_union,card_union_of_disjoint (disjoint_filter_filter dis)]
    have p0 := par₀ j
    rw [k,split j]
    omega

/-- An end in `W` of an edge that meets `W`. -/
private noncomputable def wEnd (G : Multigraph V E) (W : Finset V) (e : E) : V :=
  if (G.ends e).1 ∈ W then (G.ends e).1 else (G.ends e).2

private theorem wEnd_incident (G : Multigraph V E) (W : Finset V) (e : E) :
    G.Incident (wEnd G W e) e := by
  unfold wEnd
  by_cases h1 : (G.ends e).1 ∈ W
  · rw [ite_eq_left h1]
    exact Or.inl rfl
  · rw [ite_eq_right h1]
    exact Or.inr rfl

private theorem wEnd_mem {G : Multigraph V E} {W : Finset V} {e : E}
    (meets : ¬ ((G.ends e).1 ∉ W ∧ (G.ends e).2 ∉ W)) : wEnd G W e ∈ W := by
  unfold wEnd
  by_cases h1 : (G.ends e).1 ∈ W
  · rw [ite_eq_left h1]
    exact h1
  · rw [ite_eq_right h1]
    by_contra h2
    exact meets ⟨h1,h2⟩

namespace KeptOf

variable {G : Multigraph V E} {lab : V → L} {W : Finset V} {N K : Finset E}

/-- Two kept edges of the same category are equal: at a vertex of `W` the
matching has one edge, and the forest has one edge on each pair of labels.
"Each names a different vertex of `W`, because the record came from a
matching" (line 2389); "a forest uses at most one edge on each of the label
pairs" (line 2336). -/
theorem category_injOn (h : KeptOf G lab W N K) (hN : G.IsMatching N) :
    Set.InjOn (category G lab W) (K : Set E) := by
  intro e he f hf eq
  have he' : e ∈ K := mem_coe.mp he
  have hf' : f ∈ K := mem_coe.mp hf
  rcases hcat : category G lab W e with ⟨w,j⟩ | s
  · have ie := (category_eq_inl_iff (h.cat e he')).mp hcat
    have jf := (category_eq_inl_iff (h.cat f hf')).mp (eq.symm.trans hcat)
    exact hN (h.sub he') (h.sub hf') ie.1 jf.1
  · have ae := category_eq_inr_iff.mp hcat
    have af := category_eq_inr_iff.mp (eq.symm.trans hcat)
    apply h.forest.1 (mem_coe.mpr (mem_filter.mpr ⟨he',ae.1,ae.2.1⟩))
      (mem_coe.mpr (mem_filter.mpr ⟨hf',af.1,af.2.1⟩))
    exact ae.2.2.symm.trans af.2.2

/-- The kept submatching has "at most `|W|+4` edges" (line 2319). -/
theorem card_le [Fintype L] (h : KeptOf G lab W N K) (hN : G.IsMatching N)
    (hL : Fintype.card L ≤ 5) : K.card ≤ W.card + 4 := by
  have split := card_filter_add_card_filter_not (s := K)
    (fun e => (G.ends e).1 ∉ W ∧ (G.ends e).2 ∉ W)
  have f4 : (K.filter fun e => (G.ends e).1 ∉ W ∧ (G.ends e).2 ∉ W).card ≤ 4 := by
    have le := h.forest.card_le fun e he => (h.cat e (mem_filter.mp he).1).1
    omega
  have wpart : (K.filter fun e => ¬ ((G.ends e).1 ∉ W ∧ (G.ends e).2 ∉ W)).card ≤ W.card := by
    apply card_le_card_of_injOn (wEnd G W)
    · intro e he
      exact mem_coe.mpr (wEnd_mem (mem_filter.mp (mem_coe.mp he)).2)
    · intro e he f hf eq
      have ie := wEnd_incident G W e
      rw [eq] at ie
      exact hN (h.sub (mem_filter.mp (mem_coe.mp he)).1) (h.sub (mem_filter.mp (mem_coe.mp hf)).1)
        ie (wEnd_incident G W f)
  omega

end KeptOf

/-- The record of a kept submatching: "the list of categories of its edges"
(line 2327). The categories of the kept edges are distinct, so the list in
a fixed order is given by the set of its entries. -/
noncomputable def recordOf (G : Multigraph V E) (lab : V → L) (W : Finset V) (K : Finset E) :
    Finset (Cat V L) :=
  K.image (category G lab W)

/-- "There are at most `|W|+4` entries" (line 2329). -/
theorem KeptOf.card_record [Fintype L] {G : Multigraph V E} {lab : V → L} {W : Finset V}
    {N K : Finset E} (h : KeptOf G lab W N K) (hN : G.IsMatching N)
    (hL : Fintype.card L ≤ 5) : (recordOf G lab W K).card ≤ W.card + 4 :=
  card_image_le.trans (h.card_le hN hL)

/-- The entries of a record are categories meeting `W` or pairs of distinct
labels. -/
theorem KeptOf.record_subset [Fintype L] {G : Multigraph V E} {lab : V → L} {W : Finset V}
    {N K : Finset E} (h : KeptOf G lab W N K) : recordOf G lab W K ⊆ wCats W ∪ fCats V := by
  intro A hA
  obtain ⟨e,he,rfl⟩ := mem_image.mp hA
  rcases category_mem (h.cat e he) with ⟨_,hw⟩ | ⟨_,hf⟩
  · exact mem_union_left _ hw
  · exact mem_union_right _ hf

/-- The bound `∑_{j=0}^{w+4} (5w+10)^j` on the number of records when
`|W| = w` (line 2331). -/
def recordBound (w : ℕ) : ℕ := ∑ j ∈ range (w + 4 + 1), (5 * w + 10) ^ j

theorem recordBound_mono {w w' : ℕ} (h : w ≤ w') : recordBound w ≤ recordBound w' := by
  unfold recordBound
  calc ∑ j ∈ range (w + 4 + 1), (5 * w + 10) ^ j
      ≤ ∑ j ∈ range (w + 4 + 1), (5 * w' + 10) ^ j :=
        sum_le_sum fun j _ => Nat.pow_le_pow_left (by omega) j
    _ ≤ ∑ j ∈ range (w' + 4 + 1), (5 * w' + 10) ^ j :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
          fun _ _ _ => Nat.zero_le _

/-- A set with at most `n` elements has at most `∑_{j=0}^{m} n^j` subsets
with at most `m` elements. -/
theorem card_small_subsets_le {α : Type*} (s : Finset α) (m n : ℕ) (hs : s.card ≤ n) :
    ((s.powerset).filter fun T => T.card ≤ m).card ≤ ∑ j ∈ range (m + 1), n ^ j := by
  have sub : ((s.powerset).filter fun T => T.card ≤ m) ⊆
      (range (m + 1)).biUnion fun j => powersetCard j s := by
    intro T hT
    obtain ⟨hp,hc⟩ := mem_filter.mp hT
    exact mem_biUnion.mpr ⟨T.card,mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨mem_powerset.mp hp,rfl⟩⟩
  calc ((s.powerset).filter fun T => T.card ≤ m).card
      ≤ ((range (m + 1)).biUnion fun j => powersetCard j s).card := card_le_card sub
    _ ≤ ∑ j ∈ range (m + 1), (powersetCard j s).card := card_biUnion_le
    _ ≤ ∑ j ∈ range (m + 1), n ^ j := by
        apply sum_le_sum
        intro j _
        rw [card_powersetCard]
        exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hs j)

/-- "There are at most `|W|+4` entries from at most `5|W|+10` categories.
The number of possible lists is at most `∑_{j=0}^{|W|+4}(5|W|+10)^j`"
(lines 2329–2331): the records of the kept submatchings of a family of
matchings number at most `recordBound |W|`. -/
theorem card_records_le [Fintype L] {G : Multigraph V E} {lab : V → L} {W : Finset V}
    (hL : Fintype.card L ≤ 5) {M : ι → Finset E} (hM : ∀ i, G.IsMatching (M i))
    (R : Finset ι) (keep : ι → Finset E) (hkeep : ∀ i ∈ R, KeptOf G lab W (M i) (keep i)) :
    (R.image fun i => recordOf G lab W (keep i)).card ≤ recordBound W.card := by
  have cats : (wCats (L := L) W ∪ fCats V).card ≤ 5 * W.card + 10 :=
    (card_union_le _ _).trans (Nat.add_le_add (card_wCats_le hL W) (card_fCats_le hL))
  have sub : (R.image fun i => recordOf G lab W (keep i)) ⊆
      ((wCats (L := L) W ∪ fCats V).powerset).filter fun T => T.card ≤ W.card + 4 := by
    intro T hT
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hT
    exact mem_filter.mpr ⟨mem_powerset.mpr (hkeep i hi).record_subset,
      (hkeep i hi).card_record (hM i) hL⟩
  exact (card_le_card sub).trans (card_small_subsets_le _ _ _ cats)

/-- "`b_T` is the probability of this record in the full distribution" (line
2328): the total probability of the samples of `R` whose kept submatching
has the record `T`. Here `R` is the set of retained samples. -/
noncomputable def recordMass (G : Multigraph V E) (lab : V → L) (W : Finset V) (R : Finset ι)
    (keep : ι → Finset E) (p : ι → ℝ) (T : Finset (Cat V L)) : ℝ :=
  mass p (R.filter fun i => recordOf G lab W (keep i) = T)

theorem recordMass_nonneg (G : Multigraph V E) (lab : V → L) (W : Finset V) (R : Finset ι)
    (keep : ι → Finset E) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (T : Finset (Cat V L)) :
    0 ≤ recordMass G lab W R keep p T :=
  mass_nonneg hp _

/-- The probabilities of the records with a property `P` add up to the
probability of the samples whose record has the property. -/
theorem sum_recordMass_filter (G : Multigraph V E) (lab : V → L) (W : Finset V)
    (R : Finset ι) (keep : ι → Finset E) (p : ι → ℝ) (𝒯 : Finset (Finset (Cat V L)))
    (h𝒯 : ∀ i ∈ R, recordOf G lab W (keep i) ∈ 𝒯) (P : Finset (Cat V L) → Prop)
    [DecidablePred P] :
    ∑ T ∈ 𝒯.filter P, recordMass G lab W R keep p T =
      mass p (R.filter fun i => P (recordOf G lab W (keep i))) := by
  have maps : ∀ i ∈ R.filter (fun i => P (recordOf G lab W (keep i))),
      recordOf G lab W (keep i) ∈ 𝒯.filter P := by
    intro i hi
    exact mem_filter.mpr ⟨h𝒯 i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have h := sum_fiberwise_of_maps_to maps p
  unfold mass
  rw [← h]
  apply sum_congr rfl
  intro T hT
  unfold recordMass mass
  apply sum_congr _ fun _ _ => rfl
  ext i
  rw [mem_filter,mem_filter,mem_filter]
  constructor
  · rintro ⟨hi,eq⟩
    exact ⟨⟨hi,by rw [eq]; exact (mem_filter.mp hT).2⟩,eq⟩
  · rintro ⟨⟨hi,_⟩,eq⟩
    exact ⟨hi,eq⟩

/-- The probabilities of all records add up to the probability of `R`. -/
theorem sum_recordMass (G : Multigraph V E) (lab : V → L) (W : Finset V) (R : Finset ι)
    (keep : ι → Finset E) (p : ι → ℝ) (𝒯 : Finset (Finset (Cat V L)))
    (h𝒯 : ∀ i ∈ R, recordOf G lab W (keep i) ∈ 𝒯) :
    ∑ T ∈ 𝒯, recordMass G lab W R keep p T = mass p R := by
  have h := sum_recordMass_filter G lab W R keep p 𝒯 h𝒯 (fun _ => True)
  rw [filter_true_of_mem fun _ _ => trivial,filter_true_of_mem fun _ _ => trivial] at h
  exact h

end Overfull.V64.Crossings
