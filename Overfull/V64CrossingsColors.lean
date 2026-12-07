import Overfull.V64CrossingsRealize

/-! The forest record and the numbers of colors (TeX lines 2335–2375). A
record avoiding `W` consists of a forest on the labels, there are at most
`2^10` such records, and their total probability is at least
`0.49β - θ/2 > β/3`, so one of them, `T₀`, has probability
`b ≥ β/(3·2^10)`. Each record meeting `W` takes `⌊(1-θ)Δ b_T⌋` colors and
`T₀` takes `s = ⌊bΔ/8⌋` colors, with `s ≥ 1000θΔ`. Each record receives at
most `(1-θ)Δ b_T` colors, at most `(1-θ)Δ` colors are taken in total, and
the records require at most `(1-θ)|A|` edges of each category `A`. -/

namespace Overfull.V64.Crossings

open Finset
open scoped Classical

variable {V E L ι : Type*}

/-- The number of edges of a set in an edge cut of labels is given by its
record, when its edges have distinct categories: "a record specifies the
labels at both ends of each edge" (line 2514). -/
theorem card_cut_eq_record {G : Multigraph V E} {lab : V → L} {W : Finset V} {K : Finset E}
    (inj : Set.InjOn (category G lab W) (K : Set E)) (S : Finset L) :
    (K.filter (InCut G lab S)).card =
      ((recordOf G lab W K).filter (catInCut lab S)).card := by
  unfold recordOf
  rw [filter_image,card_image_of_injOn (inj.mono (coe_subset.mpr (filter_subset _ _)))]
  exact congrArg card (filter_congr fun e _ => inCut_iff_category G lab W S e)

/-- Two edge sets with the same record and distinct categories have the
same crossing degree at every label: "its categories give the same
incidences at quotient labels as the record" (line 2396). -/
theorem crossCount_eq_of_record {G : Multigraph V E} {lab : V → L} {W : Finset V}
    {K X : Finset E} (injK : Set.InjOn (category G lab W) (K : Set E))
    (injX : Set.InjOn (category G lab W) (X : Set E))
    (same : recordOf G lab W X = recordOf G lab W K) (j : L) :
    crossCount G lab X j = crossCount G lab K j := by
  unfold crossCount
  rw [card_cut_eq_record injX,card_cut_eq_record injK,same]

/-- "A record avoiding `W` consists solely of a forest on the labels. There
are at most `2^10` such records. Averaging over these records gives one,
denoted by `T₀`" (lines 2335–2344). Here `c` is a lower bound for the
probability of the retained samples without crossing edges at `W`. -/
theorem exists_forest_record [Fintype L] [Fintype ι] {G : Multigraph V E} {lab : V → L}
    {W : Finset V} {M : ι → Finset E} {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hL : Fintype.card L ≤ 5) (R : Finset ι) (keep : ι → Finset E)
    (hkeep : ∀ i ∈ R, KeptOf G lab W (M i) (keep i)) {c : ℝ}
    (hc : c ≤ mass p (R ∩ clearSamples G lab W M)) :
    ∃ T₀ : Finset (Cat V L), T₀ ⊆ fCats V ∧ c / 1024 ≤ recordMass G lab W R keep p T₀ := by
  by_cases cpos : 0 < c
  swap
  · have neg : c / 1024 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp cpos) (by norm_num)
    exact ⟨∅,empty_subset _,neg.trans (recordMass_nonneg G lab W R keep hp ∅)⟩
  have forestRec : ∀ i ∈ R ∩ clearSamples G lab W M,
      recordOf G lab W (keep i) ∈ (fCats V (L := L)).powerset := by
    intro i hi
    obtain ⟨hR,hcl⟩ := mem_inter.mp hi
    rw [mem_powerset]
    intro A hA
    obtain ⟨e,he,rfl⟩ := mem_image.mp hA
    have hk := hkeep i hR
    have cat := hk.cat e he
    have av := mem_clearSamples.mp hcl e (hk.sub he) cat.1
    rcases category_mem cat with ⟨meets,_⟩ | ⟨_,hf⟩
    · rcases meets with h | h
      · exact (av.1 h).elim
      · exact (av.2 h).elim
    · exact hf
  have cover : R ∩ clearSamples G lab W M ⊆ ((fCats V (L := L)).powerset).biUnion
      fun T => R.filter fun i => recordOf G lab W (keep i) = T := by
    intro i hi
    exact mem_biUnion.mpr ⟨_,forestRec i hi,mem_filter.mpr ⟨(mem_inter.mp hi).1,rfl⟩⟩
  have total : c ≤ ∑ T ∈ (fCats V (L := L)).powerset, recordMass G lab W R keep p T :=
    hc.trans ((mass_mono hp cover).trans (mass_biUnion_le hp _ _))
  have cardP : (((fCats V (L := L)).powerset).card : ℝ) ≤ 1024 := by
    rw [card_powerset]
    have le : 2 ^ (fCats V (L := L)).card ≤ 2 ^ 10 :=
      Nat.pow_le_pow_right (by norm_num) (card_fCats_le hL)
    exact_mod_cast le
  have avg : ∑ _T ∈ (fCats V (L := L)).powerset, c / 1024 ≤
      ∑ T ∈ (fCats V (L := L)).powerset, recordMass G lab W R keep p T := by
    rw [sum_const,nsmul_eq_mul]
    have step : (((fCats V (L := L)).powerset).card : ℝ) * (c / 1024) ≤ c := by
      have scaled := mul_le_mul_of_nonneg_right cardP cpos.le
      linarith
    linarith
  obtain ⟨T₀,hT₀,h⟩ := exists_le_of_sum_le ⟨∅,empty_mem_powerset _⟩ avg
  exact ⟨T₀,mem_powerset.mp hT₀,h⟩

/-- "Their total probability is at least
`0.49β - θ/2 = (0.49 - 1/(2·10⁸))β > β/3`" (lines 2337–2341), so the
average over at most `2^10` records is at least `β/(3·2^10)`. -/
theorem forest_mass_bound {β : ℝ} (hβ : 0 < β) :
    β / 3072 ≤ (49 / 100 * β - thetaOf β / 2) / 1024 := by
  unfold thetaOf
  linarith

/-- "Take `⌊(1-θ)Δ b_T⌋` colors for each record meeting `W`, and take
`s = ⌊bΔ/8⌋` colors for `T₀`. Leave every other record unused" (lines
2355–2357). -/
noncomputable def colorCount (θ : ℝ) (D : ℕ) (b : Finset (Cat V L) → ℝ)
    (T₀ T : Finset (Cat V L)) : ℕ :=
  if T = T₀ then ⌊b T₀ * D / 8⌋₊
  else if ∃ z : V × L, Sum.inl z ∈ T then ⌊(1 - θ) * D * b T⌋₊
  else 0

theorem colorCount_self (θ : ℝ) (D : ℕ) (b : Finset (Cat V L) → ℝ) (T₀ : Finset (Cat V L)) :
    colorCount θ D b T₀ T₀ = ⌊b T₀ * D / 8⌋₊ := by
  unfold colorCount
  rw [ite_eq_left rfl]

/-- "Each record receives at most `(1-θ)Δ b_T` colors; this also holds for
`T₀`, since `θ ≤ 10⁻⁸` gives `1/8 < 1-θ`" (lines 2366–2368). -/
theorem colorCount_le {θ : ℝ} (hθ : θ ≤ 7 / 8) (D : ℕ) {b : Finset (Cat V L) → ℝ}
    (hb : ∀ T, 0 ≤ b T) (T₀ T : Finset (Cat V L)) :
    (colorCount θ D b T₀ T : ℝ) ≤ (1 - θ) * D * b T := by
  have Dnn : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have nn : 0 ≤ (1 - θ) * D * b T := mul_nonneg (mul_nonneg (by linarith) Dnn) (hb T)
  unfold colorCount
  by_cases h0 : T = T₀
  · rw [ite_eq_left h0,← h0]
    have fl := Nat.floor_le (div_nonneg (mul_nonneg (hb T) Dnn) (by norm_num : (0 : ℝ) ≤ 8))
    have bd : 0 ≤ b T * D := mul_nonneg (hb T) Dnn
    nlinarith
  · rw [ite_eq_right h0]
    by_cases hW : ∃ z : V × L, Sum.inl z ∈ T
    · rw [ite_eq_left hW]
      exact Nat.floor_le nn
    · rw [ite_eq_right hW,Nat.cast_zero]
      exact nn

/-- "Taking the integer part loses less than one color per record" (line
2404), for the records meeting `W`. -/
theorem lt_colorCount_add_one (θ : ℝ) (D : ℕ) (b : Finset (Cat V L) → ℝ)
    {T₀ T : Finset (Cat V L)} (h0 : T ≠ T₀) (hW : ∃ z : V × L, Sum.inl z ∈ T) :
    (1 - θ) * D * b T < (colorCount θ D b T₀ T : ℝ) + 1 := by
  unfold colorCount
  rw [ite_eq_right h0,ite_eq_left hW]
  exact Nat.lt_floor_add_one _

/-- "The lower bound on `b` and `θ = β/10⁸` give
`b/8 ≥ β/(24·2^10) = (10⁸/(24·2^10))θ > 4000θ`. Taking the integer part
gives `s ≥ bΔ/8 - 1 > 4000θΔ - 1 ≥ 1000θΔ` once `3000θΔ ≥ 1`" (lines
2358–2365). -/
theorem reserve_ge {β b₀ : ℝ} (hβ : 0 ≤ β) (hb : β / 3072 ≤ b₀) {D : ℕ}
    (hbig : 1 ≤ 3000 * thetaOf β * D) : 1000 * thetaOf β * D ≤ (⌊b₀ * D / 8⌋₊ : ℝ) := by
  have Dnn : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have h1 : 4000 * thetaOf β ≤ b₀ / 8 := by
    unfold thetaOf
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 Dnn
  have h3 := Nat.lt_floor_add_one (b₀ * D / 8)
  linarith

/-- "Since `∑_T b_T ≤ 1`, at most `(1-θ)Δ ≤ Δ` colors are taken in total"
(lines 2368–2369). -/
theorem sum_colorCount_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 7 / 8) (D : ℕ)
    {b : Finset (Cat V L) → ℝ} (hb : ∀ T, 0 ≤ b T) (T₀ : Finset (Cat V L))
    (𝒯 : Finset (Finset (Cat V L))) (hsum : ∑ T ∈ 𝒯, b T ≤ 1) :
    (∑ T ∈ 𝒯, (colorCount θ D b T₀ T : ℝ)) ≤ (1 - θ) * D ∧
      ∑ T ∈ 𝒯, colorCount θ D b T₀ T ≤ D := by
  have Dnn : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have h1 : ∑ T ∈ 𝒯, (colorCount θ D b T₀ T : ℝ) ≤ ∑ T ∈ 𝒯, (1 - θ) * D * b T :=
    sum_le_sum fun T _ => colorCount_le hθ D hb T₀ T
  rw [← mul_sum] at h1
  have h2 : (1 - θ) * D * ∑ T ∈ 𝒯, b T ≤ (1 - θ) * D * 1 :=
    mul_le_mul_of_nonneg_left hsum (mul_nonneg (by linarith) Dnn)
  have real : ∑ T ∈ 𝒯, (colorCount θ D b T₀ T : ℝ) ≤ (1 - θ) * D := by linarith
  refine ⟨real,?_⟩
  have le : ((∑ T ∈ 𝒯, colorCount θ D b T₀ T : ℕ) : ℝ) ≤ D := by
    rw [Nat.cast_sum]
    have small : (1 - θ) * D ≤ D := by
      have := mul_nonneg hθ0 Dnn
      linarith
    linarith
  exact_mod_cast le

/-- "For a category `A`, the expected number of kept entries equals the sum
of the probabilities that its individual edges are kept, and is at most
`∑_{e ∈ A} 1/Δ = |A|/Δ`" (lines 2370–2372). -/
theorem recordMass_category_le [Fintype E] [Fintype ι] {G : Multigraph V E} {D : ℕ}
    {M : ι → Finset E} {p : ι → ℝ} (hS : Sampled G D M p) (lab : V → L) (W : Finset V)
    (R : Finset ι) (keep : ι → Finset E) (hkeep : ∀ i ∈ R, KeptOf G lab W (M i) (keep i))
    (𝒯 : Finset (Finset (Cat V L))) (h𝒯 : ∀ i ∈ R, recordOf G lab W (keep i) ∈ 𝒯)
    (A : Cat V L) :
    ∑ T ∈ 𝒯.filter (fun T => A ∈ T), recordMass G lab W R keep p T ≤
      ((catClass G lab W A).card : ℝ) / D := by
  rw [sum_recordMass_filter G lab W R keep p 𝒯 h𝒯 fun T => A ∈ T]
  refine (mass_mono hS.nonneg ?_).trans (hS.mass_meets_le (catClass G lab W A))
  intro i hi
  obtain ⟨hR,hA⟩ := mem_filter.mp hi
  obtain ⟨e,he,rfl⟩ := mem_image.mp hA
  exact mem_filter.mpr ⟨mem_univ _,e,mem_catClass.mpr ⟨(hkeep i hR).cat e he,rfl⟩,
    (hkeep i hR).sub he⟩

/-- "Multiplying by the factor `(1-θ)Δ` used to choose the color counts
shows that the lists require at most `(1-θ)|A|` edges of `A`" (lines
2373–2375). -/
theorem demand_le [Fintype E] [Fintype ι] {G : Multigraph V E} {D : ℕ} {M : ι → Finset E}
    {p : ι → ℝ} (hS : Sampled G D M p) (lab : V → L) (W : Finset V) (R : Finset ι)
    (keep : ι → Finset E) (hkeep : ∀ i ∈ R, KeptOf G lab W (M i) (keep i))
    (𝒯 : Finset (Finset (Cat V L))) (h𝒯 : ∀ i ∈ R, recordOf G lab W (keep i) ∈ 𝒯) {θ : ℝ}
    (hθ : θ ≤ 7 / 8) (T₀ : Finset (Cat V L)) (A : Cat V L) :
    ∑ T ∈ 𝒯.filter (fun T => A ∈ T),
      (colorCount θ D (recordMass G lab W R keep p) T₀ T : ℝ) ≤
      (1 - θ) * (catClass G lab W A).card := by
  have Dpos := hS.cast_pos
  have h1 : ∑ T ∈ 𝒯.filter (fun T => A ∈ T),
      (colorCount θ D (recordMass G lab W R keep p) T₀ T : ℝ) ≤
      ∑ T ∈ 𝒯.filter (fun T => A ∈ T), (1 - θ) * D * recordMass G lab W R keep p T :=
    sum_le_sum fun T _ => colorCount_le hθ D
      (fun T => recordMass_nonneg G lab W R keep hS.nonneg T) T₀ T
  rw [← mul_sum] at h1
  have h2 := recordMass_category_le hS lab W R keep hkeep 𝒯 h𝒯 A
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ) Dpos.le)
  have same : (1 - θ) * D * (((catClass G lab W A).card : ℝ) / D) =
      (1 - θ) * (catClass G lab W A).card := by
    field_simp
  linarith

/-- Colors can be distributed with prescribed numbers: if the numbers `h T`
for `T ∈ 𝒯` add up to at most the number of colors of `C`, each `T ∈ 𝒯` can
be given `h T` colors of `C` and the other colors are left blank. -/
theorem exists_assignment {α κ : Type*} [DecidableEq α] (h : α → ℕ) (𝒯 : Finset α) :
    ∀ C : Finset κ, ∑ T ∈ 𝒯, h T ≤ C.card → ∃ recOf : κ → Option α,
      (∀ T ∈ 𝒯, (C.filter fun c => recOf c = some T).card = h T) ∧
      ∀ c T, recOf c = some T → T ∈ 𝒯 ∧ c ∈ C := by
  induction 𝒯 using Finset.induction_on with
  | empty =>
    intro C _
    exact ⟨fun _ => none,fun _ hT => absurd hT (notMem_empty _),fun _ _ eq => by cases eq⟩
  | insert T 𝒯 hT ih =>
    intro C hsum
    rw [sum_insert hT] at hsum
    obtain ⟨C₁,sub₁,card₁⟩ := exists_subset_card_eq (by omega : h T ≤ C.card)
    have rest : ∑ T' ∈ 𝒯, h T' ≤ (C \ C₁).card := by
      rw [card_sdiff_of_subset sub₁]
      omega
    obtain ⟨recOf',count',mem'⟩ := ih (C \ C₁) rest
    refine ⟨fun c => if c ∈ C₁ then some T else recOf' c,?_,?_⟩
    · intro T' hT'
      rcases mem_insert.mp hT' with eq | hT'
      · have same : (C.filter fun c => (if c ∈ C₁ then some T else recOf' c) = some T') = C₁ := by
          ext c
          rw [mem_filter,eq]
          constructor
          · rintro ⟨_,hc⟩
            by_contra out
            rw [ite_eq_right out] at hc
            exact hT (mem' c T hc).1
          · intro hc
            exact ⟨sub₁ hc,ite_eq_left hc⟩
        rw [same,card₁,eq]
      · have ne : T' ≠ T := fun eq => hT (eq ▸ hT')
        have same : (C.filter fun c => (if c ∈ C₁ then some T else recOf' c) = some T') =
            (C \ C₁).filter fun c => recOf' c = some T' := by
          ext c
          rw [mem_filter,mem_filter,mem_sdiff]
          constructor
          · rintro ⟨hc,eq⟩
            by_cases inC : c ∈ C₁
            · rw [ite_eq_left inC] at eq
              exact (ne (Option.some.inj eq).symm).elim
            · rw [ite_eq_right inC] at eq
              exact ⟨⟨hc,inC⟩,eq⟩
          · rintro ⟨⟨hc,inC⟩,eq⟩
            refine ⟨hc,?_⟩
            rw [ite_eq_right inC]
            exact eq
        rw [same]
        exact count' T' hT'
    · intro c T' eq0
      have eq : (if c ∈ C₁ then some T else recOf' c) = some T' := eq0
      by_cases inC : c ∈ C₁
      · rw [ite_eq_left inC] at eq
        exact ⟨mem_insert.mpr (Or.inl (Option.some.inj eq).symm),sub₁ inC⟩
      · rw [ite_eq_right inC] at eq
        exact ⟨mem_insert_of_mem (mem' c T' eq).1,(mem_sdiff.mp (mem' c T' eq).2).1⟩

end Overfull.V64.Crossings
