import Overfull.V64CrossingsSystem

/-! The partial coloring of the crossing edges (TeX lines 2284–2429). In
the final assignment, every used color has coverage parity `p_j` at each
label `j`, at most `2θΔ` crossing edges are left uncolored at each vertex of
`W`, the reserve colors avoid `W`, and the union of the reserve colors with
the uncolored crossing edges has maximum degree `d` with the three
inequalities (4.4): `d ≤ 2θΔ`, `16d < s` and `2d + 82aΔ < s`. The predicate
`CrossingColoring` collects everything that the completion step uses, and
`exists_crossing_coloring` constructs it in the abstract setting. -/

namespace Overfull.V64.Crossings

open Finset
open scoped Classical

variable {V E L ι : Type*}

/-- Every retained sample has a kept submatching (lines 2318–2327). -/
theorem exists_keep [Fintype E] [Fintype ι] (G : Multigraph V E) (lab : V → L) (W : Finset V)
    (D r : ℕ) (θ δ : ℝ) (M : ι → Finset E) :
    ∃ keep : ι → Finset E,
      ∀ i ∈ retained G lab W D r θ δ M, KeptOf G lab W (M i) (keep i) := by
  have ex : ∀ i, ∃ K, i ∈ retained G lab W D r θ δ M → KeptOf G lab W (M i) K := by
    intro i
    by_cases hi : i ∈ retained G lab W D r θ δ M
    · obtain ⟨K,hK⟩ := exists_kept G lab W (N := M i)
        fun e he cross => categorized_of_not_discards (mem_retained.mp hi) he cross
      exact ⟨K,fun _ => hK⟩
    · exact ⟨∅,fun h => absurd h hi⟩
  choose keep hkeep using ex
  exact ⟨keep,fun i hi => hkeep i hi⟩

/-- The retained samples without crossing edges at `W` (line 2338). -/
theorem mass_retained_clear_ge [Fintype E] [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (G : Multigraph V E) (lab : V → L) (W : Finset V) (D r : ℕ) (θ δ : ℝ) (M : ι → Finset E) :
    mass p (clearSamples G lab W M) - mass p (discarded G lab W D r θ δ M) ≤
      mass p (retained G lab W D r θ δ M ∩ clearSamples G lab W M) := by
  refine (mass_sdiff_ge hp _ _).trans (mass_mono hp ?_)
  intro i hi
  obtain ⟨hc,hd⟩ := mem_sdiff.mp hi
  exact mem_inter.mpr ⟨mem_retained.mpr fun d => hd (mem_discarded.mpr d),hc⟩

/-- "Since a sample has at most one incidence at `u`, discarding samples
decreases the expected number of recorded incidences there by at most" the
discarded probability (lines 2400–2402): if every sample outside `B` that
uses an edge of the set `F` of edges at `v` belongs to `A`, then the
probability of `A` is at least `|F|/Δ` minus the probability of `B`. -/
theorem Sampled.le_mass_of_forall [Fintype ι] {G : Multigraph V E} {D : ℕ}
    {M : ι → Finset E} {p : ι → ℝ} (hS : Sampled G D M p) {v : V} {F : Finset E}
    (hF : ∀ e ∈ F, G.Incident v e) (A B : Finset ι)
    (h : ∀ i, (∃ e ∈ F, e ∈ M i) → i ∉ B → i ∈ A) :
    (F.card : ℝ) / D - mass p B ≤ mass p A := by
  have h1 := hS.le_mass_meets hF
  have h2 := mass_sdiff_ge hS.nonneg (univ.filter fun i => ∃ e ∈ F, e ∈ M i) B
  have sub : (univ.filter fun i => ∃ e ∈ F, e ∈ M i) \ B ⊆ A := by
    intro i hi
    obtain ⟨hm,hb⟩ := mem_sdiff.mp hi
    exact h i (mem_filter.mp hm).2 hb
  have h3 := mass_mono hS.nonneg sub
  linarith

/-- "Each names a different vertex of `W`, because the record came from a
matching" (lines 2389–2390). -/
theorem KeptOf.record_names {G : Multigraph V E} {lab : V → L} {W : Finset V} {N K : Finset E}
    (h : KeptOf G lab W N K) (hN : G.IsMatching N) {w : V} {j j' : L}
    (h1 : Sum.inl (w,j) ∈ recordOf G lab W K) (h2 : Sum.inl (w,j') ∈ recordOf G lab W K) :
    j = j' := by
  obtain ⟨e,he,ce⟩ := mem_image.mp h1
  obtain ⟨f,hf,cf⟩ := mem_image.mp h2
  have ie := (category_eq_inl_iff (h.cat e he)).mp ce
  have jf := (category_eq_inl_iff (h.cat f hf)).mp cf
  have eq : e = f := hN (h.sub he) (h.sub hf) ie.1 jf.1
  rw [eq] at ie
  exact ie.2.2.symm.trans jf.2.2

/-- A record has at most four forest entries (line 2325). -/
theorem KeptOf.record_forest_card [Fintype L] {G : Multigraph V E} {lab : V → L}
    {W : Finset V} {N K : Finset E} (h : KeptOf G lab W N K) (hL : Fintype.card L ≤ 5) :
    ((recordOf G lab W K).filter fun A => ∃ s, A = Sum.inr s).card ≤ 4 := by
  have sub : ((recordOf G lab W K).filter fun A => ∃ s, A = Sum.inr s) ⊆
      (K.filter fun e => (G.ends e).1 ∉ W ∧ (G.ends e).2 ∉ W).image (category G lab W) := by
    intro A hA
    obtain ⟨hmem,s,hs⟩ := mem_filter.mp hA
    obtain ⟨e,he,ce⟩ := mem_image.mp hmem
    have av := category_eq_inr_iff.mp (ce.trans hs)
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,av.1,av.2.1⟩,ce⟩
  have le := h.forest.card_le fun e he => (h.cat e (mem_filter.mp he).1).1
  exact (card_le_card sub).trans (card_image_le.trans (by omega))

/-- The forest of a record on the labels: two different labels are adjacent
if the record has their pair as an entry. -/
def recordGraph (T : Finset (Cat V L)) : SimpleGraph L :=
  SimpleGraph.fromEdgeSet {s | Sum.inr s ∈ T}

/-- "A record avoiding `W` consists solely of a forest on the labels" (line
2335): the forest entries of a record form an acyclic graph. -/
theorem KeptOf.recordGraph_acyclic {G : Multigraph V E} {lab : V → L} {W : Finset V}
    {N K : Finset E} (h : KeptOf G lab W N K) :
    (recordGraph (recordOf G lab W K)).IsAcyclic := by
  have same : {s : Sym2 L | Sum.inr s ∈ recordOf G lab W K} =
      {s | ∃ e ∈ K.filter (fun e => (G.ends e).1 ∉ W ∧ (G.ends e).2 ∉ W),
        labelPair G lab e = s} := by
    ext s
    constructor
    · intro hs
      obtain ⟨e,he,ce⟩ := mem_image.mp hs
      have av := category_eq_inr_iff.mp ce
      exact ⟨e,mem_filter.mpr ⟨he,av.1,av.2.1⟩,av.2.2.symm⟩
    · rintro ⟨e,he,rfl⟩
      obtain ⟨heK,av⟩ := mem_filter.mp he
      exact mem_image.mpr ⟨e,heK,category_of_avoid av.1 av.2⟩
  unfold recordGraph
  rw [same]
  exact h.forest.2

/-- The number of entries of a record at a label has the crossing parity of
the sample at that label. -/
theorem KeptOf.record_parity {G : Multigraph V E} {lab : V → L} {W : Finset V}
    {N K : Finset E} (h : KeptOf G lab W N K) (hN : G.IsMatching N) (j : L) :
    ((recordOf G lab W K).filter (catInCut lab {j})).card % 2 = crossCount G lab N j % 2 := by
  rw [← card_cut_eq_record (h.category_injOn hN) {j}]
  exact h.parity j

theorem colorCount_eq_zero {θ : ℝ} {D : ℕ} {b : Finset (Cat V L) → ℝ}
    {T₀ T : Finset (Cat V L)} (h0 : T ≠ T₀) (hb : b T = 0) : colorCount θ D b T₀ T = 0 := by
  unfold colorCount
  rw [ite_eq_right h0]
  by_cases hW : ∃ z : V × L, Sum.inl z ∈ T
  · rw [ite_eq_left hW,hb,mul_zero,Nat.floor_zero]
  · rw [ite_eq_right hW]

/-- "The number of uncolored crossing edges at `u` is therefore at most
`d_×(u) - (1-θ)(d_×(u) - θΔ/2) + L = θ d_×(u) + (1-θ)θΔ/2 + L
≤ (3/2)θΔ + L ≤ 2θΔ`, using `d_×(u) ≤ Δ` and `L ≤ θΔ/2`" (lines
2406–2415). -/
theorem uncolored_arith {θ D d col Lb : ℝ} (hθ0 : 0 ≤ θ) (hD : 0 ≤ D) (hd : d ≤ D)
    (hcol : (1 - θ) * (d - θ * D / 2) - Lb ≤ col) (hL : Lb ≤ θ * D / 2) :
    d - col ≤ 2 * θ * D := by
  have e : (1 - θ) * (d - θ * D / 2) = d - θ * D / 2 - θ * d + θ * θ * D / 2 := by ring
  have h1 : θ * d ≤ θ * D := mul_le_mul_of_nonneg_left hd hθ0
  have h2 : 0 ≤ θ * θ * D := mul_nonneg (mul_nonneg hθ0 hθ0) hD
  rw [e] at hcol
  linarith

/-- The number `s = ⌊bΔ/8⌋` of reserve colors (line 2356). -/
noncomputable def reserveCount (G : Multigraph V E) (lab : V → L) (W : Finset V)
    (R : Finset ι) (keep : ι → Finset E) (p : ι → ℝ) (D : ℕ) (T₀ : Finset (Cat V L)) : ℕ :=
  ⌊recordMass G lab W R keep p T₀ * D / 8⌋₊

/-- The crossing edges at `v` in "the union of the crossing edges of the
reserve colors with all uncolored crossing edges" (lines 2419–2420). -/
noncomputable def restAt [Fintype E] (G : Multigraph V E) (lab : V → L) {D : ℕ}
    (recOf : Fin D → Option (Finset (Cat V L))) (cls : Fin D → Finset E)
    (T₀ : Finset (Cat V L)) (v : V) : Finset E :=
  (crossingAt G lab v).filter fun e => ∀ c, e ∈ cls c → recOf c = some T₀

/-- The partial coloring of the crossing edges (lines 2284–2429), with the
data and the properties that the completion step uses. Here `R` is the set
of retained samples, `keep i` the kept submatching of the sample `i`, `T₀`
the forest record, `recOf c` the record to which the color `c` is assigned,
and `cls c` the set of edges colored `c`; `θ = thetaOf β`. -/
structure CrossingColoring [Fintype E] [Fintype L] [Fintype ι] (G : Multigraph V E)
    (lab : V → L) (W : Finset V) (D : ℕ) (β a : ℝ) (M : ι → Finset E) (p : ι → ℝ)
    (pj : L → ℕ) (R : Finset ι) (keep : ι → Finset E) (T₀ : Finset (Cat V L))
    (recOf : Fin D → Option (Finset (Cat V L))) (cls : Fin D → Finset E) : Prop where
  /-- Kept submatchings of the retained samples (lines 2318–2327). -/
  kept : ∀ i ∈ R, KeptOf G lab W (M i) (keep i)
  /-- The record `T₀` avoids `W` (line 2343). -/
  forest : T₀ ⊆ fCats V
  /-- `b ≥ β/(3·2^10)` (line 2344). -/
  forest_mass : β / 3072 ≤ recordMass G lab W R keep p T₀
  /-- `T₀` is the record of a retained sample. -/
  forest_occurs : ∃ i ∈ R, recordOf G lab W (keep i) = T₀
  /-- `T₀` is a forest on the labels (line 2335). -/
  forest_acyclic : (recordGraph T₀).IsAcyclic
  /-- The number of entries of `T₀` at the label `j`, which is the degree of
  `j` in this forest, has parity `p_j` (lines 2345–2352). -/
  forest_parity : ∀ j, (T₀.filter (catInCut lab {j})).card % 2 = pj j
  /-- Each assigned color is realized by a matching, and the matchings of
  different colors are disjoint (lines 2377–2397). -/
  system : ColorSystem G lab W D recOf cls
  /-- Colors are assigned only to records of retained samples. -/
  occurs : ∀ c T, recOf c = some T → ∃ i ∈ R, recordOf G lab W (keep i) = T
  /-- The numbers of colors (lines 2355–2357). -/
  count : ∀ T, (univ.filter fun c => recOf c = some T).card =
    colorCount (thetaOf β) D (recordMass G lab W R keep p) T₀ T
  /-- "It has the prescribed crossing parities" (line 2397). -/
  parity : ∀ c T, recOf c = some T → ∀ j, crossCount G lab (cls c) j % 2 = pj j
  /-- `s ≥ 1000θΔ` (line 2364). -/
  reserve_ge : 1000 * thetaOf β * D ≤ (reserveCount G lab W R keep p D T₀ : ℝ)
  /-- "At most `(1-θ)Δ` colors are taken in total" (line 2369). -/
  total : ((univ.filter fun c => ∃ T, recOf c = some T).card : ℝ) ≤ (1 - thetaOf β) * D
  /-- "All records together request at most `(1-θ)|A|`" edges of each
  category `A` (line 2381). -/
  category : ∀ A, (((catClass G lab W A).filter fun e => ∃ c, e ∈ cls c).card : ℝ) ≤
    (1 - thetaOf β) * (catClass G lab W A).card
  /-- "At most `2θΔ` uncolored crossing edges incident with each vertex of
  `W`" (lines 2288–2289 and 2406–2415). -/
  uncolored : ∀ u ∈ W, (((crossingAt G lab u).filter fun e => ¬ ∃ c, e ∈ cls c).card : ℝ) ≤
    2 * thetaOf β * D
  /-- "All these reserve colors avoid `W`" (line 2418). -/
  reserve_avoid : ∀ c, recOf c = some T₀ → ∀ e ∈ cls c, (G.ends e).1 ∉ W ∧ (G.ends e).2 ∉ W
  /-- The first inequality of (4.4) at every vertex. -/
  rest_le : ∀ v, ((restAt G lab recOf cls T₀ v).card : ℝ) ≤ 2 * thetaOf β * D
  /-- The second inequality of (4.4), for the bound `2θΔ` on `d`. -/
  sixteen : 16 * (2 * thetaOf β * D) < (reserveCount G lab W R keep p D T₀ : ℝ)
  /-- The third inequality of (4.4), for the bound `2θΔ` on `d`. -/
  room : 2 * (2 * thetaOf β * D) + 82 * a * D < (reserveCount G lab W R keep p D T₀ : ℝ)

/-- The partial coloring of the crossing edges exists (lines 2284–2429).
The setting is the final assignment `lab` with the set `W`; `β` is the
final probability of the selection, `θ = thetaOf β` and `δ = deltaOf β`.
The hypotheses are what the paper has at that point: samples of total
probability at least `0.49β` have no crossing edge incident with `W`, the
crossing degree is at most `δΔ` outside `W` and at most `Δ` everywhere, the
crossing restriction of every sampled matching has parity `p_j` at `j`, and
`Δ/r` is so large and `a` so small that the four displayed conditions
hold. -/
theorem exists_crossing_coloring [Fintype E] [Fintype L] [Fintype ι] {G : Multigraph V E}
    {D : ℕ} {M : ι → Finset E} {p : ι → ℝ} (hS : Sampled G D M p) {r : ℕ}
    (hr : G.MultiplicityLE r) (lab : V → L) (W : Finset V) (hL : Fintype.card L ≤ 5) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hclear : 49 / 100 * β ≤ mass p (clearSamples G lab W M))
    (hdegW : ∀ v ∉ W, (crossingDegree G lab v : ℝ) ≤ deltaOf β * D)
    (hdeg : ∀ v, crossingDegree G lab v ≤ D) (pj : L → ℕ)
    (hpar : ∀ i j, crossCount G lab (M i) j % 2 = pj j)
    (hbig1 : (r : ℝ) * (W.card.choose 2 : ℝ) / D +
      15 * W.card * (W.card + 4) * r / (thetaOf β * D) < 365 / 1000 * thetaOf β)
    (hbig2 : 1 ≤ 3000 * thetaOf β * D)
    (hbig3 : (recordBound W.card : ℝ) ≤ thetaOf β * D / 2) {a : ℝ}
    (ha : 82 * a ≤ thetaOf β) :
    ∃ (keep : ι → Finset E) (T₀ : Finset (Cat V L))
      (recOf : Fin D → Option (Finset (Cat V L))) (cls : Fin D → Finset E),
      CrossingColoring G lab W D β a M p pj
        (retained G lab W D r (thetaOf β) (deltaOf β) M) keep T₀ recOf cls := by
  have θpos : 0 < thetaOf β := thetaOf_pos hβ0
  have θle : thetaOf β ≤ 1 / 100000000 := thetaOf_le hβ1
  have θ78 : thetaOf β ≤ 7 / 8 := by linarith
  have δdef : deltaOf β = thetaOf β ^ 2 / 1000 := rfl
  have δnn : 0 ≤ deltaOf β := (deltaOf_pos hβ0).le
  have Dpos := hS.cast_pos
  have θD : 0 < thetaOf β * D := mul_pos θpos Dpos
  have hdisc := hS.mass_discarded_lt hr lab W hL θpos δdef hbig1
  obtain ⟨keep,hkeep0⟩ := exists_keep G lab W D r (thetaOf β) (deltaOf β) M
  have hrc0 := mass_retained_clear_ge hS.nonneg G lab W D r (thetaOf β) (deltaOf β) M
  obtain ⟨R,hR⟩ : ∃ R : Finset ι, R = retained G lab W D r (thetaOf β) (deltaOf β) M := ⟨_,rfl⟩
  rw [← hR] at hkeep0 hrc0 ⊢
  have memR : ∀ i, i ∈ R ↔ ¬ Discards G lab W D r (thetaOf β) (deltaOf β) (M i) := by
    intro i
    rw [hR]
    exact mem_retained
  have hrc : 49 / 100 * β - thetaOf β / 2 ≤ mass p (R ∩ clearSamples G lab W M) := by
    linarith
  obtain ⟨T₀,hT₀f,hT₀m⟩ := exists_forest_record hS.nonneg hL R keep hkeep0 hrc
  have hb₀ : β / 3072 ≤ recordMass G lab W R keep p T₀ := (forest_mass_bound hβ0).trans hT₀m
  have b₀pos : 0 < recordMass G lab W R keep p T₀ := lt_of_lt_of_le (by positivity) hb₀
  obtain ⟨i₀,hi₀⟩ := nonempty_of_mass_pos b₀pos
  have hi₀R : i₀ ∈ R := (mem_filter.mp hi₀).1
  have hi₀T : recordOf G lab W (keep i₀) = T₀ := (mem_filter.mp hi₀).2
  obtain ⟨𝒯,h𝒯⟩ : ∃ 𝒯 : Finset (Finset (Cat V L)),
      𝒯 = R.image fun i => recordOf G lab W (keep i) := ⟨_,rfl⟩
  have in𝒯 : ∀ i ∈ R, recordOf G lab W (keep i) ∈ 𝒯 := by
    intro i hi
    rw [h𝒯]
    exact mem_image_of_mem _ hi
  have of𝒯 : ∀ T ∈ 𝒯, ∃ i ∈ R, recordOf G lab W (keep i) = T := by
    intro T hT
    rw [h𝒯] at hT
    exact mem_image.mp hT
  have card𝒯 : 𝒯.card ≤ recordBound W.card := by
    rw [h𝒯]
    exact card_records_le hL hS.matching R keep hkeep0
  have bnn : ∀ T, 0 ≤ recordMass G lab W R keep p T :=
    fun T => recordMass_nonneg G lab W R keep hS.nonneg T
  have bsum : ∑ T ∈ 𝒯, recordMass G lab W R keep p T ≤ 1 := by
    rw [sum_recordMass G lab W R keep p 𝒯 in𝒯]
    exact mass_le_one hS.nonneg hS.total R
  obtain ⟨sumReal,sumNat⟩ := sum_colorCount_le θpos.le θ78 D bnn T₀ 𝒯 bsum
  obtain ⟨recOf,hcount,hrecMem⟩ := exists_assignment
    (colorCount (thetaOf β) D (recordMass G lab W R keep p) T₀) 𝒯 (univ : Finset (Fin D))
    (by rw [card_univ,Fintype.card_fin]; exact sumNat)
  have inT : ∀ c T, recOf c = some T → T ∈ 𝒯 := fun c T h => (hrecMem c T h).1
  have countWith : ∀ (P : Finset (Cat V L) → Prop) [DecidablePred P],
      ((univ.filter fun c => ∃ T, recOf c = some T ∧ P T).card : ℝ) =
        ∑ T ∈ 𝒯.filter P,
          (colorCount (thetaOf β) D (recordMass G lab W R keep p) T₀ T : ℝ) := by
    intro P _
    rw [card_colors_with recOf 𝒯 inT P,Nat.cast_sum]
    exact sum_congr rfl fun T hT => by rw [hcount T (mem_filter.mp hT).1]
  obtain ⟨rec,hrec⟩ : ∃ rec : Fin D → Finset (Cat V L),
      rec = fun c => (recOf c).getD ∅ := ⟨_,rfl⟩
  have recSome : ∀ c T, recOf c = some T → rec c = T := by
    intro c T h
    rw [hrec]
    change (recOf c).getD ∅ = T
    rw [h]
    rfl
  obtain ⟨C,hC⟩ : ∃ C : Finset (Fin D), C = univ.filter fun c => ∃ T, recOf c = some T :=
    ⟨_,rfl⟩
  have memC : ∀ c, c ∈ C ↔ ∃ T, recOf c = some T := by
    intro c
    rw [hC,mem_filter]
    exact and_iff_right (mem_univ c)
  have recC : ∀ c ∈ C, ∃ i ∈ R, recordOf G lab W (keep i) = rec c := by
    intro c hc
    obtain ⟨T,hT⟩ := (memC c).mp hc
    rw [recSome c T hT]
    exact of𝒯 T (inT c T hT)
  have colorsWith : ∀ A : Cat V L, (C.filter fun c' => A ∈ rec c') =
      univ.filter fun c => ∃ T, recOf c = some T ∧ A ∈ T := by
    intro A
    ext c
    rw [mem_filter,mem_filter,memC]
    constructor
    · rintro ⟨⟨T,hT⟩,hA⟩
      rw [recSome c T hT] at hA
      exact ⟨mem_univ c,T,hT,hA⟩
    · rintro ⟨_,T,hT,hA⟩
      refine ⟨⟨T,hT⟩,?_⟩
      rw [recSome c T hT]
      exact hA
  have demandA : ∀ A : Cat V L,
      ((univ.filter fun c => ∃ T, recOf c = some T ∧ A ∈ T).card : ℝ) ≤
        (1 - thetaOf β) * (catClass G lab W A).card := by
    intro A
    rw [countWith fun T => A ∈ T]
    exact demand_le hS lab W R keep hkeep0 𝒯 in𝒯 θ78 T₀ A
  obtain ⟨cls₀,real₀,dis₀⟩ := exists_realization hr θpos δnn hdegW C rec
    (by
      intro c hc w j j' h1 h2
      obtain ⟨i,hi,eq⟩ := recC c hc
      rw [← eq] at h1 h2
      exact (hkeep0 i hi).record_names (hS.matching i) h1 h2)
    (by
      intro c hc
      obtain ⟨i,hi,eq⟩ := recC c hc
      rw [← eq]
      convert (hkeep0 i hi).record_forest_card hL)
    (by
      intro c hc
      obtain ⟨i,hi,eq⟩ := recC c hc
      rw [← eq]
      exact (hkeep0 i hi).card_record (hS.matching i) hL)
    (by
      intro c hc A hA
      obtain ⟨i,hi,eq⟩ := recC c hc
      rw [← eq] at hA
      obtain ⟨e,he,rfl⟩ := mem_image.mp hA
      exact not_small_of_not_discards ((memR i).mp hi) ((hkeep0 i hi).sub he)
        ((hkeep0 i hi).cat e he))
    (by
      intro c _ A _
      rw [colorsWith A]
      exact demandA A)
  obtain ⟨cls,hcls⟩ : ∃ cls : Fin D → Finset E,
      cls = fun c => if c ∈ C then cls₀ c else ∅ := ⟨_,rfl⟩
  have clsIn : ∀ c ∈ C, cls c = cls₀ c := by
    intro c hc
    rw [hcls]
    exact ite_eq_left hc
  have clsOut : ∀ c, c ∉ C → cls c = ∅ := by
    intro c hc
    rw [hcls]
    exact ite_eq_right hc
  have sys : ColorSystem G lab W D recOf cls := by
    refine ⟨?_,?_,?_⟩
    · intro c T hT
      have hc : c ∈ C := (memC c).mpr ⟨T,hT⟩
      rw [clsIn c hc,← recSome c T hT]
      exact real₀ c hc
    · intro c hnone
      apply clsOut
      intro hc
      obtain ⟨T,hT⟩ := (memC c).mp hc
      rw [hnone] at hT
      cases hT
    · intro c c' ne
      by_cases hc : c ∈ C
      · by_cases hc' : c' ∈ C
        · rw [clsIn c hc,clsIn c' hc']
          exact dis₀ c hc c' hc' ne
        · rw [clsOut c' hc']
          exact disjoint_empty_right _
      · rw [clsOut c hc]
        exact disjoint_empty_left _
  have hs : 1000 * thetaOf β * D ≤ (reserveCount G lab W R keep p D T₀ : ℝ) :=
    reserve_ge hβ0.le hb₀ hbig2
  have uncol : ∀ u ∈ W, (((crossingAt G lab u).filter fun e => ¬ ∃ c, e ∈ cls c).card : ℝ) ≤
      2 * thetaOf β * D := by
    intro u hu
    have ge : (univ.filter fun c => ∃ T, recOf c = some T ∧ ∃ j, Sum.inl (u,j) ∈ T).card ≤
        ((crossingAt G lab u).filter fun e => ∃ c, e ∈ cls c).card := by
      convert sys.colored_at_ge u
    have cw := countWith fun T => ∃ j, Sum.inl (u,j) ∈ T
    have each : ∀ T ∈ 𝒯.filter (fun T => ∃ j, Sum.inl (u,j) ∈ T),
        (1 - thetaOf β) * D * recordMass G lab W R keep p T - 1 ≤
          (colorCount (thetaOf β) D (recordMass G lab W R keep p) T₀ T : ℝ) := by
      intro T hT
      obtain ⟨_,j,hj⟩ := mem_filter.mp hT
      have ne : T ≠ T₀ := by
        intro eq
        rw [eq] at hj
        obtain ⟨s,_,hs'⟩ := mem_fCats.mp (hT₀f hj)
        cases hs'
      have lt := lt_colorCount_add_one (thetaOf β) D (recordMass G lab W R keep p) ne
        ⟨(u,j),hj⟩
      linarith
    have s1 := sum_le_sum each
    rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at s1
    have cardF : ((𝒯.filter fun T => ∃ j, Sum.inl (u,j) ∈ T).card : ℝ) ≤
        recordBound W.card := by
      exact_mod_cast (card_le_card (filter_subset _ _)).trans card𝒯
    have mU := sum_recordMass_filter G lab W R keep p 𝒯 in𝒯
      fun T => ∃ j, Sum.inl (u,j) ∈ T
    have h3 := hS.le_mass_of_forall (v := u) (F := crossingAt G lab u)
      (fun e he => (mem_crossingAt.mp he).1)
      (R.filter fun i => ∃ j, Sum.inl (u,j) ∈ recordOf G lab W (keep i))
      (discarded G lab W D r (thetaOf β) (deltaOf β) M) (by
        rintro i ⟨e,he,heM⟩ hd
        have nd : ¬ Discards G lab W D r (thetaOf β) (deltaOf β) (M i) :=
          fun d => hd (mem_discarded.mpr d)
        have iR : i ∈ R := (memR i).mpr nd
        obtain ⟨inc,cross⟩ := mem_crossingAt.mp he
        have catd := categorized_of_not_discards nd heM cross
        have meets : (G.ends e).1 ∈ W ∨ (G.ends e).2 ∈ W := by
          rcases inc with eq | eq
          · exact Or.inl (eq ▸ hu)
          · exact Or.inr (eq ▸ hu)
        have ek := (hkeep0 i iR).atW e heM cross meets
        have cat : category G lab W e = Sum.inl (u,lab (otherEnd G e u)) :=
          (category_eq_inl_iff catd).mpr ⟨inc,hu,rfl⟩
        refine mem_filter.mpr ⟨iR,lab (otherEnd G e u),?_⟩
        rw [← cat]
        exact mem_image_of_mem _ ek)
    have dcard : ((crossingAt G lab u).card : ℝ) = (crossingDegree G lab u : ℝ) := rfl
    rw [dcard] at h3
    have mL : (crossingDegree G lab u : ℝ) / D - thetaOf β / 2 ≤
        ∑ T ∈ 𝒯.filter (fun T => ∃ j, Sum.inl (u,j) ∈ T), recordMass G lab W R keep p T := by
      rw [mU]
      linarith
    have split := card_filter_add_card_filter_not (s := crossingAt G lab u)
      (fun e => ∃ c, e ∈ cls c)
    have splitR : (((crossingAt G lab u).filter fun e => ¬ ∃ c, e ∈ cls c).card : ℝ) =
        (crossingDegree G lab u : ℝ) -
          (((crossingAt G lab u).filter fun e => ∃ c, e ∈ cls c).card : ℝ) := by
      have cast : (((crossingAt G lab u).filter fun e => ∃ c, e ∈ cls c).card : ℝ) +
          (((crossingAt G lab u).filter fun e => ¬ ∃ c, e ∈ cls c).card : ℝ) =
          ((crossingAt G lab u).card : ℝ) := by
        exact_mod_cast split
      linarith
    rw [splitR]
    apply uncolored_arith θpos.le Dpos.le (by exact_mod_cast hdeg u) ?_ hbig3
    have geR : ((univ.filter fun c => ∃ T, recOf c = some T ∧ ∃ j, Sum.inl (u,j) ∈ T).card :
        ℝ) ≤ (((crossingAt G lab u).filter fun e => ∃ c, e ∈ cls c).card : ℝ) := by
      exact_mod_cast ge
    rw [cw] at geR
    have scale := mul_le_mul_of_nonneg_left mL
      (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - thetaOf β) Dpos.le)
    have same : (1 - thetaOf β) * D * ((crossingDegree G lab u : ℝ) / D - thetaOf β / 2) =
        (1 - thetaOf β) * ((crossingDegree G lab u : ℝ) - thetaOf β * D / 2) := by
      field_simp
    linarith
  have restLe : ∀ v, ((restAt G lab recOf cls T₀ v).card : ℝ) ≤ 2 * thetaOf β * D := by
    intro v
    by_cases hv : v ∈ W
    · refine le_trans ?_ (uncol v hv)
      have sub : restAt G lab recOf cls T₀ v ⊆
          (crossingAt G lab v).filter fun e => ¬ ∃ c, e ∈ cls c := by
        intro e he
        obtain ⟨hcr,only⟩ := mem_filter.mp he
        refine mem_filter.mpr ⟨hcr,?_⟩
        rintro ⟨c,hc⟩
        have av := sys.avoids_of_forest (only c hc) hT₀f hc
        rcases (mem_crossingAt.mp hcr).1 with eq | eq
        · exact av.1 (eq ▸ hv)
        · exact av.2 (eq ▸ hv)
      exact_mod_cast card_le_card sub
    · have le : ((restAt G lab recOf cls T₀ v).card : ℝ) ≤ (crossingDegree G lab v : ℝ) := by
        exact_mod_cast card_le_card (filter_subset _ (crossingAt G lab v))
      have dW := hdegW v hv
      have small : deltaOf β * D ≤ 2 * thetaOf β * D := by
        have sq : thetaOf β ^ 2 ≤ thetaOf β := by nlinarith
        have dl : deltaOf β ≤ 2 * thetaOf β := by
          rw [δdef]
          linarith
        exact mul_le_mul_of_nonneg_right dl Dpos.le
      linarith
  refine ⟨keep,T₀,recOf,cls,?_⟩
  exact
    { kept := hkeep0
      forest := hT₀f
      forest_mass := hb₀
      forest_occurs := ⟨i₀,hi₀R,hi₀T⟩
      forest_acyclic := by
        rw [← hi₀T]
        exact (hkeep0 i₀ hi₀R).recordGraph_acyclic
      forest_parity := by
        intro j
        rw [← hi₀T,(hkeep0 i₀ hi₀R).record_parity (hS.matching i₀) j]
        exact hpar i₀ j
      system := sys
      occurs := fun c T hT => of𝒯 T (inT c T hT)
      count := by
        intro T
        by_cases hT : T ∈ 𝒯
        · exact hcount T hT
        · have empty : (univ.filter fun c => recOf c = some T) = ∅ := by
            apply filter_eq_empty_iff.mpr
            intro c _ eq
            exact hT (inT c T eq)
          have ne : T ≠ T₀ := by
            intro eq
            rw [eq,← hi₀T] at hT
            exact hT (in𝒯 i₀ hi₀R)
          have zero : recordMass G lab W R keep p T = 0 := by
            have none : (R.filter fun i => recordOf G lab W (keep i) = T) = ∅ := by
              apply filter_eq_empty_iff.mpr
              intro i hi eq
              rw [← eq] at hT
              exact hT (in𝒯 i hi)
            unfold recordMass
            rw [none]
            exact sum_empty
          rw [empty,card_empty,colorCount_eq_zero ne zero]
      parity := by
        intro c T hT j
        obtain ⟨i,hi,eq⟩ := of𝒯 T (inT c T hT)
        have real := sys.realizes c T hT
        rw [crossCount_eq_of_record ((hkeep0 i hi).category_injOn (hS.matching i)) real.inj
          (real.image.trans eq.symm) j,(hkeep0 i hi).parity j]
        exact hpar i j
      reserve_ge := hs
      total := by
        have h := countWith fun _ => True
        have same : (univ.filter fun c => ∃ T, recOf c = some T ∧ True) =
            univ.filter fun c => ∃ T, recOf c = some T :=
          filter_congr fun c _ => exists_congr fun T => and_iff_left trivial
        rw [same,filter_true_of_mem fun _ _ => trivial] at h
        rw [h]
        exact sumReal
      category := by
        intro A
        have le : (((catClass G lab W A).filter fun e => ∃ c, e ∈ cls c).card : ℝ) ≤
            ((univ.filter fun c => ∃ T, recOf c = some T ∧ A ∈ T).card : ℝ) := by
          exact_mod_cast sys.colored_category_le A
        exact le.trans (demandA A)
      uncolored := uncol
      reserve_avoid := fun c hc e he => sys.avoids_of_forest hc hT₀f he
      rest_le := restLe
      sixteen := by linarith
      room := by
        have aD : 82 * a * D ≤ thetaOf β * D := mul_le_mul_of_nonneg_right ha Dpos.le
        linarith }

/-- The inequalities (4.4) for the maximum degree `d` of the union of the
crossing edges of the reserve colors with all uncolored crossing edges:
`d ≤ 2θΔ`, `16d < s` and `2d + 82aΔ < s` (lines 2419–2429). -/
theorem CrossingColoring.reserve_degree [Fintype V] [Fintype E] [Fintype L] [Fintype ι]
    {G : Multigraph V E} {lab : V → L} {W : Finset V} {D : ℕ} {β a : ℝ} {M : ι → Finset E}
    {p : ι → ℝ} {pj : L → ℕ} {R : Finset ι} {keep : ι → Finset E} {T₀ : Finset (Cat V L)}
    {recOf : Fin D → Option (Finset (Cat V L))} {cls : Fin D → Finset E}
    (h : CrossingColoring G lab W D β a M p pj R keep T₀ recOf cls) (hβ : 0 ≤ β) :
    ∃ d : ℕ, d = univ.sup (fun v => (restAt G lab recOf cls T₀ v).card) ∧
      (d : ℝ) ≤ 2 * thetaOf β * D ∧
      16 * (d : ℝ) < (reserveCount G lab W R keep p D T₀ : ℝ) ∧
      2 * (d : ℝ) + 82 * a * D < (reserveCount G lab W R keep p D T₀ : ℝ) := by
  have nn : 0 ≤ 2 * thetaOf β * D := by
    have t : 0 ≤ thetaOf β := div_nonneg hβ (by norm_num)
    positivity
  have le : univ.sup (fun v => (restAt G lab recOf cls T₀ v).card) ≤
      ⌊2 * thetaOf β * (D : ℝ)⌋₊ :=
    Finset.sup_le fun v _ => Nat.le_floor (h.rest_le v)
  have real : ((univ.sup fun v => (restAt G lab recOf cls T₀ v).card : ℕ) : ℝ) ≤
      2 * thetaOf β * D :=
    le_trans (by exact_mod_cast le) (Nat.floor_le nn)
  have s16 := h.sixteen
  have s2 := h.room
  exact ⟨_,rfl,real,by linarith,by linarith⟩

end Overfull.V64.Crossings
