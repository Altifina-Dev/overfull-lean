import Overfull.V64CrossingsRecords

/-! The realization of the assigned colors (TeX lines 2377–2397). "For each
color assigned to a record, choose a previously unused edge from the
category specified by each entry of that record. The edges chosen for that
color must form a matching in `J*`." Each category has more than a `θ`
fraction of its edges unused. The forest entries are chosen first: the
earlier forest edges of the color occupy at most eight vertices outside `W`,
each of which excludes at most `δΔ` edges, and the category has more than
`9δΔ` unused edges. Then the entries meeting `W` are chosen: at most
`2(|W|+4)` occupied vertices outside `W` each exclude at most `r` edges to
the named vertex, and the category has more than `3(|W|+4)r` unused
edges. -/

namespace Overfull.V64.Crossings

open Finset
open scoped Classical

variable {V E L κ : Type*}

/-- The edge set `X` realizes the record `T` (lines 2377–2379): `X` is a
matching that consists of one edge from the category of each entry of
`T`. -/
structure Realizes (G : Multigraph V E) (lab : V → L) (W : Finset V) (X : Finset E)
    (T : Finset (Cat V L)) : Prop where
  matching : G.IsMatching X
  cat : ∀ e ∈ X, Categorized G lab W e
  inj : Set.InjOn (category G lab W) (X : Set E)
  image : recordOf G lab W X = T

theorem realizes_empty (G : Multigraph V E) (lab : V → L) (W : Finset V) :
    Realizes G lab W ∅ ∅ where
  matching := fun _ _ _ he => absurd he (notMem_empty _)
  cat := fun _ he => absurd he (notMem_empty _)
  inj := by
    rw [coe_empty]
    exact Set.injOn_empty _
  image := image_empty _

namespace Realizes

variable {G : Multigraph V E} {lab : V → L} {W : Finset V} {X : Finset E}
  {T : Finset (Cat V L)}

theorem card_eq (h : Realizes G lab W X T) : X.card = T.card := by
  rw [← h.image]
  exact (card_image_of_injOn h.inj).symm

theorem mem_record (h : Realizes G lab W X T) {e : E} (he : e ∈ X) :
    category G lab W e ∈ T := by
  rw [← h.image]
  exact mem_image_of_mem _ he

/-- Adding an edge of a new category that shares no vertex with the edges
chosen so far. -/
theorem insert (h : Realizes G lab W X T) {e : E} {A : Cat V L} (hA : A ∉ T)
    (hc : Categorized G lab W e) (hcat : category G lab W e = A)
    (free : ∀ f ∈ X, ∀ v, G.Incident v e → ¬ G.Incident v f) :
    Realizes G lab W (insert e X) (insert A T) where
  matching := by
    intro v f g hf hg ivf ivg
    rcases mem_insert.mp hf with eqf | hf <;> rcases mem_insert.mp hg with eqg | hg
    · rw [eqf,eqg]
    · rw [eqf] at ivf
      exact (free g hg v ivf ivg).elim
    · rw [eqg] at ivg
      exact (free f hf v ivg ivf).elim
    · exact h.matching hf hg ivf ivg
  cat := by
    intro f hf
    rcases mem_insert.mp hf with eqf | hf
    · rw [eqf]
      exact hc
    · exact h.cat f hf
  inj := by
    intro f hf g hg eq
    rcases mem_insert.mp (mem_coe.mp hf) with eqf | hf <;>
      rcases mem_insert.mp (mem_coe.mp hg) with eqg | hg
    · rw [eqf,eqg]
    · rw [eqf,hcat] at eq
      exact (hA (by rw [eq]; exact h.mem_record hg)).elim
    · rw [eqg,hcat] at eq
      exact (hA (by rw [← eq]; exact h.mem_record hf)).elim
    · exact h.inj (mem_coe.mpr hf) (mem_coe.mpr hg) eq
  image := by
    unfold recordOf
    rw [image_insert,hcat]
    exact congrArg (Insert.insert A) h.image

end Realizes

/-- The vertices covered by the edges of `X`. -/
noncomputable def occupied (G : Multigraph V E) (X : Finset E) : Finset V :=
  X.biUnion G.endVertices

theorem mem_occupied {G : Multigraph V E} {X : Finset E} {v : V} :
    v ∈ occupied G X ↔ ∃ f ∈ X, G.Incident v f := by
  unfold occupied
  rw [mem_biUnion]
  constructor
  · rintro ⟨f,hf,hv⟩
    exact ⟨f,hf,G.mem_endVertices.mp hv⟩
  · rintro ⟨f,hf,hv⟩
    exact ⟨f,hf,G.mem_endVertices.mpr hv⟩

theorem card_occupied_le (G : Multigraph V E) (X : Finset E) :
    (occupied G X).card ≤ 2 * X.card := by
  unfold occupied
  calc (X.biUnion G.endVertices).card ≤ ∑ e ∈ X, (G.endVertices e).card := card_biUnion_le
    _ ≤ X.card • 2 := sum_le_card_nsmul _ _ _ fun e _ => by
        unfold Multigraph.endVertices
        exact card_le_two
    _ = 2 * X.card := by rw [smul_eq_mul,Nat.mul_comm]

/-- If the used edges of the set `cl` and its edges that share a vertex with
`X` are fewer than all its edges, an unused edge of `cl` shares no vertex
with `X`. -/
theorem exists_free_edge (G : Multigraph V E) (cl Used X blocked : Finset E)
    (hblocked : ∀ e ∈ cl, (∃ f ∈ X, ∃ v, G.Incident v e ∧ G.Incident v f) → e ∈ blocked)
    (room : (Used ∩ cl).card + blocked.card < cl.card) :
    ∃ e ∈ cl, e ∉ Used ∧ ∀ f ∈ X, ∀ v, G.Incident v e → ¬ G.Incident v f := by
  by_contra none
  push Not at none
  have cover : cl ⊆ (Used ∩ cl) ∪ blocked := by
    intro e he
    by_cases hu : e ∈ Used
    · exact mem_union_left _ (mem_inter.mpr ⟨hu,he⟩)
    · obtain ⟨f,hf,v,ive,ivf⟩ := none e he hu
      exact mem_union_right _ (hblocked e he ⟨f,hf,v,ive,ivf⟩)
  have le := (card_le_card cover).trans (card_union_le _ _)
  omega

/-- "For a fixed color, first choose its forest edges. The edges already
chosen for this forest record occupy at most eight vertices of `J*`, all
outside `W`. Each such vertex excludes at most `δΔ` edges of the next
category, while that category has more than `9δΔ` unused edges. Thus an
edge disjoint from all earlier choices for this color exists" (lines
2382–2387). -/
private theorem realize_forest [Fintype E] {G : Multigraph V E} {lab : V → L} {W : Finset V}
    {D r : ℕ} {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 ≤ δ)
    (hdeg : ∀ v ∉ W, (crossingDegree G lab v : ℝ) ≤ δ * D) (Used : Finset E)
    (T₁ : Finset (Cat V L)) :
    (∀ A ∈ T₁, ∃ s, A = Sum.inr s) → T₁.card ≤ 4 →
    (∀ A ∈ T₁, ¬ SmallCat G lab W D r θ δ A) →
    (∀ A ∈ T₁, ((Used ∩ catClass G lab W A).card : ℝ) + θ * (catClass G lab W A).card <
      (catClass G lab W A).card) →
    ∃ X, Realizes G lab W X T₁ ∧ Disjoint X Used := by
  induction T₁ using Finset.induction_on with
  | empty =>
    intro _ _ _ _
    exact ⟨∅,realizes_empty G lab W,disjoint_empty_left _⟩
  | insert A T₁ hA ih =>
    intro allInr card4 large room
    obtain ⟨X,hX,dis⟩ := ih (fun B hB => allInr B (mem_insert_of_mem hB))
      ((card_le_card (subset_insert A T₁)).trans card4)
      (fun B hB => large B (mem_insert_of_mem hB)) (fun B hB => room B (mem_insert_of_mem hB))
    obtain ⟨s,hs⟩ := allInr A (mem_insert_self A T₁)
    have cardX : X.card ≤ 3 := by
      have eq := hX.card_eq
      rw [card_insert_of_notMem hA] at card4
      omega
    have avoid : ∀ f ∈ X, (G.ends f).1 ∉ W ∧ (G.ends f).2 ∉ W := by
      intro f hf
      obtain ⟨s',hs'⟩ := allInr _ (mem_insert_of_mem (hX.mem_record hf))
      have av := category_eq_inr_iff.mp hs'
      exact ⟨av.1,av.2.1⟩
    obtain ⟨blocked,hb⟩ : ∃ blocked : Finset E,
        blocked = (occupied G X).biUnion (crossingAt G lab) := ⟨_,rfl⟩
    have hblocked : ∀ e ∈ catClass G lab W A,
        (∃ f ∈ X, ∃ v, G.Incident v e ∧ G.Incident v f) → e ∈ blocked := by
      rintro e he ⟨f,hf,v,ive,ivf⟩
      rw [hb]
      exact mem_biUnion.mpr ⟨v,mem_occupied.mpr ⟨f,hf,ivf⟩,
        mem_crossingAt.mpr ⟨ive,(mem_catClass.mp he).1.1⟩⟩
    have occOut : ∀ v ∈ occupied G X, v ∉ W := by
      intro v hv
      obtain ⟨f,hf,ivf⟩ := mem_occupied.mp hv
      rcases ivf with eq | eq <;> rw [eq]
      · exact (avoid f hf).1
      · exact (avoid f hf).2
    have nn : 0 ≤ δ * D := mul_nonneg hδ (Nat.cast_nonneg D)
    have cardB : (blocked.card : ℝ) ≤ 8 * (δ * D) := by
      have h1 : (blocked.card : ℝ) ≤ ∑ v ∈ occupied G X, (crossingDegree G lab v : ℝ) := by
        rw [hb]
        exact_mod_cast card_biUnion_le (s := occupied G X) (t := crossingAt G lab)
      have h2 : ∑ v ∈ occupied G X, (crossingDegree G lab v : ℝ) ≤
          (occupied G X).card • (δ * D) :=
        sum_le_card_nsmul _ _ _ fun v hv => hdeg v (occOut v hv)
      rw [nsmul_eq_mul] at h2
      have h3 : ((occupied G X).card : ℝ) ≤ 8 := by
        have le := card_occupied_le G X
        exact_mod_cast (by omega : (occupied G X).card ≤ 8)
      have h4 := mul_le_mul_of_nonneg_right h3 nn
      linarith
    have ns : ¬ SmallCat G lab W D r θ δ A := large A (mem_insert_self A T₁)
    rw [hs] at ns
    have ns' : ¬ ((catClass G lab W (Sum.inr s)).card : ℝ) ≤ 9 * δ * D / θ := ns
    have big := not_le.mp ns'
    rw [div_lt_iff₀ hθ,← hs] at big
    have roomA := room A (mem_insert_self A T₁)
    have natRoom : (Used ∩ catClass G lab W A).card + blocked.card <
        (catClass G lab W A).card := by
      have real : ((Used ∩ catClass G lab W A).card : ℝ) + blocked.card <
          (catClass G lab W A).card := by linarith
      exact_mod_cast real
    obtain ⟨e,he,eUsed,free⟩ := exists_free_edge G _ Used X blocked hblocked natRoom
    refine ⟨Insert.insert e X,hX.insert hA (mem_catClass.mp he).1 (mem_catClass.mp he).2 free,?_⟩
    rw [disjoint_insert_left]
    exact ⟨eUsed,dis⟩

/-- "Next choose the entries meeting `W`. Each names a different vertex of
`W`. Only previously occupied vertices outside `W` can cause a conflict.
There are at most `2(|W|+4)` of them, and each excludes at most `r` edges to
the named vertex. The required category has more than `3(|W|+4)r` unused
edges" (lines 2389–2395). -/
private theorem realize_at_W [Fintype E] {G : Multigraph V E} {lab : V → L} {W : Finset V}
    {D r : ℕ} {θ δ : ℝ} (hr : G.MultiplicityLE r) (hθ : 0 < θ) (Used : Finset E)
    (T T_f : Finset (Cat V L))
    (hnames : ∀ w j j', Sum.inl (w,j) ∈ T → Sum.inl (w,j') ∈ T → j = j')
    (hcard : T.card ≤ W.card + 4) (hlarge : ∀ A ∈ T, ¬ SmallCat G lab W D r θ δ A)
    (hroom : ∀ A ∈ T, ((Used ∩ catClass G lab W A).card : ℝ) +
      θ * (catClass G lab W A).card < (catClass G lab W A).card)
    (hTf : T_f ⊆ T) (hTfr : ∀ A ∈ T_f, ∃ s, A = Sum.inr s) (X₀ : Finset E)
    (hX₀ : Realizes G lab W X₀ T_f) (dis₀ : Disjoint X₀ Used) (T₂ : Finset (Cat V L)) :
    T₂ ⊆ T → (∀ A ∈ T₂, ∃ z, A = Sum.inl z) →
    ∃ X, Realizes G lab W X (T_f ∪ T₂) ∧ Disjoint X Used := by
  induction T₂ using Finset.induction_on with
  | empty =>
    intro _ _
    rw [union_empty]
    exact ⟨X₀,hX₀,dis₀⟩
  | insert A T₂ hA ih =>
    intro sub allInl
    obtain ⟨X,hX,dis⟩ := ih ((subset_insert A T₂).trans sub)
      fun B hB => allInl B (mem_insert_of_mem hB)
    obtain ⟨⟨w,j⟩,hz⟩ := allInl A (mem_insert_self A T₂)
    have AT : A ∈ T := sub (mem_insert_self A T₂)
    have Anot : A ∉ T_f ∪ T₂ := by
      intro h
      rcases mem_union.mp h with h | h
      · obtain ⟨s,hs⟩ := hTfr A h
        rw [hz] at hs
        cases hs
      · exact hA h
    have cardX : X.card ≤ W.card + 4 := by
      rw [hX.card_eq]
      exact (card_le_card (union_subset hTf ((subset_insert A T₂).trans sub))).trans hcard
    have wfree : ∀ f ∈ X, G.Incident w f → w ∈ W → False := by
      intro f hf iwf wW
      have catf : category G lab W f = Sum.inl (w,lab (otherEnd G f w)) :=
        (category_eq_inl_iff (hX.cat f hf)).mpr ⟨iwf,wW,rfl⟩
      have mem := hX.mem_record hf
      rw [catf] at mem
      rcases mem_union.mp mem with h | h
      · obtain ⟨s,hs⟩ := hTfr _ h
        cases hs
      · have eqj := hnames w _ _ (sub (mem_insert_of_mem h)) (hz ▸ AT)
        rw [eqj,← hz] at h
        exact hA h
    obtain ⟨blocked,hb⟩ : ∃ blocked : Finset E,
        blocked = (occupied G X).biUnion fun v => G.parallelEdges w v := ⟨_,rfl⟩
    have hblocked : ∀ e ∈ catClass G lab W A,
        (∃ f ∈ X, ∃ v, G.Incident v e ∧ G.Incident v f) → e ∈ blocked := by
      rintro e he ⟨f,hf,v,ive,ivf⟩
      obtain ⟨hc,hcat⟩ := mem_catClass.mp he
      rw [hz] at hcat
      obtain ⟨iwe,wW,_⟩ := (category_eq_inl_iff hc).mp hcat
      rcases eq_or_eq_otherEnd G iwe ive with eq | eq
      · rw [eq] at ivf
        exact (wfree f hf ivf wW).elim
      · rw [hb]
        refine mem_biUnion.mpr ⟨v,mem_occupied.mpr ⟨f,hf,ivf⟩,?_⟩
        simp only [Multigraph.parallelEdges,mem_filter,mem_univ,true_and]
        rw [eq]
        exact ends_eq_of_incident G iwe
    have cardB : (blocked.card : ℝ) ≤ 2 * (W.card + 4) * r := by
      have h1 : blocked.card ≤ (occupied G X).card * r := by
        rw [hb]
        calc ((occupied G X).biUnion fun v => G.parallelEdges w v).card
            ≤ ∑ v ∈ occupied G X, (G.parallelEdges w v).card := card_biUnion_le
          _ ≤ (occupied G X).card • r := sum_le_card_nsmul _ _ _ fun v _ => hr w v
          _ = (occupied G X).card * r := smul_eq_mul _ _
      have h2 := card_occupied_le G X
      have h3 : blocked.card ≤ 2 * (W.card + 4) * r :=
        h1.trans (Nat.mul_le_mul_right r (by omega))
      exact_mod_cast h3
    have ns : ¬ SmallCat G lab W D r θ δ A := hlarge A AT
    rw [hz] at ns
    have ns' : ¬ ((catClass G lab W (Sum.inl (w,j))).card : ℝ) ≤ 3 * (W.card + 4) * r / θ := ns
    have big := not_le.mp ns'
    rw [div_lt_iff₀ hθ,← hz] at big
    have roomA := hroom A AT
    have natRoom : (Used ∩ catClass G lab W A).card + blocked.card <
        (catClass G lab W A).card := by
      have rn : (0 : ℝ) ≤ (W.card + 4) * r := by positivity
      have real : ((Used ∩ catClass G lab W A).card : ℝ) + blocked.card <
          (catClass G lab W A).card := by linarith
      exact_mod_cast real
    obtain ⟨e,he,eUsed,free⟩ := exists_free_edge G _ Used X blocked hblocked natRoom
    refine ⟨Insert.insert e X,?_,?_⟩
    · rw [union_insert]
      exact hX.insert Anot (mem_catClass.mp he).1 (mem_catClass.mp he).2 free
    · rw [disjoint_insert_left]
      exact ⟨eUsed,dis⟩

/-- The realization of one record by a matching of unused edges (lines
2377–2397). The record `T` names each vertex of `W` at most once and has at
most four forest entries and at most `|W|+4` entries in all; none of its
categories is small; and each of its categories has more than a `θ` fraction
of its edges outside the set `Used` of the edges chosen for the earlier
colors. -/
theorem exists_realization_one [Fintype E] {G : Multigraph V E} {lab : V → L} {W : Finset V}
    {D r : ℕ} {θ δ : ℝ} (hr : G.MultiplicityLE r) (hθ : 0 < θ) (hδ : 0 ≤ δ)
    (hdeg : ∀ v ∉ W, (crossingDegree G lab v : ℝ) ≤ δ * D) (T : Finset (Cat V L))
    (hnames : ∀ w j j', Sum.inl (w,j) ∈ T → Sum.inl (w,j') ∈ T → j = j')
    (hforest : (T.filter fun A => ∃ s, A = Sum.inr s).card ≤ 4)
    (hcard : T.card ≤ W.card + 4) (hlarge : ∀ A ∈ T, ¬ SmallCat G lab W D r θ δ A)
    (Used : Finset E)
    (hroom : ∀ A ∈ T, ((Used ∩ catClass G lab W A).card : ℝ) +
      θ * (catClass G lab W A).card < (catClass G lab W A).card) :
    ∃ X, Realizes G lab W X T ∧ Disjoint X Used := by
  obtain ⟨X₀,hX₀,dis₀⟩ := realize_forest hθ hδ hdeg Used
    (T.filter fun A => ∃ s, A = Sum.inr s) (fun A hA => (mem_filter.mp hA).2) hforest
    (fun A hA => hlarge A (mem_filter.mp hA).1) (fun A hA => hroom A (mem_filter.mp hA).1)
  obtain ⟨X,hX,dis⟩ := realize_at_W hr hθ Used T _ hnames hcard hlarge hroom
    (filter_subset _ _) (fun A hA => (mem_filter.mp hA).2) X₀ hX₀ dis₀
    (T.filter fun A => ∃ z, A = Sum.inl z) (filter_subset _ _)
    (fun A hA => (mem_filter.mp hA).2)
  have all : (T.filter fun A => ∃ s, A = Sum.inr s) ∪ (T.filter fun A => ∃ z, A = Sum.inl z) =
      T := by
    ext A
    rw [mem_union,mem_filter,mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases A with z | s
      · exact Or.inr ⟨h,z,rfl⟩
      · exact Or.inl ⟨h,s,rfl⟩
  rw [all] at hX
  exact ⟨X,hX,dis⟩

/-- The realization of all assigned colors (lines 2377–2397). Each color `c`
of the set `C` is assigned a record `rec c`. If the records are as in
`exists_realization_one` and all records together request at most
`(1-θ)|A|` edges of each category `A`, then the colors can be given
pairwise disjoint matchings that realize their records. -/
theorem exists_realization [Fintype E] {G : Multigraph V E} {lab : V → L} {W : Finset V}
    {D r : ℕ} {θ δ : ℝ} (hr : G.MultiplicityLE r) (hθ : 0 < θ) (hδ : 0 ≤ δ)
    (hdeg : ∀ v ∉ W, (crossingDegree G lab v : ℝ) ≤ δ * D) (C : Finset κ)
    (rec : κ → Finset (Cat V L))
    (hnames : ∀ c ∈ C, ∀ w j j', Sum.inl (w,j) ∈ rec c → Sum.inl (w,j') ∈ rec c → j = j')
    (hforest : ∀ c ∈ C, ((rec c).filter fun A => ∃ s, A = Sum.inr s).card ≤ 4)
    (hcard : ∀ c ∈ C, (rec c).card ≤ W.card + 4)
    (hlarge : ∀ c ∈ C, ∀ A ∈ rec c, ¬ SmallCat G lab W D r θ δ A)
    (hdemand : ∀ c ∈ C, ∀ A ∈ rec c, ((C.filter fun c' => A ∈ rec c').card : ℝ) ≤
      (1 - θ) * (catClass G lab W A).card) :
    ∃ cls : κ → Finset E, (∀ c ∈ C, Realizes G lab W (cls c) (rec c)) ∧
      ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint (cls c) (cls c') := by
  suffices step : ∀ S : Finset κ, S ⊆ C → ∃ cls : κ → Finset E,
      (∀ c ∈ S, Realizes G lab W (cls c) (rec c)) ∧
      ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → Disjoint (cls c) (cls c') from step C Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ => ∅,fun _ h => absurd h (notMem_empty _),fun _ h => absurd h (notMem_empty _)⟩
  | insert c S hc ih =>
    intro sub
    obtain ⟨cls,real,dis⟩ := ih ((subset_insert c S).trans sub)
    have cC : c ∈ C := sub (mem_insert_self c S)
    obtain ⟨Used,hU⟩ : ∃ Used : Finset E, Used = S.biUnion cls := ⟨_,rfl⟩
    have usedCount : ∀ A, (Used ∩ catClass G lab W A).card ≤
        (S.filter fun c' => A ∈ rec c').card := by
      intro A
      have sub' : Used ∩ catClass G lab W A ⊆ (S.filter fun c' => A ∈ rec c').biUnion
          fun c' => cls c' ∩ catClass G lab W A := by
        intro e he
        obtain ⟨hu,hcl⟩ := mem_inter.mp he
        rw [hU] at hu
        obtain ⟨c',hc',hec⟩ := mem_biUnion.mp hu
        have inRec : A ∈ rec c' := by
          have mem := (real c' hc').mem_record hec
          rw [(mem_catClass.mp hcl).2] at mem
          exact mem
        exact mem_biUnion.mpr ⟨c',mem_filter.mpr ⟨hc',inRec⟩,mem_inter.mpr ⟨hec,hcl⟩⟩
      calc (Used ∩ catClass G lab W A).card
          ≤ ((S.filter fun c' => A ∈ rec c').biUnion
              fun c' => cls c' ∩ catClass G lab W A).card := card_le_card sub'
        _ ≤ ∑ c' ∈ S.filter (fun c' => A ∈ rec c'), (cls c' ∩ catClass G lab W A).card :=
            card_biUnion_le
        _ ≤ (S.filter fun c' => A ∈ rec c').card • 1 := by
            apply sum_le_card_nsmul
            intro c' hc'
            apply card_le_one.mpr
            intro e he f hf
            have he' := mem_inter.mp he
            have hf' := mem_inter.mp hf
            exact (real c' (mem_filter.mp hc').1).inj (mem_coe.mpr he'.1) (mem_coe.mpr hf'.1)
              ((mem_catClass.mp he'.2).2.trans (mem_catClass.mp hf'.2).2.symm)
        _ = (S.filter fun c' => A ∈ rec c').card := by rw [smul_eq_mul,Nat.mul_one]
    have room : ∀ A ∈ rec c, ((Used ∩ catClass G lab W A).card : ℝ) +
        θ * (catClass G lab W A).card < (catClass G lab W A).card := by
      intro A hA
      have d := hdemand c cC A hA
      have more : (S.filter fun c' => A ∈ rec c').card + 1 ≤
          (C.filter fun c' => A ∈ rec c').card := by
        have subC : Insert.insert c (S.filter fun c' => A ∈ rec c') ⊆
            C.filter fun c' => A ∈ rec c' := by
          intro x hx
          rcases mem_insert.mp hx with eq | hx
          · rw [eq]
            exact mem_filter.mpr ⟨cC,hA⟩
          · exact mem_filter.mpr ⟨sub (mem_insert_of_mem (mem_filter.mp hx).1),
              (mem_filter.mp hx).2⟩
        have le := card_le_card subC
        rw [card_insert_of_notMem fun h => hc (mem_filter.mp h).1] at le
        exact le
      have u := usedCount A
      have r1 : ((Used ∩ catClass G lab W A).card : ℝ) + 1 ≤
          ((C.filter fun c' => A ∈ rec c').card : ℝ) := by
        exact_mod_cast (by omega : (Used ∩ catClass G lab W A).card + 1 ≤
          (C.filter fun c' => A ∈ rec c').card)
      linarith
    obtain ⟨X,hX,disX⟩ := exists_realization_one hr hθ hδ hdeg (rec c) (hnames c cC)
      (hforest c cC) (hcard c cC) (hlarge c cC) Used room
    have neOf : ∀ x ∈ S, x ≠ c := by
      intro x hx eq
      rw [eq] at hx
      exact hc hx
    refine ⟨Function.update cls c X,?_,?_⟩
    · intro c' hc'
      rcases mem_insert.mp hc' with eq | hc'
      · rw [eq,Function.update_self]
        exact hX
      · rw [Function.update_of_ne (neOf c' hc')]
        exact real c' hc'
    · intro a ha b hb ne
      rcases mem_insert.mp ha with eqa | ha <;> rcases mem_insert.mp hb with eqb | hb
      · exact (ne (eqa.trans eqb.symm)).elim
      · rw [eqa,Function.update_self,Function.update_of_ne (neOf b hb)]
        exact disX.mono_right (by rw [hU]; exact subset_biUnion_of_mem cls hb)
      · rw [eqb,Function.update_self,Function.update_of_ne (neOf a ha)]
        exact (disX.mono_right (by rw [hU]; exact subset_biUnion_of_mem cls ha)).symm
      · rw [Function.update_of_ne (neOf a ha),Function.update_of_ne (neOf b hb)]
        exact dis a ha b hb ne

end Overfull.V64.Crossings
