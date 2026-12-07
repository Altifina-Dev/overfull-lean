import Overfull.V64SwitchDetach

/-! The detached graph `J*` of the proof of Theorem 4.1 (TeX lines 2042–2080).
Here `G` is the given multigraph, `part : V → Option (Fin k)` is the partition
`U, V_1, …, V_k`, and `J = G.boundaryGraph part`. The graph `J*` is the
detachment of the large links of `J`. The file proves the degree count for
`J`, the properties of the restriction of a perfect matching of `G` to `J`
and to `J*`, the properties of `J*` used by the parity correction, and the
form of the matching distribution on `J*`. -/

set_option autoImplicit false

namespace Overfull.V64

open Finset
open scoped Classical

namespace Multigraph

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E) {k : ℕ}
  (part : V → Option (Fin k))

omit [Fintype V] in
theorem mem_boundaryCopies {e : E} : e ∈ G.boundaryCopies part ↔
    ¬ ∃ i, part (G.ends e).1 = some i ∧ part (G.ends e).2 = some i := by
  rw [boundaryCopies,mem_filter]
  exact and_iff_right (mem_univ _)

omit [Fintype V] in
/-- Every copy at an exceptional vertex is a copy of the boundary graph. -/
theorem mem_boundaryCopies_of_exceptional {u : V} (hu : part u = none) {e : E}
    (inc : G.Incident u e) : e ∈ G.boundaryCopies part := by
  rw [mem_boundaryCopies]
  rintro ⟨i,h1,h2⟩
  rcases inc with eq | eq
  · rw [eq,h1] at hu
    exact Option.some_ne_none i hu
  · rw [eq,h2] at hu
    exact Option.some_ne_none i hu

omit [Fintype V] in
theorem boundaryGraph_degree (v : V) : (G.boundaryGraph part).degree v =
    ((G.boundaryCopies part).filter (G.Incident v)).card := by
  change ((G.boundaryGraph part).incidentEdges v).card = _
  apply card_bij (fun (e : ↥(G.boundaryCopies part)) _ => e.val)
  · intro e he
    exact mem_filter.mpr ⟨e.property,(G.boundaryGraph part).mem_incidentEdges.mp he⟩
  · intro e _ e' _ h
    exact Subtype.ext h
  · intro e he
    exact ⟨⟨e,(mem_filter.mp he).1⟩,
      (G.boundaryGraph part).mem_incidentEdges.mpr (mem_filter.mp he).2,rfl⟩

omit [Fintype V] in
theorem boundaryGraph_degree_le (v : V) : (G.boundaryGraph part).degree v ≤ G.degree v := by
  rw [G.boundaryGraph_degree part]
  apply card_le_card
  intro e he
  exact G.mem_incidentEdges.mpr (mem_filter.mp he).2

omit [Fintype V] in
/-- An exceptional vertex has the same degree in `J` as in `G`. -/
theorem boundaryGraph_degree_exceptional {u : V} (hu : part u = none) :
    (G.boundaryGraph part).degree u = G.degree u := by
  rw [G.boundaryGraph_degree part]
  change _ = (G.incidentEdges u).card
  congr 1
  ext e
  rw [mem_filter,mem_incidentEdges]
  exact and_iff_right_of_imp fun inc => G.mem_boundaryCopies_of_exceptional part hu inc

omit [Fintype V] in
/-- The boundary graph has multiplicity at most that of `G`. -/
theorem boundaryGraph_multiplicityLE {r : ℕ} (mult : G.MultiplicityLE r) :
    (G.boundaryGraph part).MultiplicityLE r := by
  intro u v
  refine le_trans ?_ (mult u v)
  apply card_le_card_of_injOn (fun e : ↥(G.boundaryCopies part) => e.val)
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
  · exact Subtype.val_injective.injOn

/-- No copy of the boundary graph lies inside one core. -/
theorem boundaryGraph_inducedEdgeCount (i : Fin k) :
    (G.boundaryGraph part).inducedEdgeCount (univ.filter fun v => part v = some i) = 0 := by
  unfold inducedEdgeCount
  rw [card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  have h := (G.boundaryGraph part).mem_inducedEdges.mp he
  exact (G.mem_boundaryCopies part).mp e.property
    ⟨i,(mem_filter.mp h.1).2,(mem_filter.mp h.2).2⟩

/-- The copies that leave a core are the same in `J` and in `G`. -/
theorem boundaryGraph_boundaryEdges_card (i : Fin k) :
    ((G.boundaryGraph part).boundaryEdges (univ.filter fun v => part v = some i)).card =
      (G.boundaryEdges (univ.filter fun v => part v = some i)).card := by
  apply card_bij (fun (e : ↥(G.boundaryCopies part)) _ => e.val)
  · intro e he
    have cross := ((G.boundaryGraph part).crosses_iff_ends _ e).mp (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,(G.crosses_iff_ends _ e.val).mpr cross⟩
  · intro e _ e' _ h
    exact Subtype.ext h
  · intro e he
    have cross := (G.crosses_iff_ends _ e).mp (mem_filter.mp he).2
    have mem : e ∈ G.boundaryCopies part := by
      rw [mem_boundaryCopies]
      rintro ⟨j,h1,h2⟩
      rcases cross.1 with c | c
      · have ji : j = i := Option.some.inj (h1.symm.trans (mem_filter.mp c).2)
        rw [ji] at h2
        exact cross.2 ⟨c,mem_filter.mpr ⟨mem_univ _,h2⟩⟩
      · have ji : j = i := Option.some.inj (h2.symm.trans (mem_filter.mp c).2)
        rw [ji] at h1
        exact cross.2 ⟨mem_filter.mpr ⟨mem_univ _,h1⟩,c⟩
    exact ⟨⟨e,mem⟩,mem_filter.mpr ⟨mem_univ _,
      ((G.boundaryGraph part).crosses_iff_ends _ ⟨e,mem⟩).mpr cross⟩,rfl⟩

/-- "The same degree count gives `∑_{v ∈ V_i} d_J(v) = Δ|V_i| - 2e_G(V_i)`,
because precisely the edges internal to `V_i` were deleted from `G`, each
removing two incidences in that set" (TeX lines 2053–2059). -/
theorem sum_boundaryGraph_degree {D : ℕ} (reg : G.Regular D) (i : Fin k) :
    ∑ v ∈ univ.filter (fun v => part v = some i), (G.boundaryGraph part).degree v +
      2 * G.inducedEdgeCount (univ.filter fun v => part v = some i) =
        D * (univ.filter fun v => part v = some i).card := by
  have hG := G.sum_degree_shore (univ.filter fun v => part v = some i)
  have hJ := (G.boundaryGraph part).sum_degree_shore (univ.filter fun v => part v = some i)
  rw [G.boundaryGraph_inducedEdgeCount part i,G.boundaryGraph_boundaryEdges_card part i] at hJ
  rw [sum_congr rfl (fun v _ => reg v),sum_const,smul_eq_mul] at hG
  rw [hJ,Nat.mul_comm D]
  omega

/-- "`∑_{v ∈ V_i} d_J(v) ≡ Δ|V_i| (mod 2)`" (TeX lines 2054–2057). -/
theorem sum_boundaryGraph_degree_mod_two {D : ℕ} (reg : G.Regular D) (i : Fin k) :
    (∑ v ∈ univ.filter (fun v => part v = some i), (G.boundaryGraph part).degree v) % 2 =
      (D * (univ.filter fun v => part v = some i).card) % 2 := by
  have h := G.sum_boundaryGraph_degree part reg i
  omega

/-- The restriction of a set of copies of `G` to the boundary graph:
"restrict the sampled matching to `J`" (TeX lines 2049–2050). -/
noncomputable def restrictToBoundary (M : Finset E) : Finset ↥(G.boundaryCopies part) :=
  univ.filter fun e => e.val ∈ M

omit [Fintype V] in
theorem mem_restrictToBoundary {M : Finset E} {e : ↥(G.boundaryCopies part)} :
    e ∈ G.restrictToBoundary part M ↔ e.val ∈ M := by
  rw [restrictToBoundary,mem_filter]
  exact and_iff_right (mem_univ _)

omit [Fintype V] in
/-- "Each sampled perfect matching of `G` restricts to a matching in `J`"
(TeX lines 2074–2075). -/
theorem restrict_isMatching {M : Finset E} (h : G.IsMatching M) :
    (G.boundaryGraph part).IsMatching (G.restrictToBoundary part M) := by
  intro v e f he hf ie incf
  exact Subtype.ext (h ((G.mem_restrictToBoundary part).mp he)
    ((G.mem_restrictToBoundary part).mp hf) ie incf)

omit [Fintype V] in
/-- "The restriction therefore covers `U`" (TeX line 2051). -/
theorem restrict_covers_exceptional {M : Finset E} (h : G.IsPerfectMatching M) {u : V}
    (hu : part u = none) :
    ∃ e ∈ G.restrictToBoundary part M, (G.boundaryGraph part).Incident u e := by
  obtain ⟨e,he,inc⟩ := h.2 u
  exact ⟨⟨e,G.mem_boundaryCopies_of_exceptional part hu inc⟩,
    (G.mem_restrictToBoundary part).mpr he,inc⟩

/-- "Deleting an internal edge removes two incidences from the set `V_i`
containing it. The restriction therefore ... has coverage parity `|V_i|` at
label `i`" (TeX lines 2050–2052). -/
theorem restrict_card_covered {M : Finset E} (h : G.IsPerfectMatching M) (i : Fin k) :
    (univ.filter fun v => part v = some i ∧
      ∃ e ∈ G.restrictToBoundary part M, (G.boundaryGraph part).Incident v e).card % 2 =
    (univ.filter fun v => part v = some i).card % 2 := by
  obtain ⟨I,hI⟩ : ∃ I : Finset E, I = M.filter fun e =>
      part (G.ends e).1 = some i ∧ part (G.ends e).2 = some i := ⟨_,rfl⟩
  have memI (e : E) : e ∈ I ↔
      e ∈ M ∧ part (G.ends e).1 = some i ∧ part (G.ends e).2 = some i := by
    rw [hI,mem_filter]
  have disj : ((I : Finset E) : Set E).PairwiseDisjoint G.endVertices := by
    intro e he f hf different
    apply Finset.disjoint_left.mpr
    intro v ve vf
    exact different (h.1 ((memI e).mp he).1 ((memI f).mp hf).1 (G.mem_endVertices.mp ve)
      (G.mem_endVertices.mp vf))
  have two : (I.biUnion G.endVertices).card = I.card * 2 := by
    rw [card_biUnion disj]
    simp [endVertices,G.loopless]
  have split : (univ.filter fun v => part v = some i) =
      (univ.filter fun v => part v = some i ∧
        ∃ e ∈ G.restrictToBoundary part M, (G.boundaryGraph part).Incident v e) ∪
      I.biUnion G.endVertices := by
    ext v
    rw [mem_union,mem_filter,mem_filter,mem_biUnion]
    constructor
    · rintro ⟨_,pv⟩
      obtain ⟨e,he,inc⟩ := h.2 v
      by_cases internal : ∃ j, part (G.ends e).1 = some j ∧ part (G.ends e).2 = some j
      · right
        obtain ⟨j,h1,h2⟩ := internal
        have ji : j = i := by
          rcases inc with eq | eq
          · rw [eq] at pv
            exact Option.some.inj (h1.symm.trans pv)
          · rw [eq] at pv
            exact Option.some.inj (h2.symm.trans pv)
        rw [ji] at h1 h2
        exact ⟨e,(memI e).mpr ⟨he,h1,h2⟩,G.mem_endVertices.mpr inc⟩
      · left
        exact ⟨mem_univ _,pv,⟨e,(G.mem_boundaryCopies part).mpr internal⟩,
          (G.mem_restrictToBoundary part).mpr he,inc⟩
    · rintro (⟨_,pv,_⟩ | ⟨e,he,ve⟩)
      · exact ⟨mem_univ _,pv⟩
      · obtain ⟨_,h1,h2⟩ := (memI e).mp he
        rcases G.mem_endVertices.mp ve with eq | eq
        · rw [eq]
          exact ⟨mem_univ _,h1⟩
        · rw [eq]
          exact ⟨mem_univ _,h2⟩
  have apart : Disjoint (univ.filter fun v => part v = some i ∧
      ∃ e ∈ G.restrictToBoundary part M, (G.boundaryGraph part).Incident v e)
      (I.biUnion G.endVertices) := by
    rw [disjoint_left]
    intro v hv hn
    obtain ⟨_,_,e,he,inc⟩ := mem_filter.mp hv
    obtain ⟨f,hf,vf⟩ := mem_biUnion.mp hn
    obtain ⟨fM,h1,h2⟩ := (memI f).mp hf
    have eq : e.val = f := h.1 ((G.mem_restrictToBoundary part).mp he) fM inc
      (G.mem_endVertices.mp vf)
    rw [← eq] at h1 h2
    exact (G.mem_boundaryCopies part).mp e.property ⟨i,h1,h2⟩
  have sizes := congrArg card split
  rw [card_union_of_disjoint apart,two] at sizes
  omega

section Detached

variable (a : ℝ) (D : ℕ)

/-- The detached graph `J*` (TeX line 2073): the detachment of the large
links of the boundary graph `J`. Its vertices are the vertices of `G` and one
private end for each copy of a large link, and its copies are those of `J`. -/
noncomputable abbrev detachedBoundary :
    Multigraph (V ⊕ ↥((G.boundaryGraph part).largeCopies part a D))
      ↥(G.boundaryCopies part) :=
  (G.boundaryGraph part).detached part a D

/-- The labels of `J*`: a vertex of `G` keeps its class, and a private end has
the label of its original recipient. The value `none` marks `U`. -/
noncomputable abbrev detachedBoundaryLabel :
    V ⊕ ↥((G.boundaryGraph part).largeCopies part a D) → Option (Fin k) :=
  (G.boundaryGraph part).detachedLabel part a D

/-- The original recipient of a private end of `J*`; a vertex of `G` is its own. -/
noncomputable abbrev boundaryRecipient :
    V ⊕ ↥((G.boundaryGraph part).largeCopies part a D) → V :=
  (G.boundaryGraph part).recipient part a D

omit [Fintype V] in
/-- "Its edges retain their labels from `J`" (TeX line 2074): every copy of
`J*` has the ends that it has in `J`, up to the replacement of an end by a
private end with that recipient. -/
theorem detachedBoundary_recipient_ends (e : ↥(G.boundaryCopies part)) :
    G.boundaryRecipient part a D ((G.detachedBoundary part a D).ends e).1 = (G.ends e.val).1 ∧
      G.boundaryRecipient part a D ((G.detachedBoundary part a D).ends e).2 =
        (G.ends e.val).2 :=
  (G.boundaryGraph part).recipient_detachmentEnds part a D e

omit [Fintype V] in
/-- The label of a vertex of `J*` is the class of its recipient. -/
theorem detachedBoundaryLabel_eq (w : V ⊕ ↥((G.boundaryGraph part).largeCopies part a D)) :
    G.detachedBoundaryLabel part a D w = part (G.boundaryRecipient part a D w) :=
  rfl

omit [Fintype V] in
/-- "A new degree-one vertex `x_e`" (TeX line 2068). -/
theorem detachedBoundary_degree_private (p : ↥((G.boundaryGraph part).largeCopies part a D)) :
    (G.detachedBoundary part a D).degree (Sum.inr p) = 1 :=
  (G.boundaryGraph part).detached_degree_inr part a D p

omit [Fintype V] in
/-- The degrees of the vertices of `G` do not grow in `J*`. -/
theorem detachedBoundary_degree_old_le (v : V) :
    (G.detachedBoundary part a D).degree (Sum.inl v) ≤ (G.boundaryGraph part).degree v :=
  (G.boundaryGraph part).detached_degree_inl_le part a D v

omit [Fintype V] in
/-- The links of `J*` at the vertices of `U` are the links `E_J(u,V_i)`. -/
theorem detachedBoundary_link {u : V} (hu : part u = none) (i : Fin k) :
    (G.detachedBoundary part a D).link (G.detachedBoundaryLabel part a D) (Sum.inl u) i =
      (G.boundaryGraph part).link part u i :=
  (G.boundaryGraph part).detached_link part a D hu i

variable {D}

omit [Fintype V] in
/-- "Every `u ∈ U` has degree `Δ`" in `J*` (TeX line 2091). -/
theorem detachedBoundary_degree_exceptional (reg : G.Regular D)
    {w : V ⊕ ↥((G.boundaryGraph part).largeCopies part a D)}
    (hw : G.detachedBoundaryLabel part a D w = none) :
    (G.detachedBoundary part a D).degree w = D := by
  obtain ⟨u,rfl,hu⟩ := ((G.boundaryGraph part).detachedLabel_eq_none part a D).mp hw
  rw [(G.boundaryGraph part).detached_degree_inl part a D hu,
    G.boundaryGraph_degree_exceptional part hu]
  exact reg u

omit [Fintype V] in
/-- The vertices of `J*` outside `U` have degree at most `aΔ`: the degrees of
the old vertices do not grow, and a private end has degree one. -/
theorem detachedBoundary_degree_le (one : 1 ≤ a * D)
    (lowJ : ∀ v, part v ≠ none → ((G.boundaryGraph part).degree v : ℝ) ≤ a * D)
    {w : V ⊕ ↥((G.boundaryGraph part).largeCopies part a D)}
    (hw : G.detachedBoundaryLabel part a D w ≠ none) :
    ((G.detachedBoundary part a D).degree w : ℝ) ≤ a * D := by
  cases w with
  | inl v =>
    have le : ((G.detachedBoundary part a D).degree (Sum.inl v) : ℝ) ≤
        (G.boundaryGraph part).degree v := by
      exact_mod_cast (G.boundaryGraph part).detached_degree_inl_le part a D v
    exact le.trans (lowJ v hw)
  | inr p =>
    have deg := (G.boundaryGraph part).detached_degree_inr part a D p
    have cast : ((G.detachedBoundary part a D).degree (Sum.inr p) : ℝ) = 1 := by
      exact_mod_cast deg
    rw [cast]
    exact one

/-- At each `u ∈ U` at most `41aΔ` copies of `J*` lie outside the large links
(TeX lines 2077–2080). -/
theorem detachedBoundary_outsideLarge {r : ℕ} (mult : G.MultiplicityLE r)
    (small : (r : ℝ) * (univ.filter fun v => part v = none).card ≤ a * D) (hk : k ≤ 5)
    (nonneg : 0 ≤ a * D) {w : V ⊕ ↥((G.boundaryGraph part).largeCopies part a D)}
    (hw : G.detachedBoundaryLabel part a D w = none) :
    (((G.detachedBoundary part a D).outsideLarge (G.detachedBoundaryLabel part a D) a D
      w).card : ℝ) ≤ 41 * a * D := by
  obtain ⟨u,rfl,hu⟩ := ((G.boundaryGraph part).detachedLabel_eq_none part a D).mp hw
  rw [(G.boundaryGraph part).detached_outsideLarge part a D hu a D]
  exact (G.boundaryGraph part).card_outsideLarge_le part
    (G.boundaryGraph_multiplicityLE part mult) small hk nonneg u

/-- At each `u ∈ U` at most `r|U| ≤ aΔ` copies of `J*` go to `U` (TeX lines
2078–2079 and 2167). -/
theorem detachedBoundary_exceptionalCopies {r : ℕ} (mult : G.MultiplicityLE r)
    (small : (r : ℝ) * (univ.filter fun v => part v = none).card ≤ a * D)
    {w : V ⊕ ↥((G.boundaryGraph part).largeCopies part a D)}
    (hw : G.detachedBoundaryLabel part a D w = none) :
    (((G.detachedBoundary part a D).exceptionalCopies (G.detachedBoundaryLabel part a D)
      w).card : ℝ) ≤ a * D := by
  obtain ⟨u,rfl,hu⟩ := ((G.boundaryGraph part).detachedLabel_eq_none part a D).mp hw
  rw [(G.boundaryGraph part).detached_exceptionalCopies part a D hu]
  have h := (G.boundaryGraph part).card_exceptionalCopies_le part
    (G.boundaryGraph_multiplicityLE part mult) u
  have cast : (((G.boundaryGraph part).exceptionalCopies part u).card : ℝ) ≤
      (r : ℝ) * (univ.filter fun v => part v = none).card := by exact_mod_cast h
  exact cast.trans small

/-- "Each sampled perfect matching of `G` restricts to a matching in `J`, hence
gives a matching in `J*` with the same incidences at the labels `i`" (TeX
lines 2074–2076): the restriction is a matching of `J*`, it covers `U`, and it
has coverage parity `|V_i|` at each label `i` (TeX lines 2049–2052). -/
theorem detachedBoundary_matching {M : Finset E} (h : G.IsPerfectMatching M) :
    (G.detachedBoundary part a D).IsMatching (G.restrictToBoundary part M) ∧
    (∀ u, part u = none → ∃ e ∈ G.restrictToBoundary part M,
      (G.detachedBoundary part a D).Incident (Sum.inl u) e) ∧
    ∀ i, (univ.filter fun w => G.detachedBoundaryLabel part a D w = some i ∧
        ∃ e ∈ G.restrictToBoundary part M, (G.detachedBoundary part a D).Incident w e).card % 2 =
      (univ.filter fun v => part v = some i).card % 2 := by
  have matching := G.restrict_isMatching part h.1
  refine ⟨(G.boundaryGraph part).detached_isMatching part a D matching,fun u hu => ?_,
    fun i => ?_⟩
  · exact ((G.boundaryGraph part).detached_covers_exceptional part a D hu).mpr
      (G.restrict_covers_exceptional part h hu)
  · exact (congrArg (fun n => n % 2)
      ((G.boundaryGraph part).detached_card_covered part a D matching i)).trans
        (G.restrict_card_covered part h i)

/-- The degree count of TeX lines 2053–2059 in `J*`: the sum of the degrees
in `J*` of the vertices with label `i` is the sum of the degrees in `J` of
the vertices of `V_i`, hence congruent to `Δ|V_i|` modulo two (this is the
form in which the count is used at TeX lines 2646–2648). -/
theorem detachedBoundary_sum_degree_mod_two (reg : G.Regular D) (i : Fin k) :
    (∑ w ∈ univ.filter (fun w => G.detachedBoundaryLabel part a D w = some i),
      (G.detachedBoundary part a D).degree w) % 2 =
        (D * (univ.filter fun v => part v = some i).card) % 2 := by
  have same := (G.boundaryGraph part).detached_sum_degree part a D i
  exact (congrArg (fun n => n % 2) same).trans
    (G.sum_boundaryGraph_degree_mod_two part reg i)

end Detached

end Multigraph

/-- The matching distribution on the detached graph (TeX lines 2042–2053 and
2074–2076). Edmonds' theorem gives a distribution on perfect matchings of `G`
in which every edge has probability `1/Δ`. Restricted to `J` and read in `J*`,
every sample is a matching that covers `U` and has coverage parity `|V_i|` at
each label `i`, and every copy of `J*` is retained with probability `1/Δ`. -/
theorem detached_matching_distribution (edmonds : EdmondsMatchingPolytopeTheorem)
    {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E) {k : ℕ}
    (part : V → Option (Fin k)) (a : ℝ) {D : ℕ} (hD : 0 < D) (reg : G.Regular D)
    (cuts : ∀ S : Finset V, Odd S.card → D ≤ (G.boundaryEdges S).card) :
    ∃ (ι : Type) (_ : Fintype ι) (M : ι → Finset ↥(G.boundaryCopies part)) (p : ι → ℝ),
      (∀ s, (G.detachedBoundary part a D).IsMatching (M s)) ∧
      (∀ s u, part u = none →
        ∃ e ∈ M s, (G.detachedBoundary part a D).Incident (Sum.inl u) e) ∧
      (∀ s i, (univ.filter fun w => G.detachedBoundaryLabel part a D w = some i ∧
          ∃ e ∈ M s, (G.detachedBoundary part a D).Incident w e).card % 2 =
        (univ.filter fun v => part v = some i).card % 2) ∧
      (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧
      ∀ e, ∑ s, (if e ∈ M s then p s else 0) = 1 / (D:ℝ) := by
  obtain ⟨ι,inst,M,p,perfect,nonneg,total,prob⟩ := matching_distribution edmonds G hD reg cuts
  refine ⟨ι,inst,fun s => G.restrictToBoundary part (M s),p,?_,?_,?_,nonneg,total,?_⟩
  · intro s
    exact (G.detachedBoundary_matching part a (perfect s)).1
  · intro s u hu
    exact (G.detachedBoundary_matching part a (perfect s)).2.1 u hu
  · intro s i
    exact (G.detachedBoundary_matching part a (perfect s)).2.2 i
  · intro e
    rw [← prob e.val]
    apply sum_congr rfl
    intro s _
    by_cases mem : e.val ∈ M s
    · rw [ite_eq_left mem,ite_eq_left ((G.mem_restrictToBoundary part).mpr mem)]
    · rw [ite_eq_right mem,
        ite_eq_right (fun h => mem ((G.mem_restrictToBoundary part).mp h))]

end Overfull.V64
