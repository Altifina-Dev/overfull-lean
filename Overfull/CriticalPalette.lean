import Overfull.Boundary
import Mathlib.Data.Fintype.EquivFin

/-! Extending an edge coloring across private leaves before restricting it
to the boundary, as in the proof of Theorem 2.2 on page 22. -/

namespace Overfull

open SimpleGraph Finset

variable {V C : Type*}

/-- An edge color evaluated at either orientation of an adjacency proof. -/
private structure PairColor (H : SimpleGraph V) (C : Type*) where
  paint : ∀ {x y}, H.Adj x y → C
  symmetric : ∀ {x y} (h : H.Adj x y), paint h = paint h.symm
  inject : ∀ {x y z} (h : H.Adj x y) (g : H.Adj x z), paint h = paint g → y = z

private def pairOfColoring {H : SimpleGraph V} (f : H.lineGraph.Coloring C) : PairColor H C where
  paint {x y} h := f ⟨s(x, y), h⟩
  symmetric {x y} h := congrArg f (Subtype.ext (Sym2.eq_swap : s(x, y) = s(y, x)))
  inject {x y z} h g same := by
    by_contra hn
    have ne : (⟨s(x, y), h⟩ : H.edgeSet) ≠ ⟨s(x, z), g⟩ := by
      intro he
      have he' := congrArg (fun a : H.edgeSet => a.val) he
      simp [g.ne, hn] at he'
    exact f.valid (lineGraph_adj_iff_exists.mpr ⟨ne, x, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩) same

private noncomputable def pairEdge {H : SimpleGraph V} (p : PairColor H C) (e : H.edgeSet) : C :=
  p.paint (x := e.val.out.1) (y := e.val.out.2) (by
    apply (H.mem_edgeSet).mp
    rw [Sym2.mk, e.val.out_eq]
    exact e.property)

private theorem pairEdge_mk {H : SimpleGraph V} (p : PairColor H C) {x y : V} (h : H.Adj x y) :
    pairEdge p ⟨s(x,y),h⟩ = p.paint h := by
  let e : H.edgeSet := ⟨s(x,y), h⟩
  have hmk : s(e.val.out.1, e.val.out.2) = s(x,y) := e.val.out_eq
  have hpair : e.val.out = (x,y) ∨ e.val.out = (y,x) := Sym2.mk_eq_mk_iff.mp hmk
  change @PairColor.paint _ _ _ p e.val.out.1 e.val.out.2 _ = _
  rcases hpair with hp | hp
  · simp only [hp]
  · simpa only [hp] using (p.symmetric h).symm

private noncomputable def pairColoring {H : SimpleGraph V} (p : PairColor H C) :
    H.lineGraph.Coloring C := SimpleGraph.Coloring.mk (pairEdge p) (by
  rintro ⟨e, he⟩ ⟨e', he'⟩ adj same
  obtain ⟨hne, x, hx, hx'⟩ := lineGraph_adj_iff_exists.mp adj
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hx'
  have hcol : p.paint (x := x) (y := y) he = p.paint (x := x) (y := z) he' :=
    (pairEdge_mk p he).symm.trans (same.trans (pairEdge_mk p he'))
  have hYZ : y = z := p.inject he he' hcol
  subst z
  exact hne rfl)

private def oldAt {H : SimpleGraph V} (p : PairColor H C) (v : V) : H.neighborSet v ↪ C :=
  ⟨fun w => p.paint w.property, fun x y h => Subtype.ext (p.inject x.property y.property h)⟩

private theorem slots_avoiding {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    {d : ℕ} (p : PairColor H (Fin d)) (a : V → ℕ) (bound : ∀ u, H.degree u + a u ≤ d) :
    ∃ label : ∀ v, Fin (a v) ↪ Fin d, ∀ v i, label v i ∉ Set.range (oldAt p v) := by
  classical
  have pick (v : V) : ∃ label : Fin (a v) ↪ Fin d, ∀ i, label i ∉ Set.range (oldAt p v) := by
    let used := univ.map (oldAt p v)
    have hsize : a v ≤ usedᶜ.card := by
      have hs : used.card = H.degree v := by simp [used, H.card_neighborSet_eq_degree]
      rw [Finset.card_compl, Fintype.card_fin, hs]
      have := bound v
      omega
    let vacant : Type := ↥(usedᶜ)
    have hle : a v ≤ Fintype.card vacant := by simpa only [vacant, Fintype.card_coe] using hsize
    let chooseSlot : Fin (a v) ↪ Fin (Fintype.card vacant) :=
      ⟨fun i => i.castLE hle, fun _ _ h => Fin.ext (congrArg (@Fin.val (Fintype.card vacant)) h)⟩
    let take := chooseSlot.trans (Fintype.equivFin vacant).symm.toEmbedding
    refine ⟨take.trans (Function.Embedding.subtype _), ?_⟩
    intro i hi
    obtain ⟨w, hw⟩ := hi
    have hfree := Finset.mem_compl.mp (take i).property
    apply hfree
    change (oldAt p v) w = (take i).val at hw
    rw [← hw]
    exact Finset.mem_map_of_mem (oldAt p v) (Finset.mem_univ w)
  choose label hl using pick
  exact ⟨label, hl⟩

private def extendPair {H : SimpleGraph V} (p : PairColor H C) (a : V → ℕ)
    (label : ∀ v, Fin (a v) ↪ C) (fresh : ∀ v i, label v i ∉ Set.range (oldAt p v)) :
    PairColor (attachPrivateLeaves H a) C where
  paint {x y} h := by
    cases x with
    | inl u =>
      cases y with
      | inl v => exact p.paint h
      | inr l => exact label l.1 l.2
    | inr l =>
      cases y with
      | inl v => exact label l.1 l.2
      | inr t => exact False.elim h
  symmetric {x y} h := by
    cases x <;> cases y
    · exact p.symmetric h
    · rfl
    · rfl
    · exact False.elim h
  inject {x y z} h g same := by
    rcases x with u | ⟨u,i⟩
    · rcases y with v | ⟨v,j⟩ <;> rcases z with w | ⟨w,k⟩
      · exact congrArg Sum.inl (p.inject h g same)
      · change u = w at g
        subst w
        exact False.elim (fresh u k ⟨⟨v,h⟩, same⟩)
      · change u = v at h
        subst v
        exact False.elim (fresh u j ⟨⟨w,g⟩, same.symm⟩)
      · change u = v at h
        change u = w at g
        subst v
        subst w
        have hjk : j = k := (label u).injective same
        subst k
        rfl
    · rcases y with v | t <;> rcases z with w | s
      · change v = u at h
        change w = u at g
        exact congrArg Sum.inl (h.trans g.symm)
      · exact False.elim g
      · exact False.elim h
      · exact False.elim h

/-- Enough unused colors at each original endpoint suffice to extend a
given proper coloring, keeping every old edge's assigned color. -/
theorem extend_coloring_private_leaves {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    {d : ℕ} (f : H.lineGraph.Coloring (Fin d)) (a : V → ℕ)
    (bound : ∀ v, H.degree v + a v ≤ d) :
    ∃ F : (attachPrivateLeaves H a).lineGraph.Coloring (Fin d),
      ∀ (x y : V) (h : H.Adj x y),
        F ⟨s(Sum.inl x, Sum.inl y), h⟩ = f ⟨s(x,y), h⟩ := by
  obtain ⟨label, hf⟩ := slots_avoiding (pairOfColoring f) a bound
  let p := extendPair (pairOfColoring f) a label hf
  exact ⟨pairColoring p, fun x y h => pairEdge_mk p (x := .inl x) (y := .inl y) h⟩

/-- Colors absent at a vertex in an actual line-graph coloring. -/
noncomputable def missingAt {H : SimpleGraph V} {d : ℕ} (f : H.lineGraph.Coloring (Fin d))
    (v : V) : Finset (Fin d) := by
  classical
  exact univ.filter (fun c => c ∉ Set.range (incidentColor H f v))

private theorem mem_missingAt {H : SimpleGraph V} {d : ℕ} (f : H.lineGraph.Coloring (Fin d))
    {v : V} {c : Fin d} : c ∈ missingAt f v ↔ c ∉ Set.range (incidentColor H f v) := by
  classical
  simp [missingAt]

theorem card_missingAt {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj] {d : ℕ}
    (f : H.lineGraph.Coloring (Fin d)) (v : V) : (missingAt f v).card = d - H.degree v := by
  classical
  let used := univ.map (⟨incidentColor H f v, incidentColor_injective H f v⟩ : H.incidenceSet v ↪ Fin d)
  have hset : missingAt f v = usedᶜ := by ext c; simp [missingAt, used, Set.mem_range]
  rw [hset, Finset.card_compl, Fintype.card_fin]
  simp [used, H.card_incidenceSet_eq_degree]

private theorem deleteDegree {H : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel H.Adj]
    {x y : V} (hxy : H.Adj x y) (v : V) :
    (H.deleteEdges {s(x,y)}).degree v + (if v = x ∨ v = y then 1 else 0) = H.degree v := by
  classical
  by_cases hx : v = x
  · subst v
    have hset : (H.deleteEdges {s(x,y)}).neighborFinset x = (H.neighborFinset x).erase y := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      simp [SimpleGraph.deleteEdges_adj, hxy.ne, and_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_erase_of_mem
      ((H.mem_neighborFinset x y).mpr hxy), H.card_neighborFinset_eq_degree]
    have hpos := hxy.degree_pos_left
    simp
    omega
  · by_cases hy : v = y
    · subst v
      have hset : (H.deleteEdges {s(x,y)}).neighborFinset y = (H.neighborFinset y).erase x := by
        ext w
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        simp [SimpleGraph.deleteEdges_adj, Sym2.eq_swap (a := x) (b := y), hx, and_comm]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_erase_of_mem
        ((H.mem_neighborFinset y x).mpr hxy.symm), H.card_neighborFinset_eq_degree]
      have hpos := hxy.degree_pos_right
      simp
      omega
    · have hset : (H.deleteEdges {s(x,y)}).neighborFinset v = H.neighborFinset v := by
        ext w
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        simp [SimpleGraph.deleteEdges_adj, hx, hy]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, H.card_neighborFinset_eq_degree]
      simp [hx, hy]

/-- Extend a coloring after deleting one edge. At its endpoints precisely
one color is absent, and every other original vertex uses every color.
Consequently at most two colors are missing anywhere on original vertices. -/
theorem deleted_edge_palette_extension {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {d : ℕ} (hd : G.maxDegree ≤ d) {x y : V} (hxy : G.Adj x y)
    (f : (G.deleteEdges {s(x,y)}).lineGraph.Coloring (Fin d)) :
    let a := fun v => d - G.degree v
    ∃ F : (attachPrivateLeaves (G.deleteEdges {s(x,y)}) a).lineGraph.Coloring (Fin d),
      (∀ u v (h : (G.deleteEdges {s(x,y)}).Adj u v), F ⟨s(Sum.inl u, Sum.inl v), h⟩ = f ⟨s(u,v), h⟩) ∧
      (∀ v : V, (missingAt F (.inl v)).card = if v = x ∨ v = y then 1 else 0) ∧
      ∃ bad : Finset (Fin d), bad.card ≤ 2 ∧ ∀ c ∉ bad, ∀ v : V, c ∉ missingAt F (.inl v) := by
  classical
  let H := G.deleteEdges {s(x,y)}
  let a := fun v => d - G.degree v
  have bound (v : V) : H.degree v + a v ≤ d := by
    have h := deleteDegree hxy v
    have hg := (G.degree_le_maxDegree v).trans hd
    dsimp [a, H] at *
    omega
  obtain ⟨F, hf⟩ := extend_coloring_private_leaves f a bound
  have counts (v : V) : (missingAt F (.inl v)).card = if v = x ∨ v = y then 1 else 0 := by
    rw [card_missingAt, attachPrivateLeaves_degree_original]
    have h := deleteDegree hxy v
    have hg := (G.degree_le_maxDegree v).trans hd
    dsimp [a, H] at *
    split_ifs at * <;> omega
  refine ⟨F, hf, counts, missingAt F (.inl x) ∪ missingAt F (.inl y), ?_, ?_⟩
  · exact (Finset.card_union_le _ _).trans (by simp [counts])
  · intro c hc v hm
    by_cases hx : v = x
    · exact hc (Finset.mem_union_left _ (hx ▸ hm))
    by_cases hy : v = y
    · exact hc (Finset.mem_union_right _ (hy ▸ hm))
    have := Finset.card_pos.mpr ⟨c, hm⟩
    simp [counts, hx, hy] at this

private theorem color_at_iff {H : SimpleGraph V} {d : ℕ} (f : H.lineGraph.Coloring (Fin d))
    (v : V) (c : Fin d) :
    c ∉ missingAt f v ↔ ∃ e : H.edgeSet, v ∈ e.val ∧ f e = c := by
  classical
  rw [mem_missingAt, not_not]
  constructor
  · rintro ⟨⟨e, he, hv⟩, h⟩
    exact ⟨⟨e, he⟩, hv, h⟩
  · rintro ⟨e, hv, h⟩
    exact ⟨⟨e.val, e.property, hv⟩, h⟩

private theorem unique_color_edge {H : SimpleGraph V} (f : H.lineGraph.Coloring C)
    {v : V} {e g : H.edgeSet} (he : v ∈ e.val) (hg : v ∈ g.val) (hc : f e = f g) : e = g := by
  by_contra h
  exact f.valid (lineGraph_adj_iff_exists.mpr ⟨h, v, he, hg⟩) hc

private def restrictEdgeColor {H J : SimpleGraph V} (sub : J ≤ H) (f : H.lineGraph.Coloring C) :
    J.lineGraph.Coloring C :=
  SimpleGraph.Coloring.mk (fun e => f ⟨e.val, edgeSet_mono sub e.property⟩) (by
    intro e g adj eq
    obtain ⟨hne, v, he, hg⟩ := lineGraph_adj_iff_exists.mp adj
    exact hne (Subtype.ext (congrArg (fun z : H.edgeSet => z.val) (unique_color_edge f he hg eq))))

private theorem even_class_ends {H : SimpleGraph V} [DecidableEq V] (f : H.lineGraph.Coloring C)
    (E : Finset H.edgeSet) (c : C) (hc : ∀ e ∈ E, f e = c) :
    Even (E.biUnion (fun e => e.val.toFinset)).card := by
  classical
  have disj : (E : Set H.edgeSet).PairwiseDisjoint (fun e => e.val.toFinset) := by
    intro e he g hg hne
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact hne (unique_color_edge f (Sym2.mem_toFinset.mp hv) (Sym2.mem_toFinset.mp hw)
      ((hc e he).trans (hc g hg).symm))
  rw [Finset.card_biUnion disj]
  have hsize (e : H.edgeSet) : e.val.toFinset.card = 2 :=
    Sym2.card_toFinset_of_not_isDiag _ (H.not_isDiag_of_mem_edgeSet e.property)
  exact ⟨E.card, by simp [hsize, Nat.mul_two]⟩

private theorem even_missing_in_part {H J : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel H.Adj] {d : ℕ} (sub : J ≤ H) (f : H.lineGraph.Coloring (Fin d))
    (S : Finset V) (c : Fin d) (full : ∀ v ∈ S, c ∉ missingAt f v)
    (cross : ∀ v ∈ S, ∀ w ∉ S, H.Adj v w → J.Adj v w)
    (inside : ∀ v ∈ S, ∀ w ∈ S, ¬ J.Adj v w) :
    Even (S.filter (fun v => c ∈ missingAt (restrictEdgeColor sub f) v)).card := by
  classical
  let E := (univ : Finset H.edgeSet).filter (fun e => f e = c ∧ e.val.toFinset ⊆ S)
  have eqSets : S.filter (fun v => c ∈ missingAt (restrictEdgeColor sub f) v) =
      E.biUnion (fun e => e.val.toFinset) := by
    ext v
    constructor
    · intro hv
      obtain ⟨hS, hm⟩ := mem_filter.mp hv
      obtain ⟨⟨e, he⟩, hv, hc⟩ := (color_at_iff f v c).mp (full v hS)
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
      have hw : w ∈ S := by
        by_contra nh
        have hj := cross v hS w nh he
        exact ((color_at_iff _ v c).mpr ⟨⟨s(v,w), hj⟩, Sym2.mem_mk_left _ _, hc⟩) hm
      apply mem_biUnion.mpr
      refine ⟨⟨s(v,w), he⟩, mem_filter.mpr ⟨mem_univ _, hc, ?_⟩, ?_⟩
      · simpa [Sym2.toFinset_mk_eq, Finset.insert_subset_iff] using And.intro hS hw
      · exact Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)
    · intro hv
      obtain ⟨e, he, hv⟩ := mem_biUnion.mp hv
      obtain ⟨hec, hS⟩ := (mem_filter.mp he).2
      refine mem_filter.mpr ⟨hS hv, ?_⟩
      by_contra covered
      obtain ⟨g, hvg, hgc⟩ := (color_at_iff _ v c).mp covered
      let g' : H.edgeSet := ⟨g.val, edgeSet_mono sub g.property⟩
      have heq : e = g' := unique_color_edge f (Sym2.mem_toFinset.mp hv) hvg (hec.trans hgc.symm)
      obtain ⟨g, hg⟩ := g
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hvg
      have endpoints : s(v,w).toFinset ⊆ S := by simpa only [heq] using hS
      exact inside v (endpoints (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))) w
        (endpoints (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))) hg
  rw [eqSets]
  exact even_class_ends f E c (fun e he => (mem_filter.mp he).2.1)

private theorem leaf_coverage_parity {H : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel H.Adj] {d : ℕ} (a : V → ℕ) (f : (attachPrivateLeaves H a).lineGraph.Coloring (Fin d))
    (c : Fin d) (full : ∀ v : V, c ∉ missingAt f (.inl v)) :
    ((univ : Finset (Σ v, Fin (a v))).filter (fun l => c ∉ missingAt f (.inr l))).card % 2 =
    Fintype.card V % 2 := by
  classical
  let E := (univ : Finset (attachPrivateLeaves H a).edgeSet).filter (fun e => f e = c)
  let W := (univ : Finset (Σ v, Fin (a v))).filter (fun l => c ∉ missingAt f (.inr l))
  have covers (v : LeafVertices a) :
      v ∈ E.biUnion (fun e => e.val.toFinset) ↔ c ∉ missingAt f v := by
    rw [color_at_iff]
    constructor
    · intro h
      obtain ⟨e, he, hv⟩ := mem_biUnion.mp h
      exact ⟨e, Sym2.mem_toFinset.mp hv, (mem_filter.mp he).2⟩
    · rintro ⟨e, hv, he⟩
      exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩, Sym2.mem_toFinset.mpr hv⟩
  let A : Finset (LeafVertices a) := (univ : Finset V).map Function.Embedding.inl
  let B : Finset (LeafVertices a) := W.map Function.Embedding.inr
  have eqSets : E.biUnion (fun e => e.val.toFinset) = A ∪ B := by
    ext v
    rw [covers]
    cases v with
    | inl u => simp [A, B, full]
    | inr l => simp [A, B, W]
  have disj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    rintro (u | l) hu hv
    · simp [B] at hv
    · simp [A] at hu
  have heven := even_class_ends f E c (fun _ h => (mem_filter.mp h).2)
  rw [eqSets, Finset.card_union_of_disjoint disj] at heven
  simp only [A, B, Finset.card_map, Finset.card_univ] at heven
  change W.card % 2 = Fintype.card V % 2
  obtain ⟨t, ht⟩ := heven
  omega

private theorem kept_incident_colors {H J : SimpleGraph V} {d : ℕ} (sub : J ≤ H)
    (f : H.lineGraph.Coloring (Fin d)) (v : V) (keep : ∀ w, H.Adj v w → J.Adj v w) (c : Fin d) :
    c ∉ missingAt (restrictEdgeColor sub f) v ↔ c ∉ missingAt f v := by
  rw [color_at_iff, color_at_iff]
  constructor
  · rintro ⟨e, hv, hc⟩
    exact ⟨⟨e.val, edgeSet_mono sub e.property⟩, hv, hc⟩
  · rintro ⟨⟨e, he⟩, hv, hc⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
    exact ⟨⟨s(v,w), keep w he⟩, Sym2.mem_mk_left _ _, hc⟩

private theorem exterior_after_delete {G : SimpleGraph V} {k : ℕ} (part : V → Option (Fin k))
    {x y : V} {i : Fin k} (hx : part x = some i) (hy : part y = some i) :
    exteriorGraph G part ≤ G.deleteEdges {s(x,y)} := by
  intro v w h
  refine SimpleGraph.deleteEdges_adj.mpr ⟨h.1, ?_⟩
  intro eq
  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h.2 ⟨i,hx,hy⟩
  · exact h.2 ⟨i,hy,hx⟩

/-- The initial coloring in the proof of Theorem 2.2 covers the exceptional
vertices in all colors. Outside one set of at most two colors it has even
missing counts in each original part and the required parity on the leaves. -/
theorem initial_boundary_part_parity {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {d k : ℕ} (hd : G.maxDegree ≤ d) (part : V → Option (Fin k))
    {x y : V} {i : Fin k} (hx : part x = some i) (hy : part y = some i) (hxy : G.Adj x y)
    (f : (G.deleteEdges {s(x,y)}).lineGraph.Coloring (Fin d)) :
    ∃ F : (boundaryGraph G d part).lineGraph.Coloring (Fin d), ∃ bad : Finset (Fin d),
      bad.card ≤ 2 ∧ (∀ v : V, part v = none → ∀ c, c ∉ missingAt F (.inl v)) ∧
      ∀ c ∉ bad, (∀ j : Fin k, Even ((univ : Finset V).filter
        (fun v => part v = some j ∧ c ∈ missingAt F (.inl v))).card) ∧
        ((univ : Finset (Σ v, Fin (d - G.degree v))).filter
          (fun l => c ∉ missingAt F (.inr l))).card % 2 = Fintype.card V % 2 := by
  classical
  obtain ⟨full, _, _, bad, hb, good⟩ := deleted_edge_palette_extension hd hxy f
  let a := fun v => d - G.degree v
  let H := attachPrivateLeaves (G.deleteEdges {s(x,y)}) a
  let J := boundaryGraph G d part
  have sub : J ≤ H := by
    rintro (u | l) (v | t) huv
    · exact exterior_after_delete part hx hy huv
    · exact huv
    · exact huv
    · exact False.elim huv
  let F := restrictEdgeColor sub full
  refine ⟨F, bad, hb, ?_, ?_⟩
  · intro v hv c
    have hu := (boundary_exceptional_uses_all_colors G d hd part hv F).surjective c
    intro hm
    exact (mem_missingAt F).mp hm hu
  intro c hc
  constructor
  swap
  · have leaves (l : Σ v, Fin (a v)) : c ∉ missingAt F (.inr l) ↔ c ∉ missingAt full (.inr l) :=
      kept_incident_colors sub full (.inr l) (by rintro (v | t) h <;> exact h) c
    simp only [leaves]
    exact leaf_coverage_parity a full c (good c hc)
  intro j
  let T := (univ : Finset V).filter (fun v => part v = some j)
  let S : Finset (LeafVertices a) := T.map Function.Embedding.inl
  have hm (u : V) : Sum.inl u ∈ S ↔ part u = some j := by simp [S,T]
  have hl (l : Σ v, Fin (a v)) : Sum.inr l ∉ S := by simp [S]
  have par := even_missing_in_part sub full S c (by
    rintro (v | l) hv
    · exact good c hc v
    · exact (hl l hv).elim) (by
    rintro (u | l) hu (v | t) hv hadj
    · refine ⟨SimpleGraph.deleteEdges_adj.mp hadj |>.1, ?_⟩
      rintro ⟨t, hut, hvt⟩
      have ht : t = j := Option.some.inj (hut.symm.trans ((hm u).mp hu))
      exact hv ((hm v).mpr (ht ▸ hvt))
    · exact hadj
    · exact (hl l hu).elim
    · exact (hl l hu).elim) (by
    rintro (u | l) hu (v | t) hv hadj
    · exact hadj.2 ⟨j, (hm u).mp hu, (hm v).mp hv⟩
    · exact hl t hv
    · exact hl l hu
    · exact hl l hu)
  let out := (univ : Finset V).filter (fun v => part v = some j ∧ c ∈ missingAt F (.inl v))
  have eqset : S.filter (fun v => c ∈ missingAt F v) = out.map Function.Embedding.inl := by
    ext w
    cases w with
    | inl u => simp [hm, out]
    | inr l => simp [hl]
  change Even (S.filter (fun v => c ∈ missingAt F v)).card at par
  rw [eqset, Finset.card_map] at par
  exact par

end Overfull
