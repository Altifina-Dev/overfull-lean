import Overfull.CaoChenFans

/-! Vizing's adjacency lemma and the degree bound for the donors in
Cao and Chen's Theorem 2. All counts take place in the original graph. -/
namespace Overfull.CaoChen
open SimpleGraph Finset LeanPool.Vizing
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} (c : PEC G (Fin D))

noncomputable def missing (v : V) : Finset (Fin D) := univ.filter (c.IsFree v)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem mem_missing (v : V) (b : Fin D) : b∈missing c v ↔ c.IsFree v b := by simp [missing]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem present {v : V} {b : Fin D} (h : b∉missing c v) : ∃ w, c.col v w=some b := by
  classical
  by_contra! h'
  exact h ((mem_missing c v b).mpr h')

/-- Unique neighbor at a present color. Distinct colors always go to distinct neighbors. -/
noncomputable def neighborColor (v : V) : ↥(missing c v)ᶜ ↪ V where
  toFun b := (present c (mem_compl.mp b.property)).choose
  inj' := by
    intro a b h
    have ha := (present c (mem_compl.mp a.property)).choose_spec
    have hb := (present c (mem_compl.mp b.property)).choose_spec
    exact Subtype.ext (Option.some.inj (ha.symm.trans ((congrArg (c.col v) h).trans hb)))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem neighborColor_eq (v : V) (b : ↥(missing c v)ᶜ) :
    c.col v (neighborColor c v b)=some b.val := (present c (mem_compl.mp b.property)).choose_spec

omit [DecidableEq V] in
theorem used_le_degree (v : V) : (missing c v)ᶜ.card≤G.degree v := by
  rw [←G.card_neighborFinset_eq_degree]
  have h := card_le_card_of_injOn (neighborColor c v) (s:=univ) (t:=G.neighborFinset v)
    (fun b _ => (G.mem_neighborFinset _ _).mpr (c.col_adj (neighborColor_eq c v b)))
    (neighborColor c v).injective.injOn
  simpa only [card_univ,Fintype.card_coe] using h

omit [DecidableEq V] in
theorem missing_degree (v : V) : D≤(missing c v).card+G.degree v := by
  have h := used_le_degree c v
  rw [card_compl,Fintype.card_fin] at h
  omega

theorem Hole.endpoint {x y : V} (hole : Hole c x y) :
    D+1≤(missing c x).card+G.degree x := by
  have h := card_le_card_of_injOn (neighborColor c x) (s:=univ) (t:=(G.neighborFinset x).erase y)
    (fun b _ => mem_erase.mpr ⟨fun eq => by
      have color := neighborColor_eq c x b
      rw [eq,hole.2.1] at color
      contradiction, (G.mem_neighborFinset _ _).mpr (c.col_adj (neighborColor_eq c x b))⟩)
    (neighborColor c x).injective.injOn
  rw [card_univ,Fintype.card_coe,card_compl,Fintype.card_fin,
    card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hole.1),G.card_neighborFinset_eq_degree] at h
  have hx := hole.1.degree_pos_left
  have cap : (missing c x).card≤D := (card_le_univ _).trans_eq (Fintype.card_fin _)
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Hole.reverse {x y : V} (hole : Hole c x y) : Hole c y x := by
  refine ⟨hole.1.symm,(c.col_symm y x).trans hole.2.1,?_⟩
  intro u v h hne
  exact hole.2.2 u v h (fun eq => hne (eq.trans (Sym2.eq_swap ..)))

variable {c} {x y : V}

/-- Inject every missing color at the low endpoint into distinct neighbors
of the other endpoint. Each neighbor carries the indicated color, differs
from the low endpoint, and satisfies the sharp preliminary degree bound. -/
theorem high_neighbors (hole : Hole c y x) (notcolor : ¬G.lineGraph.Colorable D)
    (maxdeg : G.maxDegree≤D) :
    ∃ f : ↥(missing c x) ↪ V, ∀ a, c.col y (f a)=some a.val ∧ f a≠x ∧
      D+2≤G.degree x+G.degree (f a) := by
  classical
  let X := missing c x
  let Y := missing c y
  have root := first_tip hole
  have separate : Disjoint X Y := Finset.disjoint_left.mpr (fun _ hb hc =>
    center_tip_disjoint hole notcolor root ((mem_missing c _ _).mp hc) ((mem_missing c _ _).mp hb))
  have inc : X ⊆ Yᶜ := fun _ ha => mem_compl.mpr (Finset.disjoint_left.mp separate ha)
  let f : ↥X ↪ V := (Function.Embedding.subtypeMap (Function.Embedding.refl _) inc).trans (neighborColor c y)
  refine ⟨f,?_⟩
  intro a
  have edge : c.col y (f a)=some a.val := neighborColor_eq c y _
  have apart : f a≠x := fun eq => by rw [eq,hole.2.1] at edge; contradiction
  have tip := root.next ((mem_missing c _ _).mp a.property) edge
  have dx := (hole.reverse c).endpoint c
  have dy := hole.endpoint c
  have degY := (G.degree_le_maxDegree y).trans maxdeg
  have pos : 0<Y.card := by change 0<(missing c y).card; omega
  obtain ⟨t,ht⟩ := card_pos.mp pos
  have avoid : X ∪ Y ⊆ (missing c (f a))ᶜ := by
    intro b hb
    apply mem_compl.mpr
    intro hbad
    rcases mem_union.mp hb with h|h
    · exact tips_disjoint hole notcolor root tip apart.symm ((mem_missing c _ _).mp ht)
        ((mem_missing c _ _).mp h) ((mem_missing c _ _).mp hbad)
    · exact center_tip_disjoint hole notcolor tip ((mem_missing c _ _).mp h) ((mem_missing c _ _).mp hbad)
  have bound := (card_le_card avoid).trans (used_le_degree c (f a))
  rw [card_union_of_disjoint separate] at bound
  change D+1≤X.card+G.degree x at dx
  exact ⟨edge,apart,by omega⟩


/-- Vizing's adjacency lemma. The original graph has at least
`D + 1 - degree y` neighbors of maximum degree at the center, besides y. -/
theorem adjacency (hole : Hole c x y) (notcolor : ¬G.lineGraph.Colorable D)
    (maxdeg : G.maxDegree≤D) :
    D+1≤G.degree y+(((G.neighborFinset x).erase y).filter (fun v => G.degree v=D)).card := by
  classical
  let S := univ.filter (Tip c x y)
  let U := S.biUnion (missing c)
  have incr (v : V) : v∈S ↔ Tip c x y v := by simp [S]
  have yS := (incr y).mpr (first_tip hole)
  have center := hole.endpoint c
  have degX := (G.degree_le_maxDegree x).trans maxdeg
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<(missing c x).card by omega)
  have free := (mem_missing c x a).mp ha
  have dis : (S : Set V).PairwiseDisjoint (missing c) := by
    intro z hz w hw zw
    apply Finset.disjoint_left.mpr
    intro b hzb hwb
    exact tips_disjoint hole notcolor ((incr z).mp hz) ((incr w).mp hw) zw free
      ((mem_missing c _ _).mp hzb) ((mem_missing c _ _).mp hwb)
  have uc : U ⊆ (missing c x)ᶜ := by
    intro b h
    obtain ⟨z,hz,hb⟩ := mem_biUnion.mp h
    exact mem_compl.mpr (fun hx => center_tip_disjoint hole notcolor ((incr z).mp hz)
      ((mem_missing c _ _).mp hx) ((mem_missing c _ _).mp hb))
  let f : ↥U ↪ V := (Function.Embedding.subtypeMap (Function.Embedding.refl _) uc).trans (neighborColor c x)
  have fits := card_le_card_of_injOn f (s:=univ) (t:=S.erase y) (by
    intro b _
    have edge : c.col x (f b)=some b.val := neighborColor_eq c x _
    obtain ⟨z,hz,hb⟩ := mem_biUnion.mp b.property
    exact mem_erase.mpr ⟨fun eq => by rw [eq,hole.2.1] at edge; contradiction,
      (incr _).mpr (((incr z).mp hz).next ((mem_missing c _ _).mp hb) edge)⟩) f.injective.injOn
  simp only [card_univ,Fintype.card_coe,U,card_biUnion dis] at fits
  have sumErase := sum_erase_add S (fun v => (missing c v).card) yS
  let L := (S.erase y).filter (fun v => G.degree v<D)
  have low : L.card ≤ ∑ v ∈ S.erase y, (missing c v).card := by
    calc
      L.card = ∑ _v∈L, 1 := by simp
      _ ≤ ∑ v∈L, (missing c v).card := sum_le_sum (fun v hv => by
        have hd := (mem_filter.mp hv).2
        have h := missing_degree c v
        change G.degree v<D at hd
        omega)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)
  let H := (S.erase y).filter (fun v => G.degree v=D)
  have partition : H ∪ L=S.erase y := by
    ext v
    have h := (G.degree_le_maxDegree v).trans maxdeg
    simp only [H,L,mem_union,mem_filter]
    constructor
    · exact fun h' => h'.elim And.left And.left
    · intro hv
      exact (lt_or_eq_of_le h).elim (fun lt => Or.inr ⟨hv,lt⟩) (fun eq => Or.inl ⟨hv,eq⟩)
  have apart : Disjoint H L := Finset.disjoint_left.mpr (fun _ h l =>
    (mem_filter.mp l).2.ne (mem_filter.mp h).2)
  have count := congrArg Finset.card partition
  rw [card_union_of_disjoint apart] at count
  have sub : H ⊆ ((G.neighborFinset x).erase y).filter (fun v => G.degree v=D) := by
    intro v h
    obtain ⟨h',eq⟩ := mem_filter.mp h
    obtain ⟨ne,hs⟩ := mem_erase.mp h'
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,(G.mem_neighborFinset _ _).mpr (((incr v).mp hs).adj)⟩,eq⟩
  have inc := card_le_card sub
  have dy := (hole.reverse c).endpoint c
  omega

end Overfull.CaoChen
