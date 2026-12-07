import Overfull.V64CrossingsParity
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! Removing circuits in the quotient on the labels (TeX lines 2320–2327).
"In the quotient on the labels, repeatedly remove a circuit, including a
digon, from the remaining crossing edges until no circuit remains. This
terminates because each removal deletes edges. The undeleted edges form a
forest on at most five labels, and hence number at most four. Removing a
circuit changes each label degree by zero or two, so the kept graph has the
same crossing parities."

The quotient of a set of crossing edges is a multigraph on the labels. A
circuit is a digon, that is two edges on the same pair of labels, or the
edges of a cycle of the underlying simple graph, one edge for each of its
pairs of labels. A set of edges without circuits is a forest: no two of its
edges join the same pair of labels and the underlying simple graph is
acyclic. -/

namespace Overfull.V64.Crossings

open Finset
open scoped Classical

variable {V E L : Type*}

/-- The unordered pair of labels of the ends of an edge: its image in the
quotient on the labels. -/
def labelPair (G : Multigraph V E) (lab : V → L) (e : E) : Sym2 L :=
  s(lab (G.ends e).1,lab (G.ends e).2)

theorem inCut_singleton_iff_mem {G : Multigraph V E} {lab : V → L} {e : E}
    (cross : Crossing G lab e) (j : L) : InCut G lab {j} e ↔ j ∈ labelPair G lab e := by
  rw [inCut_singleton,labelPair,Sym2.mem_iff]
  constructor
  · rintro ⟨_,h | h⟩
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact ⟨cross,Or.inl h.symm⟩
    · exact ⟨cross,Or.inr h.symm⟩

/-- The crossing degree of a set of crossing edges at a label counts its
edges whose pair of labels contains the label. -/
theorem crossCount_eq_card_mem {G : Multigraph V E} {lab : V → L} {C : Finset E}
    (cross : ∀ e ∈ C, Crossing G lab e) (j : L) :
    crossCount G lab C j = (C.filter fun e => j ∈ labelPair G lab e).card := by
  unfold crossCount
  exact congrArg card (filter_congr fun e he => inCut_singleton_iff_mem (cross e he) j)

theorem crossCount_sdiff {G : Multigraph V E} {lab : V → L} {F C : Finset E} (h : C ⊆ F)
    (j : L) : crossCount G lab F j = crossCount G lab (F \ C) j + crossCount G lab C j := by
  unfold crossCount
  rw [← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint),← filter_union,
    sdiff_union_of_subset h]

/-- The simple graph on the labels underlying the quotient of the edge set
`K`: two different labels are adjacent if an edge of `K` joins them. -/
def quotientGraph (G : Multigraph V E) (lab : V → L) (K : Finset E) : SimpleGraph L :=
  SimpleGraph.fromEdgeSet {s | ∃ e ∈ K, labelPair G lab e = s}

theorem quotientGraph_adj {G : Multigraph V E} {lab : V → L} {K : Finset E} {a b : L} :
    (quotientGraph G lab K).Adj a b ↔ (∃ e ∈ K, labelPair G lab e = s(a,b)) ∧ a ≠ b :=
  SimpleGraph.fromEdgeSet_adj _

/-- "No circuit remains": the edges of `K` form a forest in the quotient on
the labels. No two of them join the same pair of labels, and the underlying
simple graph has no cycle. -/
def LabelForest (G : Multigraph V E) (lab : V → L) (K : Finset E) : Prop :=
  Set.InjOn (labelPair G lab) (K : Set E) ∧ (quotientGraph G lab K).IsAcyclic

/-- A circuit of the quotient on the labels, "including a digon" (line
2322): two edges on the same pair of labels, or the edges of a cycle of the
quotient, one edge for each of its pairs of labels. -/
def LabelCircuit (G : Multigraph V E) (lab : V → L) (C : Finset E) : Prop :=
  (∃ e f, e ≠ f ∧ labelPair G lab e = labelPair G lab f ∧ C = {e,f}) ∨
  (Set.InjOn (labelPair G lab) (C : Set E) ∧
    ∃ (x : L) (c : (quotientGraph G lab C).Walk x x),
      c.IsCycle ∧ ∀ e ∈ C, labelPair G lab e ∈ c.edges)

/-- A set of edges that is not a forest in the quotient contains a
circuit. -/
theorem exists_circuit_of_not_forest {G : Multigraph V E} {lab : V → L} {K : Finset E}
    (h : ¬ LabelForest G lab K) : ∃ C ⊆ K, LabelCircuit G lab C := by
  by_cases inj : Set.InjOn (labelPair G lab) (K : Set E)
  · have cyc : ¬ (quotientGraph G lab K).IsAcyclic := fun a => h ⟨inj,a⟩
    unfold SimpleGraph.IsAcyclic at cyc
    push Not at cyc
    obtain ⟨x,c,hc⟩ := cyc
    have sub : (K.filter fun e => labelPair G lab e ∈ c.edges) ⊆ K := filter_subset _ _
    have edges_in : ∀ s, s ∈ c.edges → s ∈ (quotientGraph G lab
        (K.filter fun e => labelPair G lab e ∈ c.edges)).edgeSet := by
      intro s
      induction s using Sym2.ind with
      | _ a b =>
        intro hs
        have adj := c.adj_of_mem_edges hs
        obtain ⟨⟨e,he,eq⟩,ne⟩ := quotientGraph_adj.mp adj
        have mem : labelPair G lab e ∈ c.edges := by
          rw [eq]
          exact hs
        exact (SimpleGraph.mem_edgeSet _).mpr
          (quotientGraph_adj.mpr ⟨⟨e,mem_filter.mpr ⟨he,mem⟩,eq⟩,ne⟩)
    refine ⟨K.filter fun e => labelPair G lab e ∈ c.edges,sub,Or.inr ⟨?_,x,
      c.transfer _ edges_in,(SimpleGraph.Walk.isCycle_transfer edges_in).mpr hc,?_⟩⟩
    · exact inj.mono (coe_subset.mpr sub)
    · intro e he
      rw [SimpleGraph.Walk.edges_transfer]
      exact (mem_filter.mp he).2
  · unfold Set.InjOn at inj
    push Not at inj
    obtain ⟨e,he,f,hf,eq,ne⟩ := inj
    refine ⟨{e,f},?_,Or.inl ⟨e,f,ne,eq,rfl⟩⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_coe.mp he
    · rw [mem_singleton.mp hx]
      exact mem_coe.mp hf

/-- The label of the other end of an edge with an end of label `j`. -/
noncomputable def otherLabel (G : Multigraph V E) (lab : V → L) (j : L) (e : E) : L :=
  if lab (G.ends e).1 = j then lab (G.ends e).2 else lab (G.ends e).1

theorem labelPair_eq_of_mem {G : Multigraph V E} {lab : V → L} {j : L} {e : E}
    (h : j ∈ labelPair G lab e) : labelPair G lab e = s(j,otherLabel G lab j e) := by
  unfold otherLabel labelPair
  by_cases h1 : lab (G.ends e).1 = j
  · rw [ite_eq_left h1,h1]
  · rw [ite_eq_right h1]
    rcases Sym2.mem_iff.mp h with eq | eq
    · exact (h1 eq.symm).elim
    · rw [← eq]
      exact Sym2.eq_swap

/-- "Removing a circuit changes each label degree by zero or two" (line
2325): a circuit has no edge or exactly two edges at each label. -/
theorem LabelCircuit.crossCount {G : Multigraph V E} {lab : V → L} {C : Finset E}
    (hC : LabelCircuit G lab C) (cross : ∀ e ∈ C, Crossing G lab e) (j : L) :
    crossCount G lab C j = 0 ∨ crossCount G lab C j = 2 := by
  rw [crossCount_eq_card_mem cross]
  rcases hC with ⟨e,f,ne,eq,rfl⟩ | ⟨inj,x,c,hc,hall⟩
  · by_cases hj : j ∈ labelPair G lab e
    · right
      have all : ∀ x ∈ ({e,f} : Finset E), j ∈ labelPair G lab x := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hj
        · rw [mem_singleton.mp hx,← eq]
          exact hj
      rw [filter_true_of_mem all,card_pair ne]
    · left
      have none : ∀ x ∈ ({e,f} : Finset E), ¬ j ∈ labelPair G lab x := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hj
        · rw [mem_singleton.mp hx,← eq]
          exact hj
      rw [filter_false_of_mem none,card_empty]
  · by_cases hj : j ∈ c.support
    · right
      have two := hc.ncard_neighborSet_toSubgraph_eq_two hj
      have image : (((C.filter fun e => j ∈ labelPair G lab e).image (otherLabel G lab j) :
          Finset L) : Set L) = c.toSubgraph.neighborSet j := by
        ext w
        rw [mem_coe,mem_image,SimpleGraph.Subgraph.mem_neighborSet,
          SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]
        constructor
        · rintro ⟨e,he,rfl⟩
          obtain ⟨heC,hje⟩ := mem_filter.mp he
          rw [← labelPair_eq_of_mem hje]
          exact hall e heC
        · intro hw
          obtain ⟨⟨e,heC,eq⟩,_⟩ := quotientGraph_adj.mp (c.adj_of_mem_edges hw)
          have hje : j ∈ labelPair G lab e := by
            rw [eq]
            exact Sym2.mem_mk_left j w
          refine ⟨e,mem_filter.mpr ⟨heC,hje⟩,?_⟩
          rw [labelPair_eq_of_mem hje] at eq
          exact Sym2.congr_right.mp eq
      have injOther : Set.InjOn (otherLabel G lab j)
          ((C.filter fun e => j ∈ labelPair G lab e : Finset E) : Set E) := by
        intro e he f hf eq
        obtain ⟨heC,hje⟩ := mem_filter.mp (mem_coe.mp he)
        obtain ⟨hfC,hjf⟩ := mem_filter.mp (mem_coe.mp hf)
        apply inj (mem_coe.mpr heC) (mem_coe.mpr hfC)
        rw [labelPair_eq_of_mem hje,labelPair_eq_of_mem hjf,eq]
      rw [← card_image_of_injOn injOther,← Set.ncard_coe_finset,image]
      exact two
    · left
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro e he hje
      have mem := hall e he
      rw [labelPair_eq_of_mem hje] at mem
      exact hj (c.fst_mem_support_of_mem_edges mem)

/-- A circuit has an edge. -/
theorem LabelCircuit.nonempty {G : Multigraph V E} {lab : V → L} {C : Finset E}
    (hC : LabelCircuit G lab C) : C.Nonempty := by
  rcases hC with ⟨e,f,_,_,rfl⟩ | ⟨_,x,c,hc,_⟩
  · exact ⟨e,mem_insert_self e _⟩
  · have len := hc.three_le_length
    rw [← SimpleGraph.Walk.length_edges] at len
    obtain ⟨s,hs⟩ := List.exists_mem_of_length_pos (by omega : 0 < c.edges.length)
    induction s using Sym2.ind with
    | _ a b =>
      obtain ⟨⟨e,he,_⟩,_⟩ := quotientGraph_adj.mp (c.adj_of_mem_edges hs)
      exact ⟨e,he⟩

/-- "The undeleted edges form a forest on at most five labels, and hence
number at most four" (lines 2324–2325): a forest in the quotient has fewer
edges than there are labels. -/
theorem LabelForest.card_le [Fintype L] {G : Multigraph V E} {lab : V → L} {K : Finset E}
    (h : LabelForest G lab K) (cross : ∀ e ∈ K, Crossing G lab e) :
    K.card ≤ Fintype.card L - 1 := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨e₀,_⟩
  · simp
  have : Nonempty L := ⟨lab (G.ends e₀).1⟩
  obtain ⟨F,hle,_,tree⟩ :=
    (SimpleGraph.connected_top (V := L)).exists_isTree_le_of_le_of_isAcyclic le_top h.2
  have count := tree.card_edgeFinset
  have le : K.card ≤ F.edgeFinset.card := by
    rw [← card_image_of_injOn h.1]
    apply card_le_card
    intro s hs
    obtain ⟨e,he,rfl⟩ := mem_image.mp hs
    rw [SimpleGraph.mem_edgeFinset]
    exact (SimpleGraph.mem_edgeSet F).mpr
      (hle (quotientGraph_adj.mpr ⟨⟨e,he,rfl⟩,cross e he⟩))
  omega

/-- The removal of circuits (lines 2320–2327). Every set `F` of crossing
edges contains a forest `K` of the quotient with the same crossing parity
at every label: "repeatedly remove a circuit, including a digon, until no
circuit remains. This terminates because each removal deletes edges.
Removing a circuit changes each label degree by zero or two, so the kept
graph has the same crossing parities." -/
theorem exists_forest_sub (G : Multigraph V E) (lab : V → L) :
    ∀ (n : ℕ) (F : Finset E), F.card = n → (∀ e ∈ F, Crossing G lab e) →
      ∃ K ⊆ F, LabelForest G lab K ∧
        ∀ j, crossCount G lab K j % 2 = crossCount G lab F j % 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F hn cross
    by_cases forest : LabelForest G lab F
    · exact ⟨F,Subset.rfl,forest,fun _ => rfl⟩
    · obtain ⟨C,hCF,hC⟩ := exists_circuit_of_not_forest forest
      have smaller : (F \ C).card < n := by
        rw [← hn]
        exact card_lt_card (sdiff_ssubset hCF hC.nonempty)
      obtain ⟨K,hK,hforest,hpar⟩ := ih _ smaller (F \ C) rfl
        fun e he => cross e (mem_sdiff.mp he).1
      refine ⟨K,hK.trans sdiff_subset,hforest,fun j => ?_⟩
      rw [hpar j,crossCount_sdiff hCF j]
      rcases hC.crossCount (fun e he => cross e (hCF he)) j with h0 | h2
      · rw [h0,Nat.add_zero]
      · rw [h2,Nat.add_mod_right]

end Overfull.V64.Crossings
