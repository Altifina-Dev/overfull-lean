import Overfull.V64CrossingsSetting

/-! Edge cuts of labels and the crossing parities of the sampled matchings
(TeX lines 2273–2282). The number `p_j` is the parity of the number of
vertices of the original graph assigned to label `j`. A perfect matching of
the original graph covers these vertices, and an edge with both ends at
label `j` takes away two of them, so the crossing edges of the matching
with an end at label `j` have parity `p_j`. Detachment preserves the labels
of the two ends of every edge, and the edges that are removed are internal,
so the same holds for the restriction of the matching to the detached
graph. -/

namespace Overfull.V64.Crossings

open Finset
open scoped Classical

variable {V E L : Type*}

/-- The edge `e` lies in the edge cut of the set `S` of labels: exactly one
of its two ends has its label in `S`. -/
def InCut (G : Multigraph V E) (lab : V → L) (S : Finset L) (e : E) : Prop :=
  ¬ (lab (G.ends e).1 ∈ S ↔ lab (G.ends e).2 ∈ S)

theorem InCut.crossing {G : Multigraph V E} {lab : V → L} {S : Finset L} {e : E}
    (h : InCut G lab S e) : Crossing G lab e := by
  intro eq
  apply h
  rw [eq]

/-- An edge lies in the edge cut of the single label `j` exactly if it is a
crossing edge with an end of label `j`. -/
theorem inCut_singleton {G : Multigraph V E} {lab : V → L} {j : L} {e : E} :
    InCut G lab {j} e ↔
      Crossing G lab e ∧ (lab (G.ends e).1 = j ∨ lab (G.ends e).2 = j) := by
  unfold InCut Crossing
  rw [mem_singleton,mem_singleton]
  constructor
  · intro h
    refine ⟨fun eq => h (by rw [eq]),?_⟩
    by_contra none
    exact h ⟨fun h1 => (none (Or.inl h1)).elim,fun h2 => (none (Or.inr h2)).elim⟩
  · rintro ⟨ne,h1 | h2⟩ both
    · exact ne (h1.trans (both.mp h1).symm)
    · exact ne ((both.mpr h2).trans h2.symm)

/-- The edge cut of a set of labels is the edge cut of the set of vertices
with these labels. -/
theorem inCut_iff_crosses [Fintype V] [Fintype E] (G : Multigraph V E) (lab : V → L)
    (S : Finset L) (e : E) :
    InCut G lab S e ↔ G.Crosses (Multigraph.liftedShore lab S) e := by
  rw [G.crosses_iff_ends,Multigraph.mem_liftedShore,Multigraph.mem_liftedShore]
  unfold InCut
  tauto

/-- The number of crossing edges of the edge set `N` with an end of label
`j`: the crossing degree of `N` at the label `j` in the quotient. -/
noncomputable def crossCount (G : Multigraph V E) (lab : V → L) (N : Finset E) (j : L) : ℕ :=
  (N.filter (InCut G lab {j})).card

/-- "Let `p_j ∈ {0,1}` be the parity of the number of vertices of `G`
assigned to label `j`" (line 2275). -/
noncomputable def labelParity [Fintype V] (lab : V → L) (j : L) : ℕ :=
  (univ.filter fun v => lab v = j).card % 2

private theorem card_filter_eq_self (X : Finset V) (c : V) :
    (X.filter fun v => v = c).card = if c ∈ X then 1 else 0 := by
  by_cases h : c ∈ X
  · rw [ite_eq_left h]
    exact card_eq_one.mpr ⟨c,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨h,rfl⟩,
      fun v hv => (mem_filter.mp hv).2⟩⟩
  · rw [ite_eq_right h]
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun v hv eq => h (eq ▸ hv))

/-- A perfect matching covers every vertex of `X` once. An edge inside `X`
accounts for two of these vertices and an edge of the cut for one. -/
theorem card_eq_of_perfect [Fintype E] {G : Multigraph V E} {N : Finset E}
    (hN : G.IsPerfectMatching N) (X : Finset V) :
    X.card = 2 * (N.filter fun e => (G.ends e).1 ∈ X ∧ (G.ends e).2 ∈ X).card +
      (N.filter (G.Crosses X)).card := by
  have deg (v : V) : (N.filter (G.Incident v)).card = 1 := by
    obtain ⟨e,he,inc⟩ := hN.2 v
    exact card_eq_one.mpr ⟨e,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨he,inc⟩,
      fun f hf => hN.1 (mem_filter.mp hf).1 he (mem_filter.mp hf).2 inc⟩⟩
  have ends (e : E) : (X.filter fun v => G.Incident v e).card =
      (if (G.ends e).1 ∈ X then 1 else 0) + (if (G.ends e).2 ∈ X then 1 else 0) := by
    have split : (X.filter fun v => G.Incident v e) =
        (X.filter fun v => v = (G.ends e).1) ∪ (X.filter fun v => v = (G.ends e).2) := by
      ext v
      rw [mem_filter,mem_union,mem_filter,mem_filter]
      unfold Multigraph.Incident
      tauto
    have dis : Disjoint (X.filter fun v => v = (G.ends e).1)
        (X.filter fun v => v = (G.ends e).2) := by
      rw [disjoint_left]
      intro v h1 h2
      exact G.loopless e ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [split,card_union_of_disjoint dis,card_filter_eq_self,card_filter_eq_self]
  have each (e : E) : (if (G.ends e).1 ∈ X then 1 else 0) +
      (if (G.ends e).2 ∈ X then 1 else 0) =
      2 * (if (G.ends e).1 ∈ X ∧ (G.ends e).2 ∈ X then 1 else 0) +
        (if G.Crosses X e then 1 else 0) := by
    by_cases h1 : (G.ends e).1 ∈ X <;> by_cases h2 : (G.ends e).2 ∈ X <;>
      simp [G.crosses_iff_ends,h1,h2]
  have count : ∑ v ∈ X, (N.filter (G.Incident v)).card =
      ∑ e ∈ N, (X.filter fun v => G.Incident v e).card := by
    simp only [card_filter]
    exact sum_comm
  rw [sum_congr rfl fun v _ => deg v,sum_const,smul_eq_mul,mul_one,
    sum_congr rfl fun e _ => (ends e).trans (each e),sum_add_distrib,← mul_sum,
    ← card_filter,← card_filter] at count
  exact count

/-- "Every sampled perfect matching of `G` covers these vertices, and each
removed internal edge takes away two" (lines 2278–2280): the edges of a
perfect matching in the edge cut of a set `S` of labels have the parity of
the number of vertices with label in `S`. -/
theorem card_cut_perfect [Fintype V] [Fintype E] {G : Multigraph V E} (lab : V → L)
    {N : Finset E} (hN : G.IsPerfectMatching N) (S : Finset L) :
    (N.filter (InCut G lab S)).card % 2 = (univ.filter fun v => lab v ∈ S).card % 2 := by
  have same : N.filter (InCut G lab S) = N.filter (G.Crosses (Multigraph.liftedShore lab S)) :=
    filter_congr fun e _ => inCut_iff_crosses G lab S e
  have h := card_eq_of_perfect hN (Multigraph.liftedShore lab S)
  rw [same]
  change _ = (Multigraph.liftedShore lab S).card % 2
  omega

/-- The crossing edges of a perfect matching with an end of label `j` have
parity `p_j`. -/
theorem crossCount_perfect [Fintype V] [Fintype E] {G : Multigraph V E} (lab : V → L)
    {N : Finset E} (hN : G.IsPerfectMatching N) (j : L) :
    crossCount G lab N j % 2 = labelParity lab j := by
  have h := card_cut_perfect lab hN {j}
  have same : (univ.filter fun v => lab v ∈ ({j} : Finset L)) = univ.filter fun v => lab v = j :=
    filter_congr fun v _ => mem_singleton
  rw [same] at h
  exact h

/-- "Detachment preserves the label incidences" (lines 2279–2280). Let `φ`
send the edges of the detached graph `G` injectively to edges of the
original graph `G₀` so that the labels of the two ends are preserved, and
let every edge of `G₀` whose ends have different labels be such an image.
Then a matching `N` of `G₀` and its restriction `M` to `G` have the same
number of edges in every edge cut of labels. -/
theorem card_cut_detached {V₀ E₀ : Type*} (G : Multigraph V E) (lab : V → L)
    (G₀ : Multigraph V₀ E₀) (lab₀ : V₀ → L) (φ : E → E₀) (inj : Function.Injective φ)
    (ends_lab : ∀ e,
      (lab (G.ends e).1 = lab₀ (G₀.ends (φ e)).1 ∧ lab (G.ends e).2 = lab₀ (G₀.ends (φ e)).2) ∨
      (lab (G.ends e).1 = lab₀ (G₀.ends (φ e)).2 ∧ lab (G.ends e).2 = lab₀ (G₀.ends (φ e)).1))
    (onto : ∀ e₀, lab₀ (G₀.ends e₀).1 ≠ lab₀ (G₀.ends e₀).2 → ∃ e, φ e = e₀)
    {N : Finset E₀} {M : Finset E} (hM : ∀ e, e ∈ M ↔ φ e ∈ N) (S : Finset L) :
    (M.filter (InCut G lab S)).card = (N.filter (InCut G₀ lab₀ S)).card := by
  have transfer (e : E) : InCut G lab S e ↔ InCut G₀ lab₀ S (φ e) := by
    unfold InCut
    rcases ends_lab e with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2]
    exact not_congr Iff.comm
  apply card_bij (fun e _ => φ e)
  · intro e he
    exact mem_filter.mpr ⟨(hM e).mp (mem_filter.mp he).1,(transfer e).mp (mem_filter.mp he).2⟩
  · intro e _ f _ eq
    exact inj eq
  · intro e₀ he₀
    obtain ⟨e,rfl⟩ := onto e₀ (mem_filter.mp he₀).2.crossing
    exact ⟨e,mem_filter.mpr ⟨(hM e).mpr (mem_filter.mp he₀).1,
      (transfer e).mpr (mem_filter.mp he₀).2⟩,rfl⟩

/-- "Thus the crossing restriction of every sampled matching has parity
`p_j` at `j`" (lines 2281–2282). Here `N` is a perfect matching of the
original graph `G₀`, whose vertices are assigned by `lab₀`, and `M` is its
restriction to the detached graph `G`, as in `card_cut_detached`. -/
theorem crossCount_sample {V₀ E₀ : Type*} [Fintype V₀] [Fintype E₀] (G : Multigraph V E)
    (lab : V → L) (G₀ : Multigraph V₀ E₀) (lab₀ : V₀ → L) (φ : E → E₀)
    (inj : Function.Injective φ)
    (ends_lab : ∀ e,
      (lab (G.ends e).1 = lab₀ (G₀.ends (φ e)).1 ∧ lab (G.ends e).2 = lab₀ (G₀.ends (φ e)).2) ∨
      (lab (G.ends e).1 = lab₀ (G₀.ends (φ e)).2 ∧ lab (G.ends e).2 = lab₀ (G₀.ends (φ e)).1))
    (onto : ∀ e₀, lab₀ (G₀.ends e₀).1 ≠ lab₀ (G₀.ends e₀).2 → ∃ e, φ e = e₀)
    {N : Finset E₀} (hN : G₀.IsPerfectMatching N) {M : Finset E} (hM : ∀ e, e ∈ M ↔ φ e ∈ N)
    (j : L) : crossCount G lab M j % 2 = labelParity lab₀ j := by
  unfold crossCount
  rw [card_cut_detached G lab G₀ lab₀ φ inj ends_lab onto hM {j}]
  exact crossCount_perfect lab₀ hN j

end Overfull.V64.Crossings
