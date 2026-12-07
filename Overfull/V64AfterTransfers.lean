import Overfull.V64AlternatingTransfers
import Overfull.V64MarkedWalkEstimate

/-! Final child degrees and retention of initially good walks after
the signed corrections on the selected set of pairs. -/

namespace Overfull.V64.Marking

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem final_degree (H : SimpleGraph V) [DecidableRel H.Adj] (q : Sym2 V → ℕ)
    (σ : Sym2 V → Bool) (U : Finset (Sym2 V)) (inside : (U : Set (Sym2 V)) ⊆ H.edgeSet) (x : V) :
    (∑ e ∈ H.incidenceFinset x, (firstCount (q e) (σ e) (decide (e ∈ U)) : ℤ)) =
      (∑ e ∈ H.incidenceFinset x, (firstCount (q e) (σ e) false : ℤ)) +
      ∑ e ∈ U, transferAt q σ x e := by
  have localChange (e : Sym2 V) (he : e ∈ H.incidenceFinset x) :
      (firstCount (q e) (σ e) (decide (e ∈ U)) : ℤ) - firstCount (q e) (σ e) false =
        if e ∈ U then transferAt q σ x e else 0 := by
    have hx : x ∈ e := (SimpleGraph.mem_incidenceFinset.mp he).2
    by_cases h : e ∈ U <;> simp [h, transferAt, hx]
  apply (sub_eq_iff_eq_add').mp
  rw [← sum_sub_distrib]
  rw [sum_congr rfl localChange, ← sum_filter]
  apply sum_subset (fun e he => (mem_filter.mp he).2)
  intro e he excluded
  have hx : x ∉ e := fun hx => excluded (mem_filter.mpr
    ⟨SimpleGraph.mem_incidenceFinset.mpr ⟨inside he, hx⟩, he⟩)
  simp [transferAt, hx]

def groupCount (first : Bool) (q : ℕ) (σ moved : Bool) : ℕ :=
  if first then firstCount q σ moved else q - firstCount q σ moved

noncomputable def goodPattern (first : Bool) (s : ℕ) (q : Sym2 V → ℕ) (_i : ℕ) (e : Sym2 V) : Finset Bool :=
  univ.filter (fun b => goodCount s (groupCount first (q e) b false))

omit [Fintype V] [DecidableEq V] in
theorem goodPattern_nonempty (first : Bool) {s : ℕ} (q : Sym2 V → ℕ) (i : ℕ) (e : Sym2 V)
    (lo : 0 < q e) (hi : q e < 2*s) : (goodPattern first s q i e).Nonempty := by
  obtain ⟨b, hb⟩ := possible_good_mark lo hi first
  exact ⟨b, mem_filter.mpr ⟨mem_univ _, hb⟩⟩

noncomputable def goodWalks (D : SimpleGraph V) [DecidableRel D.Adj]
    (P : Sym2 V → Prop) (n : ℕ) (u v : V) : Finset (D.Walk u v) :=
  (candidates D n u v).filter (fun w => ∀ e ∈ w.edges, P e)

theorem initial_good_walks (D : SimpleGraph V) [DecidableRel D.Adj]
    (first : Bool) (s : ℕ) (q : Sym2 V → ℕ) (σ : Sym2 V → Bool)
    (n : ℕ) (hn : 3 ≤ n) (u v : V) :
    ((goodWalks D (fun e => goodCount s (groupCount first (q e) (σ e) false)) n u v).card : ℝ) =
      markedWalkCount D n u v (goodPattern first s q) σ := by
  rw [markedWalkCount_eq D n hn]
  unfold goodWalks
  congr 2
  apply filter_congr
  intro p _
  simp only [goodPattern, mem_filter, mem_univ, true_and]
  constructor
  · intro h i hi
    exact h _ (List.getElem_mem hi)
  · intro h e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    exact h i hi

/-- Every initially good walk absent after editing contains an edited
pair. The deletion bound thus applies for either child and all endpoints. -/
theorem retained_good_walks (D : SimpleGraph V) [DecidableRel D.Adj] (m : ℕ)
    (deg : ∀ x, D.degree x ≤ m) (first : Bool) (s : ℕ) (q : Sym2 V → ℕ)
    (σ : Sym2 V → Bool) (U : Finset (Sym2 V)) (d : ℕ)
    (maxUsed : ∀ x, (SimpleGraph.fromEdgeSet (U : Set (Sym2 V))).degree x ≤ d)
    (k : ℕ) (u v : V) :
    (goodWalks D (fun e => goodCount s (groupCount first (q e) (σ e) false)) (k+2) u v).card ≤
      (goodWalks D (fun e => goodCount s (groupCount first (q e) (σ e) (decide (e ∈ U)))) (k+2) u v).card +
        (k+2)*d*m^k := by
  let F := SimpleGraph.fromEdgeSet (U : Set (Sym2 V))
  let before := goodWalks D (fun e => goodCount s (groupCount first (q e) (σ e) false)) (k+2) u v
  let after := goodWalks D (fun e => goodCount s (groupCount first (q e) (σ e) (decide (e ∈ U)))) (k+2) u v
  have sub : before ⊆ after ∪ Overfull.walksUsingEdge D F (k+2) u v := by
    intro p hp
    have hc := (mem_filter.mp hp).1
    have hg := (mem_filter.mp hp).2
    by_cases hit : ∃ e ∈ p.edges, e ∈ U
    · obtain ⟨e, he, edited⟩ := hit
      apply mem_union_right
      simp only [Overfull.walksUsingEdge, mem_filter]
      refine ⟨(mem_filter.mp hc).1, e, he, ?_⟩
      rw [show F.edgeSet = _ from SimpleGraph.edgeSet_fromEdgeSet _]
      exact ⟨edited, D.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet he)⟩
    · apply mem_union_left
      refine mem_filter.mpr ⟨hc, fun e he => ?_⟩
      have clean : e ∉ U := fun h => hit ⟨e, he, h⟩
      simpa only [decide_eq_false clean] using hg e he
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (Overfull.walkCount_using_deleted_edge_le D F m d deg maxUsed k u v) _))

/-- The retained good walks give distinct walks of the same length
in any graph containing the good pairs of D. -/
theorem goodWalks_le_child (D K : SimpleGraph V) [DecidableRel D.Adj] [DecidableRel K.Adj]
    (P : Sym2 V → Prop) (accept : ∀ e ∈ D.edgeSet, P e → e ∈ K.edgeSet)
    (n : ℕ) (u v : V) :
    (goodWalks D P n u v).card ≤ (K.finsetWalkLength n u v).card := by
  let F := goodWalks D P n u v
  let lift (p : F) : (K.finsetWalkLength n u v) := by
    let clean := (mem_filter.mp p.property).2
    let ok := fun e he => accept e (p.val.edges_subset_edgeSet he) (clean e he)
    refine ⟨p.val.transfer K ok, SimpleGraph.mem_finsetWalkLength_iff.mpr ?_⟩
    rw [SimpleGraph.Walk.length_transfer]
    exact SimpleGraph.mem_finsetWalkLength_iff.mp
      ((mem_filter.mp (mem_filter.mp p.property).1).1)
  have supp (p : F) : (lift p).val.support = p.val.support := SimpleGraph.Walk.support_transfer ..
  have inj : Function.Injective lift := by
    intro p q eq
    apply Subtype.ext (SimpleGraph.Walk.ext_support ?_)
    rw [← supp, ← supp, eq]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective lift inj

end Overfull.V64.Marking
