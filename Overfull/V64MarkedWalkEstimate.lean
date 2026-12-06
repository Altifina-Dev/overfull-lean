import Overfull.V64MarkedWalks
import Overfull.V64WalkRepetitions

/-! The marked-walk lemma with step-dependent allowed marks, including
closed walks, evaluated on the actual finite walk set of a simple graph. -/

namespace Overfull.V64.Marking

open Finset
open scoped Classical BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable local instance (priority := 2000) : DecidableEq (Sym2 V) := Classical.decEq _

noncomputable def allowedAt {u v : V} (pattern : ℕ → Sym2 V → Finset Bool) (p : G.Walk u v)
    (e : Sym2 V) : Finset Bool := pattern (p.edges.idxOf e) e

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem survives_iff_step_marks {u v : V} (pattern : ℕ → Sym2 V → Finset Bool)
    (p : G.Walk u v) (nodup : p.edges.Nodup) (ω : Sym2 V → Bool) :
    survives p.edges.toFinset (allowedAt G pattern p) ω ↔
      ∀ (i : ℕ) (hi : i < p.edges.length), ω p.edges[i] ∈ pattern i p.edges[i] := by
  constructor
  · intro h i hi
    have atEdge := h p.edges[i] (List.mem_toFinset.mpr (List.getElem_mem hi))
    simpa only [allowedAt, nodup.idxOf_getElem i hi] using atEdge
  · intro h e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp he)
    simpa only [allowedAt, nodup.idxOf_getElem i hi] using h i hi

noncomputable def markedWalkCount (n : ℕ) (u v : V) (pattern : ℕ → Sym2 V → Finset Bool)
    (ω : Sym2 V → Bool) : ℝ :=
  markedCount (candidates G n u v) (fun p => p.edges.toFinset) (allowedAt G pattern) ω

/-- Every summand is precisely a walk with no unwanted repeated vertices
whose successive edges all have a permitted sign at the indicated step. -/
theorem markedWalkCount_eq (n : ℕ) (hn : 3 ≤ n) (u v : V)
    (pattern : ℕ → Sym2 V → Finset Bool) (ω : Sym2 V → Bool) :
    markedWalkCount G n u v pattern ω = ((candidates G n u v).filter (fun p =>
      ∀ (i : ℕ) (hi : i < p.edges.length), ω p.edges[i] ∈ pattern i p.edges[i])).card := by
  unfold markedWalkCount markedCount
  congr 2
  apply filter_congr
  intro p hp
  obtain ⟨h, rep⟩ := mem_filter.mp hp
  rw [← SimpleGraph.mem_finsetWalkLength_iff.mp h] at hn
  exact survives_iff_step_marks G pattern p (nodup_edges_of_no_internal_repetition G p hn rep) ω

theorem marked_walk_expectation_on_edges (k m : ℕ) (hm : 0 < m) (deg : ∀ v, G.degree v ≤ m)
    (u v : V) (b : ℝ) (walks : b*(m:ℝ)^(k+1) ≤ (G.finsetWalkLength (k+2) u v).card)
    (pattern : ℕ → Sym2 V → Finset Bool) (nonempty : ∀ i e, e ∈ G.edgeSet → (pattern i e).Nonempty) :
    (1/2:ℝ)^(k+2) * (b - ((k+3).choose 2 : ℝ)/m) * (m:ℝ)^(k+1) ≤
      𝔼 ω, markedWalkCount G (k+2) u v pattern ω := by
  let C := candidates G (k+2) u v
  have size (p : G.Walk u v) (hp : p ∈ C) : p.edges.toFinset.card ≤ k+2 :=
    p.edges.toFinset_card_le.trans (by
      rw [p.length_edges, SimpleGraph.mem_finsetWalkLength_iff.mp (mem_filter.mp hp).1])
  have lower := markedCount_mean_le_from_below C (fun p => p.edges.toFinset) (allowedAt G pattern)
    (k+2) size (fun p _ e he => nonempty _ _ (p.edges_subset_edgeSet (List.mem_toFinset.mp he)))
  have parts : (Overfull.walksWithRepetition G (k+2) u v).card + C.card =
      (G.finsetWalkLength (k+2) u v).card :=
    card_filter_add_card_filter_not (Overfull.internalRepetition G)
  have discard := repeated_count G m deg k u v
  have loss : (Overfull.walksWithRepetition G (k+2) u v).card ≤
      ((k+3).choose 2 : ℝ) * (m:ℝ)^k := by exact_mod_cast discard
  have count : ((Overfull.walksWithRepetition G (k+2) u v).card : ℝ) + C.card =
      (G.finsetWalkLength (k+2) u v).card := by exact_mod_cast parts
  have remain : b*(m:ℝ)^(k+1) - ((k+3).choose 2 : ℝ)*(m:ℝ)^k ≤ C.card := by linarith
  have alg : (b - ((k+3).choose 2 : ℝ)/m)*(m:ℝ)^(k+1) =
      b*(m:ℝ)^(k+1) - ((k+3).choose 2 : ℝ)*(m:ℝ)^k := by
    rw [pow_succ]
    field_simp [show (m:ℝ) ≠ 0 by positivity]
  rw [mul_assoc, alg, mul_comm]
  apply (mul_le_mul_of_nonneg_right remain (by positivity)).trans
  simpa only [markedWalkCount, C] using lower

theorem marked_walk_expectation (k m : ℕ) (hm : 0 < m) (deg : ∀ v, G.degree v ≤ m)
    (u v : V) (b : ℝ) (walks : b*(m:ℝ)^(k+1) ≤ (G.finsetWalkLength (k+2) u v).card)
    (pattern : ℕ → Sym2 V → Finset Bool) (nonempty : ∀ i e, (pattern i e).Nonempty) :
    (1/2:ℝ)^(k+2) * (b - ((k+3).choose 2 : ℝ)/m) * (m:ℝ)^(k+1) ≤
      𝔼 ω, markedWalkCount G (k+2) u v pattern ω :=
  marked_walk_expectation_on_edges G k m hm deg u v b walks pattern (fun i e _ => nonempty i e)

/-- The double count of walk-edge incidences yields the exponent
-2 η² m / j², strengthening the stated exponent -η² m / (8 j²). -/
theorem marked_walk_lower_tail (k m : ℕ) (hm : 0 < m) (deg : ∀ v, G.degree v ≤ m)
    (u v : V) (pattern : ℕ → Sym2 V → Finset Bool) {η : ℝ} (pos : 0 < η) :
    let f := markedWalkCount G (k+2) u v pattern
    (𝔼 ω, (if f ω ≤ (𝔼 y, f y) - η*(m:ℝ)^(k+1) then (1:ℝ) else 0)) ≤
      Real.exp (-2*η^2*m/(k+2:ℕ)^2) := by
  let C := candidates G (k+2) u v
  let c (e : Sym2 V) : ℝ := ((C.filter (fun p => e ∈ p.edges.toFinset)).card : ℝ)
  have change : BoundedChanges (markedWalkCount G (k+2) u v pattern) c := by
    unfold markedWalkCount
    simpa [c, C] using
      markedCount_change C (fun p => p.edges.toFinset) (allowedAt G pattern)
  have cap : (∑ e, c e^2) ≤ (k+2:ℕ)^2 * (m:ℝ)^(2*k+1) := by
    simpa [c, C] using walk_squared_changes G m deg k u v
  dsimp only
  apply (lower_tail_of_sum_le _ c change (a := η*(m:ℝ)^(k+1)) (by positivity) (by positivity) cap).trans
  apply Real.exp_le_exp.mpr
  apply le_of_eq
  rw [show 2*k+1 = (k+k)+1 by omega, pow_succ, pow_add, pow_succ]
  have mn : (m:ℝ) ≠ 0 := by positivity
  field_simp
  ring

end Overfull.V64.Marking
