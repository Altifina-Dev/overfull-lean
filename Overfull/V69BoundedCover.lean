import Overfull.V69CoverRows
import Overfull.V69CoverResidual
import Overfull.V69MatchingExtraction

/-! Lemma 13.4. On binary input the algorithm either returns the vertex
list of a small induced witness or a compressed coloring by support
matchings. Its residual decision tests use the same fixed cover size. -/

namespace Overfull.V69.Cover

open Finset Overfull.V64 Extraction

def residualTest (n s : ℕ) (y : Option (Pair n) → ℕ) :=
  feasible (fun p => y (some p)) (y none) s

def positiveRows {n : ℕ} (L : List (Row n × ℕ)) := L.filter (fun entry => 0 < entry.2)

private theorem counts_positive {n : ℕ} (L : List (Row n × ℕ)) :
    counts (positiveRows L) = counts L := by
  induction L with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨m,t⟩ := row
    by_cases zero : t = 0
    · subst t
      simp only [positiveRows,List.filter_cons,decide_eq_true_eq,Nat.lt_irrefl,ite_false,counts]
      rw [show rest.filter _ = positiveRows rest from rfl,ih]
      funext i
      simp [restore]
    · have h : 0 < t := Nat.pos_of_ne_zero zero
      simp only [positiveRows,List.filter_cons,decide_eq_true_eq,h,ite_true,counts]
      rw [show rest.filter _ = positiveRows rest from rfl,ih]

def coverColor {n : ℕ} (μ : Pair n → ℕ) (D s : ℕ) : List (Fin n) ⊕ List (Row n × ℕ) :=
  match witness? μ D s with
  | some shore => Sum.inl shore
  | none => Sum.inr (positiveRows (extract column none (residualTest n s) (data μ D) (rowsFor μ s)))

variable {n : ℕ} {E : Type*} [Fintype E] (G : Multigraph (Fin n) E)
variable (μ : Pair n → ℕ) (weights : ∀ p, μ p = (G.bundle p).card)

open scoped Classical

include weights in
private theorem extract_coloring (S : Finset (Fin n)) (cover : VertexCover G S) (D : ℕ)
    (ok : G.Colorable D) :
    Model column matching (data μ D) (counts (positiveRows
      (extract column none (residualTest n S.card) (data μ D) (rowsFor μ S.card)))) := by
  rw [counts_positive]
  apply extract_spec column none _ matching (data μ D) none_column
  · intro y small
    let ν (p : Pair n) := y (some p)
    have cap (p) : ν p ≤ (G.bundle p).card := (small (some p)).trans_eq (weights p)
    obtain ⟨F,hw⟩ := residual_graph G ν cap
    let J := G.onEdges F
    have same : data ν (y none) = y := by funext p; cases p <;> rfl
    change feasible ν (y none) S.card = true ↔ _
    rw [feasible_iff J ν (fun p => (hw p).symm) S (fun e => cover e.val),
      ←model_iff_color J ν (fun p => (hw p).symm),same]
  · exact le_rfl
  · exact (model_iff_color G μ weights D).mpr ok
  · exact fun _ h => matching_of_listed h
  · exact fun _ hx _ positive => listed_of_supported μ weights S cover (live_of_model G μ weights hx positive)

include weights in
theorem bounded_cover (S : Finset (Fin n)) (cover : VertexCover G S) (D : ℕ)
    (bound : ∀ v, G.degree v ≤ D) :
    match coverColor μ D S.card with
    | .inl shore => shore.toFinset.card ≤ 3*S.card-1 ∧ ¬(G.inducedOn shore.toFinset).Colorable D
    | .inr L => G.Colorable D ∧ (∀ r ∈ L, 0 < r.2) ∧ Model column matching (data μ D) (counts L) := by
  unfold coverColor
  cases found : witness? μ D S.card with
  | some L => exact returns_witness G μ weights found
  | none =>
    have fits : degreesFit μ D := by
      apply decide_eq_true
      intro u
      calc
        _ = G.degree u := by simpa [weights,G.bundle_mk,Multigraph.multiplicity] using
              Overfull.V64.WeightedPartition.sum_multiplicity G u
        _ ≤ D := bound u
    have ok := (feasible_iff G μ weights S cover D).mp (by simp [feasible,fits,found])
    refine ⟨ok,?_,extract_coloring G μ weights S cover D ok⟩
    intro r h
    exact of_decide_eq_true (List.mem_filter.mp h).2

end Overfull.V69.Cover
