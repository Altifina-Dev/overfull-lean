import Overfull.V69QuotientColorEnlargement

/-! The first step of the decision algorithm restricts the binary pair
weights to the edges incident with the enlarged cover. A negative answer
is a certificate of noncolorability of the full graph. -/

namespace Overfull.V69.QuotientColor

open Finset Cover Overfull.V64 Extraction

variable {n : ℕ}

def starWeights (μ : Pair n → ℕ) (S : Finset (Fin n)) (p : Pair n) : ℕ :=
  if ∃ v ∈ S, v ∈ p then μ p else 0

theorem starWeights_mk (μ : Pair n → ℕ) (S : Finset (Fin n)) (u v : Fin n) :
    starWeights μ S s(u,v) = if u ∈ S ∨ v ∈ S then μ s(u,v) else 0 := by
  have eq : (∃ x ∈ S, x ∈ s(u,v)) ↔ u ∈ S ∨ v ∈ S := by
    constructor
    · rintro ⟨x,hx,h⟩
      rcases Sym2.mem_iff.mp h with rfl | rfl <;> simp [hx]
    · rintro (h|h)
      · exact ⟨u,h,Sym2.mem_mk_left ..⟩
      · exact ⟨v,h,Sym2.mem_mk_right ..⟩
  simp only [starWeights,eq]

theorem star_degree_outside (μ : Pair n → ℕ) (S : Finset (Fin n)) (u : Fin n) (hu : u ∉ S) :
    toSet (starWeights μ S) u univ = toSet μ u S := by
  simp [toSet,starWeights_mk,hu]

def starColor (μ : Pair n → ℕ) (S : Finset (Fin n)) (D : ℕ) : Option (List (Row n × ℕ)) :=
  match coverColor (starWeights μ S) D S.card with
  | .inl _ => none
  | .inr L => some L

theorem starColor_spec {E : Type*} [Fintype E] (G : Multigraph (Fin n) E)
    (μ : Pair n → ℕ) (weights : ∀ p, μ p = (G.bundle p).card) (S : Finset (Fin n)) (D : ℕ)
    (deg : ∀ u, toSet μ u univ ≤ D) :
    match starColor μ S D with
    | none => ¬G.Colorable D
    | some L => (∀ r ∈ L, 0 < r.2) ∧ Model column matching (data (starWeights μ S) D) (counts L) := by
  classical
  have le (p) : starWeights μ S p ≤ μ p := by unfold starWeights; split <;> omega
  obtain ⟨F,hw⟩ := residual_graph G (starWeights μ S) (fun p => (le p).trans_eq (weights p))
  let J := G.onEdges F
  have cover : VertexCover J S := by
    intro e
    let p := J.unorderedEnds e
    have pos : 0 < starWeights μ S p := hw p ▸ card_pos.mpr ⟨e,J.mem_bundle_iff.mpr rfl⟩
    change 0 < starWeights μ S s((J.ends e).1,(J.ends e).2) at pos
    rw [starWeights_mk] at pos
    split at pos
    · assumption
    · omega
  have bound (u) : J.degree u ≤ D := calc
    _ = ∑ v, starWeights μ S s(u,v) := by
      rw [←WeightedPartition.sum_multiplicity]
      apply sum_congr rfl
      intro v _
      simpa only [Multigraph.bundle_mk,Multigraph.multiplicity] using hw s(u,v)
    _ ≤ toSet μ u univ := sum_le_sum (fun v _ => le s(u,v))
    _ ≤ D := deg _
  have ok := bounded_cover J _ (fun p => (hw p).symm) S cover D bound
  unfold starColor
  cases h : coverColor (starWeights μ S) D S.card with
  | inl W =>
    rw [h] at ok
    intro col
    obtain ⟨c,hc⟩ := col
    have restricted : J.Colorable D := ⟨fun e => c e.val, by
      intro v e f he hf same
      exact Subtype.ext (hc he hf same)⟩
    exact ok.2 (J.colorable_inducedOn restricted W.toFinset)
  | inr L =>
    rw [h] at ok
    exact ok.2

end Overfull.V69.QuotientColor
