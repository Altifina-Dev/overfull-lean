import Overfull.UnifiedBoundary

/-! The cut hypotheses on the original graph hold for either side
of the cut in the graph with private leaves. -/

namespace Overfull.BoundaryApplication

open Finset SimpleGraph
open scoped Classical

variable {n d k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (part : Fin n → Option (Fin k))

/-- All private leaves belong to one part. If it is included in the
shore, the complementary original vertices form the shore to which the
original odd-set inequality applies. -/
theorem initial_cut_tests {α : ℝ} (h : BoundaryRepairData (d := d) α G part)
    (W : Finset (LeafVertices fun v => d-G.degree v)) (S : Finset (Fin n)) (leaf : Bool)
    (original : ∀ x, Sum.inl x ∈ W ↔ x∈S)
    (leaves : ∀ l, Sum.inr l ∈ W ↔ leaf=true) (whole : WholeParts part S) :
    let target := S.card + if leaf then n else 0
    let cut := graphCutEdges (boundaryGraph G d part) W
    (target%2=1 → d≤cut.card) ∧
      (target%2=0 → ∀ v, 2*(cut.filter fun e => v∈e).card≤cut.card) := by
  classical
  cases leaf with
  | false =>
    have eq : W=originalLift S := by
      ext v
      cases v with
      | inl x => simpa [originalLift] using original x
      | inr l => simpa [originalLift] using leaves l
    rw [eq]
    obtain ⟨odd,even⟩ := h.cuts S whole
    exact ⟨fun h => odd (Nat.odd_iff.mpr (by simpa using h)),
      fun h => even (Nat.even_iff.mpr (by simpa using h))⟩
  | true =>
    have eq : Wᶜ=originalLift Sᶜ := by
      ext v
      cases v with
      | inl x => simp [originalLift,original x]
      | inr l => simp [originalLift,(leaves l).mpr rfl]
    have same : graphCutEdges (boundaryGraph G d part) W =
        graphCutEdges (boundaryGraph G d part) (originalLift Sᶜ) := by
      rw [←eq,cut_compl]
    have whole' : WholeParts part Sᶜ := by
      intro i u v hu hv
      simp [whole i u v hu hv]
    obtain ⟨odd,even⟩ := h.cuts Sᶜ whole'
    have card := card_compl S
    rw [Fintype.card_fin] at card
    have bounded := S.card_le_univ.trans_eq (Fintype.card_fin _)
    dsimp only
    rw [same]
    exact ⟨fun h => odd (Nat.odd_iff.mpr (by change (S.card+n)%2=1 at h; omega)),
      fun h => even (Nat.even_iff.mpr (by change (S.card+n)%2=0 at h; omega))⟩

end Overfull.BoundaryApplication
