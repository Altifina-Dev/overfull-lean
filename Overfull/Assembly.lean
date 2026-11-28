import Overfull.Completion

/-! Extending over the original edges in §§2.2 and 6.1. The pieces are
embedded graphs. Their edges cover the host and palettes are disjoint
where two different pieces meet. -/

namespace Overfull

theorem colorable_of_palette_cover {V I : Type*} {W : I → Type*} {d : ℕ}
    (G : SimpleGraph V) (H : ∀ i, SimpleGraph (W i))
    (inc : ∀ i, SimpleGraph.Copy (H i) G)
    (covers : ∀ e : G.edgeSet, ∃ i a, (inc i).toLineGraphEmbedding a = e)
    (P : ∀ i, W i → Set (Fin d))
    (apart : ∀ i j, i ≠ j → ∀ u v, inc i u = inc j v → Disjoint (P i u) (P j v))
    (localExists : ∀ i, ∃ f : (H i).lineGraph.Coloring (Fin d), Realizes (H i) (P i) f) :
    G.lineGraph.Colorable d := by
  classical
  choose f legal using localExists
  have compatible (i j : I) (a : (H i).edgeSet) (b : (H j).edgeSet)
      (adj : G.lineGraph.Adj ((inc i).toLineGraphEmbedding a) ((inc j).toLineGraphEmbedding b)) :
      f i a ≠ f j b := by
    by_cases h : i = j
    · subst j
      exact (f i).valid ((inc i).toLineGraphEmbedding.map_rel_iff.mp adj)
    · obtain ⟨_, v, hv, hw⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp adj
      change v ∈ a.val.map (inc i) at hv
      change v ∈ b.val.map (inc j) at hw
      obtain ⟨x, hx, hi⟩ := Sym2.mem_map.mp hv
      obtain ⟨y, hy, hj⟩ := Sym2.mem_map.mp hw
      have h₁ := (legal i x (f i a)).mpr ⟨a, hx, rfl⟩
      have h₂ := (legal j y (f j b)).mpr ⟨b, hy, rfl⟩
      intro eqColor
      exact Set.disjoint_left.mp (apart i j h x y (hi.trans hj.symm)) h₁ (eqColor ▸ h₂)
  choose i original image using covers
  refine ⟨SimpleGraph.Coloring.mk (fun e => f (i e) (original e)) ?_⟩
  intro e e' h
  exact compatible _ _ _ _ (by simpa only [image] using h)

/-- The extension step using the *uniform* constants of Theorem 2.3. A
piece with a supplied coloring can serve as the boundary. Every other
piece has to meet the full walk and palette hypotheses. -/
theorem extend_from_prescribedPaletteTheorem (palette : PrescribedPaletteTheorem)
    {b : ℝ} (hb : 0 < b) {L : ℕ} (odd : Odd L) (length : 3 ≤ L) :
    ∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ {V I : Type} {d : ℕ}
      (G : SimpleGraph V) (n : I → ℕ) (H : ∀ i, SimpleGraph (Fin (n i)))
      [∀ i, DecidableRel (H i).Adj] (inc : ∀ i, SimpleGraph.Copy (H i) G)
      (shape : ∀ i, CoreShape (Fin (n i))) (P : ∀ i, Fin (n i) → Finset (Fin d)),
      (∀ e : G.edgeSet, ∃ i a, (inc i).toLineGraphEmbedding a = e) →
      (∀ i j, i ≠ j → ∀ u v, inc i u = inc j v →
        Disjoint (P i u : Set (Fin d)) (P j v : Set (Fin d))) →
      (∀ i, (∃ f : (H i).lineGraph.Coloring (Fin d), Realizes (H i) (fun v => ↑(P i v)) f) ∨
        CompletionHypotheses b η L m₀ d (H i) (shape i) (P i)) → G.lineGraph.Colorable d := by
  obtain ⟨η, hη, m₀, hm, finish⟩ := palette b hb L odd length
  refine ⟨η, hη, m₀, hm, ?_⟩
  intro V I d G n H inst inc shape P covers apart prepare
  apply colorable_of_palette_cover G H inc covers (fun i v => ↑(P i v)) apart
  intro i
  rcases prepare i with h | h
  · exact h
  · exact finish (n i) d (H i) (shape i) (P i) h

end Overfull
