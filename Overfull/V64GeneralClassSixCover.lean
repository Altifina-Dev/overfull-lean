import Overfull.V64GeneralClassPackingFamily
import Overfull.V64CriticalOverfullFactors

/-! Six indexed matchings covering each edge twice give an edge coloring
with four colors. Two incident copies cannot use a common matching index. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} {G : Overfull.V64.Multigraph V E}

private def pairColor (S : Finset (Fin 6)) : Fin 4 :=
  if 0 ∈ S then 0 else if 1 ∈ S then 1 else if 2 ∈ S then 2 else 3

theorem four_colors_of_six_cover (cover : G.MatchingCover 2 6) : G.Colorable 4 := by
  obtain ⟨M,matching,twice⟩ := cover
  let S (e : E) := univ.filter (fun i => e ∈ M i)
  have intersects : ∀ A B : Finset (Fin 6), A.card = 2 → B.card = 2 → pairColor A = pairColor B →
      ∃ j, j ∈ A ∧ j ∈ B := by decide +kernel
  refine ⟨fun e => pairColor (S e),?_⟩
  intro v e f he hf same
  obtain ⟨j,hj,hk⟩ := intersects (S e) (S f) (twice e) (twice f) same
  exact matching j (mem_filter.mp hj).2 (mem_filter.mp hk).2 he hf

theorem PartitionsComplement.colorable_of_remainder {k d : ℕ} {F : Finset E} {M : Fin k → Finset E}
    (partition : G.PartitionsComplement F M) (colorable : (G.onEdges F).Colorable d) : G.Colorable (d+k) := by
  classical
  obtain ⟨c,proper⟩ := colorable
  have choose (e : E) (he : e ∉ F) : ∃ i, e ∈ M i := (partition.2.2.2 e).resolve_left he
  let color (e : E) : Fin d ⊕ Fin k := if h : e ∈ F then Sum.inl (c ⟨e,h⟩) else Sum.inr (choose e h).choose
  let number := finSumFinEquiv (m := d) (n := k)
  refine ⟨number ∘ color,?_⟩
  intro v e f he hf eq
  have same := number.injective eq
  by_cases a : e ∈ F <;> by_cases b : f ∈ F
  · have eqc : c ⟨e,a⟩ = c ⟨f,b⟩ := by simpa [color,a,b] using same
    exact congrArg Subtype.val (@proper v ⟨e,a⟩ ⟨f,b⟩ he hf eqc)
  · simp [color,a,b] at same
  · simp [color,a,b] at same
  · have index : (choose e a).choose = (choose f b).choose := by simpa [color,a,b] using same
    exact partition.1 _ (index ▸ (choose e a).choose_spec) (choose f b).choose_spec he hf

theorem cubic_remainder_of_six_cover [Fintype E] {D : ℕ} (size : 3 ≤ D) (bad : ¬ G.Colorable D)
    {F : Finset E} {M : Fin (D-3) → Finset E} (partition : G.PartitionsComplement F M)
    (cover : (G.onEdges F).MatchingCover 2 6) :
    (G.onEdges F).Feasible 3 ∧ (G.onEdges F).chromaticIndex = 4 := by
  have upper := (G.onEdges F).chromaticIndex_le_of_colorable (four_colors_of_six_cover cover)
  refine ⟨(G.onEdges F).feasible_of_matchingCover (t := 2) (by decide) cover,?_⟩
  by_contra! h
  have low := (G.onEdges F).colorable_of_chromaticIndex_le (show (G.onEdges F).chromaticIndex ≤ 3 by omega)
  apply bad
  simpa only [show 3+(D-3) = D by omega] using partition.colorable_of_remainder low

end Overfull.V64.Multigraph
