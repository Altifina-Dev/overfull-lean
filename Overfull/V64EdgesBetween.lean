import Overfull.V64CutCounts

/-! Counting the copies between vertex sets, as used in the proof of
Claim 11.2 for a tight set that contains one new vertex. -/

namespace Overfull.V64

open Finset
open scoped Classical

namespace Multigraph

variable {V E : Type*} [Fintype E] (G : Multigraph V E)

theorem edgesBetween_mono_right (X : Finset V) {Y Y' : Finset V} (sub : Y ⊆ Y') :
    G.edgesBetween X Y ⊆ G.edgesBetween X Y' := by
  intro e he
  rcases G.mem_edgesBetween.mp he with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact G.mem_edgesBetween.mpr (Or.inl ⟨h1,sub h2⟩)
  · exact G.mem_edgesBetween.mpr (Or.inr ⟨sub h1,h2⟩)

/-- Copies between disjoint sets cross the first of them. -/
theorem edgesBetween_subset_boundary {X Y : Finset V} (dis : Disjoint X Y) :
    G.edgesBetween X Y ⊆ G.boundaryEdges X := by
  intro e he
  apply mem_filter.mpr
  refine ⟨mem_univ _,(G.crosses_iff_ends X e).mpr ?_⟩
  rcases G.mem_edgesBetween.mp he with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact ⟨Or.inl h1,fun both => disjoint_left.mp dis both.2 h2⟩
  · exact ⟨Or.inr h2,fun both => disjoint_left.mp dis both.1 h1⟩

/-- Copies from `X` to two disjoint sets, the first of which avoids `X`,
are different copies. -/
theorem disjoint_edgesBetween {X Y Y' : Finset V} (hXY : Disjoint X Y)
    (hYY' : Disjoint Y Y') : Disjoint (G.edgesBetween X Y) (G.edgesBetween X Y') := by
  rw [disjoint_left]
  intro e he he'
  rcases G.mem_edgesBetween.mp he with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
    rcases G.mem_edgesBetween.mp he' with ⟨k1,k2⟩ | ⟨k1,k2⟩
  · exact disjoint_left.mp hYY' h2 k2
  · exact disjoint_left.mp hXY k2 h2
  · exact disjoint_left.mp hXY k1 h1
  · exact disjoint_left.mp hYY' h1 k1

/-- Let `T` be a set with exactly `Δ` crossing copies in a `Δ`-regular
multigraph, and let `w ∈ T ⊆ U`. The copies from `T` to the rest of `U` are
at most as many as the copies from `w` to the rest of `U`: the copies that
leave `T` from `T \ {w}` are as many as those joining `T \ {w}` to `w`. -/
theorem edges_to_rest_le {D : ℕ} (reg : G.Regular D) {T U : Finset V} {w : V} (hw : w ∈ T)
    (sub : T ⊆ U) (cutT : (G.boundaryEdges T).card = D) :
    (G.edgesBetween T (U \ T)).card ≤ (G.edgesBetween {w} (U.erase w)).card := by
  have disW : Disjoint (T.erase w) {w} := by
    rw [disjoint_singleton_right]
    exact notMem_erase w T
  have union : T.erase w ∪ {w} = T := by
    rw [union_comm,← insert_eq,insert_erase hw]
  have glue := G.boundary_union disW
  rw [union,cutT,G.boundary_singleton,reg w] at glue
  have rest : Disjoint (T.erase w) (U \ T) := by
    rw [disjoint_left]
    intro v hv hu
    exact (mem_sdiff.mp hu).2 (mem_erase.mp hv).2
  have wRest : Disjoint ({w} : Finset V) (U \ T) := by
    rw [disjoint_singleton_left]
    exact fun h => (mem_sdiff.mp h).2 hw
  have inside : (G.edgesBetween (T.erase w) {w}).card +
      (G.edgesBetween (T.erase w) (U \ T)).card ≤ (G.boundaryEdges (T.erase w)).card := by
    rw [← card_union_of_disjoint (G.disjoint_edgesBetween disW wRest)]
    exact card_le_card (union_subset (G.edgesBetween_subset_boundary disW)
      (G.edgesBetween_subset_boundary rest))
  have cover : (G.edgesBetween T (U \ T)).card ≤
      (G.edgesBetween (T.erase w) (U \ T)).card + (G.edgesBetween {w} (U \ T)).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro e he
    apply mem_union.mpr
    rcases G.mem_edgesBetween.mp he with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · by_cases isW : (G.ends e).1 = w
      · exact Or.inr (G.mem_edgesBetween.mpr (Or.inl ⟨mem_singleton.mpr isW,h2⟩))
      · exact Or.inl (G.mem_edgesBetween.mpr (Or.inl ⟨mem_erase.mpr ⟨isW,h1⟩,h2⟩))
    · by_cases isW : (G.ends e).2 = w
      · exact Or.inr (G.mem_edgesBetween.mpr (Or.inr ⟨h1,mem_singleton.mpr isW⟩))
      · exact Or.inl (G.mem_edgesBetween.mpr (Or.inr ⟨h1,mem_erase.mpr ⟨isW,h2⟩⟩))
  have outside : (G.edgesBetween {w} (T.erase w)).card + (G.edgesBetween {w} (U \ T)).card ≤
      (G.edgesBetween {w} (U.erase w)).card := by
    rw [← card_union_of_disjoint (G.disjoint_edgesBetween disW.symm rest)]
    apply card_le_card
    apply union_subset
    · exact G.edgesBetween_mono_right _ (erase_subset_erase w sub)
    · apply G.edgesBetween_mono_right
      intro v hv
      exact mem_erase.mpr ⟨fun eq => (mem_sdiff.mp hv).2 (eq ▸ hw),(mem_sdiff.mp hv).1⟩
  rw [G.edgesBetween_comm {w} (T.erase w)] at outside
  omega

end Multigraph

end Overfull.V64
