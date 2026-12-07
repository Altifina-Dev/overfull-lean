import Overfull.V64BoundaryAdmissible

/-! The uncolored remainder `H` of the augmented quotient is admissible, and
zero slack in `H` implies zero slack in `Q` (TeX lines 2505–2520). "An edge
cut of size at most `3δΔ/θ` has no auxiliary type, since a whole type has
`Δ` edges and `3δ/θ < 1`. No retained sample uses an edge of such a cut, by
the discard rule above. A record specifies the labels at both ends of each
edge, so its realized color class also avoids the cut. Every edge of the cut
therefore remains in `H`." -/

namespace Overfull.V64

open Finset ContractCircuit Forbidden
open scoped Classical

/-- Membership in an image, for any way of deciding equality. -/
theorem mem_image_inst {α β : Type*} {d : DecidableEq β} {f : α → β} {s : Finset α} {b : β} :
    b ∈ s.image f ↔ ∃ a ∈ s, f a = b := mem_image

namespace BoundaryData

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {k : ℕ}
  {part : V → Option (Fin k)} {a : ℝ} {D : ℕ} {S : BoundaryData G part a D}
  {paths : List (Σ x y : G.CombinedLabel part a D, (Crossings.recordGraph S.T₀).Walk x y)}
  {r : ℕ}

/-- Every edge of a small edge cut of `Q` remains in `H`. -/
theorem Valid.small_cut (h : S.Valid r) (hD : 0 < D) (side : G.CombinedLabel part a D → Bool)
    (small : ((univ.filter
      (Crossing (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) side)).card : ℝ) ≤
        3 * (Crossings.deltaOf S.β * D) / Crossings.thetaOf S.β)
    (e : ↥S.crossing ⊕ PairType paths × Fin D)
    (c : Crossing (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) side e) :
    e ∈ S.remainder paths := by
  have θpos := h.theta_pos
  have θle := h.theta_le
  have Dpos : (0 : ℝ) < D := by exact_mod_cast hD
  rcases e with f | ⟨t,n⟩
  · rw [inl_mem_remainder]
    intro col hc
    rcases hrec : S.recOf col with _ | T
    · rw [h.coloring.system.blank col hrec] at hc
      exact notMem_empty _ hc
    · have real := h.coloring.system.realizes col T hrec
      obtain ⟨i,hi,rec⟩ := h.coloring.occurs col T hrec
      have kept := h.coloring.kept i hi
      have entry : Crossings.category (G.detachedBoundary part a D) S.final S.W f.val ∈
          Crossings.recordOf (G.detachedBoundary part a D) S.final S.W (S.keep i) := by
        rw [rec,← real.image]
        exact mem_image_inst.mpr ⟨f.val,hc,rfl⟩
      obtain ⟨e',he',same⟩ := mem_image_inst.mp entry
      have cut : Crossings.InCut (G.detachedBoundary part a D) S.final
          (univ.filter fun j => side j = true) e' := by
        rw [Crossings.inCut_iff_category _ _ S.W,same,← Crossings.inCut_iff_category _ _ S.W]
        exact (crossing_real_iff side f).mp c
      have large := Crossings.large_cut_of_not_discards (Crossings.mem_retained.mp hi)
        (kept.sub he') cut
      obtain ⟨Z,hZ⟩ : ∃ Z : Finset (↥S.crossing ⊕ PairType paths × Fin D),
          Z = univ.filter fun x => ∃ g : ↥S.crossing, x = Sum.inl g ∧
            Crossings.InCut (G.detachedBoundary part a D) S.final
              (univ.filter fun j => side j = true) g.val := ⟨_,rfl⟩
      have zc := card_real_set (S := S) (paths := paths)
        (fun e => Crossings.InCut (G.detachedBoundary part a D) S.final
          (univ.filter fun j => side j = true) e) (fun e he => he.crossing) Z (fun x => by
            rw [hZ,mem_filter]
            exact and_iff_right (mem_univ _))
      have lc : (Crossings.labelCut (G.detachedBoundary part a D) S.final
          (univ.filter fun j => side j = true)).card = Z.card := by
        rw [zc]
        unfold Crossings.labelCut
        exact card_filter_inst _ _
      have sub : Z ⊆ univ.filter
          (Crossing (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) side) := by
        intro x hx
        rw [hZ] at hx
        obtain ⟨g,rfl,gcut⟩ := (mem_filter.mp hx).2
        exact mem_filter.mpr ⟨mem_univ _,(crossing_real_iff side g).mpr gcut⟩
      have le := card_le_card sub
      rw [← lc] at le
      have cast : ((Crossings.labelCut (G.detachedBoundary part a D) S.final
          (univ.filter fun j => side j = true)).card : ℝ) ≤
          ((univ.filter (Crossing (S.crossingGraph.augmentedQuotient S.final
            (pairOf paths) D) side)).card : ℝ) := by exact_mod_cast le
      have assoc : 3 * Crossings.deltaOf S.β * D / Crossings.thetaOf S.β =
          3 * (Crossings.deltaOf S.β * D) / Crossings.thetaOf S.β := by rw [mul_assoc]
      linarith
  · exfalso
    have all : D ≤ (univ.filter
        (Crossing (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) side)).card := by
      have sub : (univ : Finset (Fin D)).map
          ⟨fun n' => (Sum.inr (t,n') : ↥S.crossing ⊕ PairType paths × Fin D),
            fun _ _ eq => (Prod.mk.inj (Sum.inr.inj eq)).2⟩ ⊆
          univ.filter
            (Crossing (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) side) := by
        intro x hx
        obtain ⟨n',_,eq⟩ := mem_map.mp hx
        have same : Sum.inr (t,n') = x := eq
        rw [← same]
        exact mem_filter.mpr ⟨mem_univ _,c⟩
      have cc := card_le_card sub
      rw [card_map,card_univ,Fintype.card_fin] at cc
      exact cc
    have cast : (D : ℝ) ≤ ((univ.filter
        (Crossing (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) side)).card :
          ℝ) := by exact_mod_cast all
    have bound : 3 * (Crossings.deltaOf S.β * D) / Crossings.thetaOf S.β < D := by
      unfold Crossings.deltaOf
      rw [div_lt_iff₀ θpos]
      have key : 0 < Crossings.thetaOf S.β * D * (1 - 3 * Crossings.thetaOf S.β / 1000) :=
        mul_pos (mul_pos θpos Dpos) (by linarith)
      nlinarith [key]
    linarith

/-- Part 1 of the completion: the remainder `H` is admissible, and a
forbidden part with zero slack on an edge cut in `H` has zero slack in `Q`. -/
theorem Valid.remainder_admissible (h : S.Valid r) (hD : 0 < D)
    (distinct : ∀ P ∈ paths, P.1 ≠ P.2.1)
    (oddEnd : ∀ j, S.parity j = 1 → ∃! P, P ∈ paths ∧ (j = P.1 ∨ j = P.2.1))
    (ends : ∀ P ∈ paths, S.parity P.1 = 1 ∧ S.parity P.2.1 = 1) :
    Admissible (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D)
        (S.remainder paths).val ∧
      ∀ side p, slack (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D)
          (S.remainder paths).val side
          (portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p) = 0 →
        slack (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) univ.val side
          (portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p) = 0 := by
  have θpos := h.theta_pos
  have δpos : 0 < Crossings.deltaOf S.β :=
    Crossings.deltaMin_pos.trans_le h.selection.delta_ge
  have Dpos : (0 : ℝ) < D := by exact_mod_cast hD
  exact admissible_remainder _ (S.remainder paths) θpos (mul_pos δpos Dpos)
    (S.SpecialPort paths) (h.quotient_admissible hD distinct oddEnd ends)
    (fun side p sp => h.special_slack hD distinct oddEnd ends sp side)
    (fun p nsp => h.other_small nsp)
    (fun side => cut_retention _ (S.remainder paths) (S.cutClass paths)
      (fun side e e' same c => cutClass_whole side e e' same c)
      (fun κ => h.class_retained κ) side)
    (fun side small e c => h.small_cut hD side small e c)

end BoundaryData

end Overfull.V64
