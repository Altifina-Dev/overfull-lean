import Overfull.V64CoreDegrees

/-! First step of the coloring alternative in the proof of Theorem 6.1:
the boundary coloring extends greedily to the copies inside the two parts
of the bipartite cores, and every color still misses an even number of
vertices of each core. -/

namespace Overfull.V64

open Finset
open scoped Classical

namespace CoreLabels

variable {V E : Type} [Fintype V] [Fintype E] {k : ℕ} (c : CoreLabels V k) (G : Multigraph V E)

/-- The coloring `J'` of the manuscript: proper on the outer copies, every
color present at every exceptional vertex, and every color missing at an
even number of vertices of each core. -/
structure OuterColoring (D : ℕ) (col : E → Fin D) : Prop where
  proper : G.ProperOn (c.outerCopies G) col
  saturated : ∀ v, c.part v = none → ∀ a, ∃ e ∈ c.outerCopies G, G.Incident v e ∧ col e = a
  parity : ∀ i a, Even (univ.filter fun v => c.part v = some i ∧
    ¬ ∃ e ∈ c.outerCopies G, G.Incident v e ∧ col e = a).card

theorem exists_outerColoring {D : ℕ} (hD : 0 < D)
    (room : ∀ e ∈ c.outerCopies G \ G.boundaryCopies c.part,
      ((c.outerCopies G).filter (G.Incident (G.ends e).1)).card +
        ((c.outerCopies G).filter (G.Incident (G.ends e).2)).card ≤ D + 1)
    (coloring : G.BoundaryColoring D c.part) : ∃ col : E → Fin D, c.OuterColoring G D col := by
  obtain ⟨c₀,proper₀,covers₀,parity₀⟩ := coloring
  let J := G.boundaryCopies c.part
  let O := c.outerCopies G
  let total : E → Fin D := fun e => if h : e ∈ J then c₀ ⟨e,h⟩ else ⟨0,hD⟩
  have totalOn (e : E) (h : e ∈ J) : total e = c₀ ⟨e,h⟩ := by
    simp only [total,dite_eq_left h]
  have properJ : G.ProperOn J total := by
    intro v e f he hf ie i same
    rw [totalOn e he,totalOn f hf] at same
    exact congrArg Subtype.val (proper₀ (e := ⟨e,he⟩) (f := ⟨f,hf⟩) ie i same)
  obtain ⟨col,proper,agree⟩ := G.greedy_extension (c.boundary_subset_outer G) total properJ room
  have onJ (e : E) (h : e ∈ J) : col e = c₀ ⟨e,h⟩ := (agree e h).trans (totalOn e h)
  refine ⟨col,proper,?_,?_⟩
  · intro v hv a
    obtain ⟨e,inc,color⟩ := covers₀ v hv a
    exact ⟨e.val,c.boundary_subset_outer G e.property,inc,(onJ e.val e.property).trans color⟩
  · intro i a
    let S : Finset V := univ.filter fun v => c.part v = some i
    have inner : ∀ e ∈ O \ J, ((G.ends e).1 ∈ S ∨ (G.ends e).2 ∈ S) →
        ((G.ends e).1 ∈ S ∧ (G.ends e).2 ∈ S) := by
      intro e he meets
      have notBoundary : e ∉ J := (mem_sdiff.mp he).2
      have same : ∃ j, c.part (G.ends e).1 = some j ∧ c.part (G.ends e).2 = some j := by
        by_contra none
        exact notBoundary (mem_filter.mpr ⟨mem_univ _,none⟩)
      obtain ⟨j,h1,h2⟩ := same
      have ji : j = i := by
        rcases meets with h | h
        · exact Option.some.inj (h1.symm.trans (mem_filter.mp h).2)
        · exact Option.some.inj (h2.symm.trans (mem_filter.mp h).2)
      rw [ji] at h1 h2
      exact ⟨mem_filter.mpr ⟨mem_univ _,h1⟩,mem_filter.mpr ⟨mem_univ _,h2⟩⟩
    have par : (G.coveredIn O col a S).card % 2 = (G.coveredIn J col a S).card % 2 :=
      G.coveredIn_parity (c.boundary_subset_outer G) col proper a S inner
    have missOuter : (univ.filter fun v => c.part v = some i ∧
        ¬ ∃ e ∈ O, G.Incident v e ∧ col e = a) = S \ G.coveredIn O col a S := by
      ext v
      rw [mem_filter,mem_sdiff,G.mem_coveredIn]
      constructor
      · rintro ⟨_,pv,none⟩
        exact ⟨mem_filter.mpr ⟨mem_univ _,pv⟩,fun h => none h.2⟩
      · rintro ⟨vS,none⟩
        exact ⟨mem_univ _,(mem_filter.mp vS).2,fun h => none ⟨vS,h⟩⟩
    have missBoundary : (univ.filter fun v => c.part v = some i ∧
        ¬ ∃ e : J, (G.boundaryGraph c.part).Incident v e ∧ c₀ e = a) =
        S \ G.coveredIn J col a S := by
      ext v
      rw [mem_filter,mem_sdiff,G.mem_coveredIn]
      constructor
      · rintro ⟨_,pv,none⟩
        refine ⟨mem_filter.mpr ⟨mem_univ _,pv⟩,fun h => none ?_⟩
        obtain ⟨_,e,he,inc,color⟩ := h
        exact ⟨⟨e,he⟩,inc,(onJ e he).symm.trans color⟩
      · rintro ⟨vS,none⟩
        refine ⟨mem_univ _,(mem_filter.mp vS).2,fun h => none ⟨vS,?_⟩⟩
        obtain ⟨e,inc,color⟩ := h
        exact ⟨e.val,e.property,inc,(onJ e.val e.property).trans color⟩
    have evenBoundary := parity₀ i a
    rw [missBoundary] at evenBoundary
    change Even (univ.filter fun v => c.part v = some i ∧
      ¬ ∃ e ∈ O, G.Incident v e ∧ col e = a).card
    rw [missOuter]
    have subO : G.coveredIn O col a S ⊆ S := G.coveredIn_subset O col a S
    have subJ : G.coveredIn J col a S ⊆ S := G.coveredIn_subset J col a S
    rw [card_sdiff_of_subset subO]
    rw [card_sdiff_of_subset subJ] at evenBoundary
    have leO := card_le_card subO
    have leJ := card_le_card subJ
    obtain ⟨t,ht⟩ := evenBoundary
    exact ⟨(S.card - (G.coveredIn O col a S).card)/2,by omega⟩

end CoreLabels

end Overfull.V64
