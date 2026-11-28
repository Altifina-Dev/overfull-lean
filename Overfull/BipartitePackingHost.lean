import Overfull.PalettePackingWeights

/-! Unordered palette triangles agree with the two-shore construction,
including when the two shores have different cardinalities. -/

namespace Overfull.PalettePacking
open Finset SimpleGraph SparsePaletteWeights BipartiteWeights
open scoped Classical

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
  (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj] (P : A ⊕ B → Finset C)

abbrev across := fun (a : A) (b : B) => G.Adj (.inl a) (.inr b)

def pairEdge (e : Edge (across G)) : G.edgeSet :=
  ⟨s(.inl e.val.1,.inr e.val.2),G.mem_edgeSet.mpr e.property⟩

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableRel G.Adj] in
theorem pairEdge_bijective (left : ∀ a b : A, ¬G.Adj (.inl a) (.inl b))
    (right : ∀ a b : B, ¬G.Adj (.inr a) (.inr b)) : Function.Bijective (pairEdge G) := by
  constructor
  · intro e f eq
    rcases Sym2.eq_iff.mp (congrArg Subtype.val eq) with h|h
    · exact Subtype.ext (Prod.ext (Sum.inl.inj h.1) (Sum.inr.inj h.2))
    · cases h.1
  · intro e
    obtain ⟨⟨x,y⟩,eq⟩ := Sym2.mk_surjective e.val
    have he := e.property
    rw [← eq] at he
    rcases x with a|b <;> rcases y with a'|b'
    · exact (left _ _ (G.mem_edgeSet.mp he)).elim
    · exact ⟨⟨(a,b'),G.mem_edgeSet.mp he⟩,Subtype.ext eq⟩
    · exact ⟨⟨(a',b),(G.mem_edgeSet.mp he).symm⟩,Subtype.ext ((Sym2.eq_swap ..).trans eq)⟩
    · exact (right _ _ (G.mem_edgeSet.mp he)).elim

omit [DecidableEq A] [DecidableEq B] in
theorem common_iff (e : Edge (across G)) (c : C) :
    c∈OrdinaryWeights.allowed G P (pairEdge G e) ↔ c∈common (across G) P e := by
  have h := allowed_iff G P (pairEdge G e,c)
  change ((pairEdge G e,c)∈allowedTiles G P ↔ _) at h
  simpa [allowedTiles,pairEdge,common,Sym2.mem_iff] using h

/-- Reindexing the bipartite weights produces exactly the per-incidence
identities used by the ordinary packing interface. -/
theorem fractional_of_bipartite (left : ∀ a b : A, ¬G.Adj (.inl a) (.inl b))
    (right : ∀ a b : B, ¬G.Adj (.inr a) (.inr b))
    (frac : BipartiteFractional (across G) P) : OrdinaryFractional G P := by
  classical
  let f := Equiv.ofBijective (pairEdge G) (pairEdge_bijective G left right)
  obtain ⟨w,rows,cols,bounds⟩ := frac
  refine ⟨fun e c => w (f.symm e) c,?_,?_,?_⟩
  · intro e
    obtain ⟨x,rfl⟩ := f.surjective e
    simp only [Equiv.symm_apply_apply]
    exact ⟨(rows x).1,fun c h => (rows x).2 _ (mt (common_iff G P x c).mpr h)⟩
  · intro v c hc
    rw [OrdinaryWeights.star,Finset.sum_filter,← f.sum_comp]
    simp only [Equiv.symm_apply_apply]
    cases v with
    | inl a =>
      simpa [f,pairEdge,edgesAt,BipartiteWeights.star,Finset.sum_filter,Sym2.mem_iff,eq_comm] using cols (.inl a) c hc
    | inr b =>
      simpa [f,pairEdge,edgesAt,BipartiteWeights.star,Finset.sum_filter,Sym2.mem_iff,eq_comm] using cols (.inr b) c hc
  · intro e c hc
    obtain ⟨x,rfl⟩ := f.surjective e
    simpa only [Equiv.symm_apply_apply] using bounds x c ((common_iff G P x c).mp hc)

end Overfull.PalettePacking
