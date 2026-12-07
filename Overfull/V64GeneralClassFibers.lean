import Overfull.V64ApplicationsPetersen

/-! The quotient of an arbitrary induced shore containing the prescribed
four sets. Each remaining vertex retains its own quotient label. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V : Type*}

theorem four_family_projection (U : Finset V) (X : Fin 4 → Finset V)
    (apart : ∀ i j, i ≠ j → Disjoint (X i) (X j)) (inside : univ.biUnion X ⊆ U) :
    ∃ π : U → Fin 4 ⊕ ↥(U \ univ.biUnion X : Finset V),
      (∀ i, originalVertices U (vertexFiber π (.inl i)) = X i) ∧
      ∀ w : ↥(U \ univ.biUnion X : Finset V), vertexFiber π (.inr w) = {⟨w.val,(mem_sdiff.mp w.property).1⟩} := by
  classical
  let B := univ.biUnion X
  have covers (v : V) (h : v ∈ B) : ∃ i, v ∈ X i := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact ⟨i,hi⟩
  let π (v : U) : Fin 4 ⊕ ↥(U \ B : Finset V) := if h : v.val ∈ B then .inl (covers v.val h).choose
    else .inr ⟨v.val,mem_sdiff.mpr ⟨v.property,h⟩⟩
  have inSet (v : U) (i : Fin 4) : π v = .inl i ↔ v.val ∈ X i := by
    by_cases inB : v.val ∈ B
    · have choose := (covers v.val inB).choose_spec
      simp only [π,dite_eq_left inB,Sum.inl.injEq]
      constructor
      · intro same
        exact same ▸ choose
      · intro hit
        by_contra ne
        exact disjoint_left.mp (apart _ _ ne) choose hit
    · simp [π,inB]
      exact fun hit => inB (mem_biUnion.mpr ⟨i,mem_univ _,hit⟩)
  refine ⟨π,?_,?_⟩
  · intro i
    ext v
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩ := mem_map.mp h
      exact (inSet u i).mp (mem_vertexFiber.mp hu)
    · intro h
      have vu : v ∈ U := inside (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
      exact mem_map.mpr ⟨⟨v,vu⟩,mem_vertexFiber.mpr ((inSet _ i).mpr h),rfl⟩
  · intro w
    ext v
    rw [mem_vertexFiber,mem_singleton,Subtype.ext_iff]
    obtain ⟨wu,wb⟩ := mem_sdiff.mp w.property
    by_cases inB : v.val ∈ B
    · simp [π,inB]
      exact fun same => wb (same ▸ inB)
    · simp [π,inB,Subtype.ext_iff]

end Overfull.V64.Multigraph
