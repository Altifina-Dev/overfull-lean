import Overfull.V64GeneralClass

/-! The edge deletion criterion in Proposition 11.6 holds for individually
labeled copies. The four prescribed interiors always supply such copies. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Overfull.V64.Multigraph V E}

theorem colorable_erase_iff_every_minimal {D : ℕ} (e : E) :
    (G.onEdges (univ.erase e)).Colorable D ↔ ∀ S, G.MinimalObstruction D S → e ∈ S.2 := by
  classical
  constructor
  · intro color S minimal
    by_contra absent
    have sub : S.2 ⊆ univ.erase e :=
      fun f hf => mem_erase.mpr ⟨fun eq => absent (eq ▸ hf),mem_univ f⟩
    exact minimal.prop.2 (G.colorable_onEdges_mono sub color)
  · intro hit
    by_contra bad
    have restricted : G.NoncolorableSubgraph D (univ,univ.erase e) := by
      exact ⟨fun f _ => G.mem_inducedEdges.mpr ⟨mem_univ _,mem_univ _⟩,bad⟩
    obtain ⟨S,sub,minimal⟩ := exists_minimal_le_of_wellFoundedLT _ _ restricted
    exact notMem_erase e univ (sub.2 (hit S minimal))

theorem common_interior_edge {D : ℕ} (cls : G.GeneralStructure D) {X : Fin 4 → Finset V}
    (family : G.TightFamily D X) (i : Fin 4) {e : E} (he : e ∈ G.inducedEdges (X i)) :
    (G.onEdges (univ.erase e)).Colorable D := by
  apply (colorable_erase_iff_every_minimal e).mpr
  intro S minimal
  have described := (cls.2 _ family S).mp minimal
  rw [described.1]
  have sub : X i ⊆ S.1 := fun v h => described.2.2.1 (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
  obtain ⟨a,b⟩ := G.mem_inducedEdges.mp he
  exact G.mem_inducedEdges.mpr ⟨sub a,sub b⟩

theorem exists_colorable_edge_deletion {D : ℕ} (hd : 0 < D) (cls : G.GeneralStructure D) :
    ∃ e : E, (G.onEdges (univ.erase e)).Colorable D := by
  obtain ⟨X,family⟩ := cls.1
  obtain ⟨size,_,tight⟩ := family.1 0
  have positive : 0 < (G.inducedEdges (X 0)).card := by
    have pos := Nat.mul_pos hd (show 0 < (X 0).card-1 by omega)
    change 2*(G.inducedEdges (X 0)).card = _ at tight
    omega
  obtain ⟨e,he⟩ := card_pos.mp positive
  exact ⟨e,common_interior_edge cls family 0 he⟩

end Overfull.V64.Multigraph
