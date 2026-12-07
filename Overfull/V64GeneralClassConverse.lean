import Overfull.V64ApplicationsPetersen
import Overfull.V64ApplicationsCritical

/-! A described expansion is an actual noncolorable labeled subgraph. Once
the forward classification holds for a prescribed four-set family, all its
described expansions are minimal, by equality of the five remaining vertices. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E F : Type*} [Fintype E] {G : Overfull.V64.Multigraph V E}

theorem PetersenQuotient.onEdges_induced {k : ℕ} [Fintype F] {R : Overfull.V64.Multigraph PetersenVertex F}
    {U : Finset V} {X : Fin k → Finset V} {del : Option PetersenVertex}
    (quotient : G.PetersenQuotient U X R del) :
    (G.onEdges (G.inducedEdges U)).PetersenQuotient U X R del := by
  classical
  obtain ⟨π,l,blocks,rest,pairs⟩ := quotient
  refine ⟨π,l,blocks,rest,?_⟩
  intro a b ab ha hb
  refine Eq.trans ?_ (pairs a b ab ha hb)
  apply card_bij (fun (e : G.inducedEdges U) _ => e.val)
  · intro e he
    exact mem_filter.mpr ⟨e.property,(mem_filter.mp he).2⟩
  · intro e _ f _ same
    exact Subtype.ext same
  · intro e he
    have inside := (mem_filter.mp he).1
    refine ⟨⟨e,inside⟩,mem_filter.mpr ⟨?_,(mem_filter.mp he).2⟩,rfl⟩
    exact (G.onEdges _).mem_inducedEdges.mpr (G.mem_inducedEdges.mp inside)

theorem DescribedObstruction.noncolorable {D : ℕ} {X : Fin 4 → Finset V}
    (family : G.TightFamily D X) {S : Finset V × Finset E} (desc : G.DescribedObstruction D X S) :
    G.NoncolorableSubgraph D S := by
  classical
  have edges := desc.1
  refine ⟨edges.le,?_⟩
  rw [edges]
  intro color
  obtain ⟨b,R,z,obs,quotient⟩ := desc.2.2.2.2
  have preserved (i : Fin 4) : (G.onEdges (G.inducedEdges S.1)).Tight D (X i) := by
    refine ⟨(family.1 i).2.1,?_⟩
    have sub : X i ⊆ S.1 := fun v h => desc.2.2.1 (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
    have mono : G.inducedEdges (X i) ⊆ G.inducedEdges S.1 := by
      intro e he
      obtain ⟨a,b⟩ := G.mem_inducedEdges.mp he
      exact G.mem_inducedEdges.mpr ⟨sub a,sub b⟩
    rw [G.inducedEdgeCount_onEdges,inter_eq_right.mpr mono]
    exact (family.1 i).2.2
  exact obs.not_colorable_vertexDeletion z (quotient.onEdges_induced.colorable _ preserved color)

theorem generalClass_converse {D : ℕ} {X : Fin 4 → Finset V} (family : G.TightFamily D X)
    (forward : ∀ T, G.MinimalObstruction D T → G.DescribedObstruction D X T) :
    ∀ S, G.MinimalObstruction D S ↔ G.DescribedObstruction D X S := by
  classical
  intro S
  refine ⟨forward S,?_⟩
  intro desc
  obtain ⟨T,sub,minimal⟩ := exists_minimal_le_of_wellFoundedLT _ S (desc.noncolorable family)
  have small := forward T minimal
  have size {J : Finset V × Finset E} (h : G.DescribedObstruction D X J) :
      J.1.card = 5 + (univ.biUnion X).card := by
    have add := card_sdiff_add_card (t := univ.biUnion X) (s := J.1)
    rw [union_eq_left.mpr h.2.2.1,h.2.2.2.1] at add
    exact add.symm
  have vertices : T.1 = S.1 := eq_of_subset_of_card_le sub.1 ((size desc).trans (size small).symm).le
  have edges : T.2 = S.2 := small.1.trans ((congrArg G.inducedEdges vertices).trans desc.1.symm)
  exact (Prod.ext vertices edges : T = S) ▸ minimal

end Overfull.V64.Multigraph
