import Overfull.V64GeneralClassCommonEdges
import Overfull.V64SharpPrescribedAttachments

/-! The two deleted endpoint graphs in the prescribed-attachment example
are both critical and give equality in both common-edge counts. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Overfull.V64.Multigraph V E}

theorem minimal_endpoint_deletion {D r : ℕ} (hr : 0 < r) (cap : G.MultiplicityLE r)
    (cls : G.GeneralStructure D) (size : G.order = 4*evenOrder D r hr+2) (z : V)
    (bad : ¬ (G.vertexDeletion z).Colorable D) :
    G.MinimalObstruction D (univ.erase z,G.inducedEdges (univ.erase z)) := by
  let U := (univ : Finset V).erase z
  have guard : G.NoncolorableSubgraph D (U,G.inducedEdges U) := by
    refine ⟨subset_rfl,?_⟩
    rintro ⟨c,proper⟩
    apply bad
    exact ⟨c,fun {v e f} he hf h => @proper v.val e f ((G.incident_inducedOn_iff v e).mp he)
      ((G.incident_inducedOn_iff v f).mp hf) h⟩
  obtain ⟨S,sub,minimal⟩ := exists_minimal_le_of_wellFoundedLT _ _ guard
  obtain ⟨X,family⟩ := cls.1
  have desc := (cls.2 _ family S).mp minimal
  have eq := (endpoint_sizes hr cap family desc size.le).1
  have card : U.card = 4*evenOrder D r hr+1 := by
    change (univ.erase z).card = _
    rw [card_erase_of_mem (mem_univ z),card_univ]
    change G.order-1 = _
    omega
  have vertices := eq_of_subset_of_card_le sub.1 (card.trans eq.symm).le
  have same : S = (U,G.inducedEdges U) := Prod.ext vertices (desc.1.trans (congrArg G.inducedEdges vertices))
  exact same ▸ minimal

theorem sharp_common_endpoint {D r : ℕ} (hr : 0 < r) (large : 70*r < D)
    (feasible : G.Feasible D) (cap : G.MultiplicityLE r) (bad : ¬ G.Colorable D) (cls : G.GeneralStructure D)
    (size : G.order = 4*evenOrder D r hr+2) (z w : V) (ne : z ≠ w)
    (deleted : ∀ v, v = z ∨ v = w → ¬ (G.vertexDeletion v).Colorable D)
    (value : G.inducedEdgeCount ((univ.erase z).erase w) = 2*evenOrder D r hr*D-3*r+1) :
    G.MinimalObstruction D (univ.erase z,G.inducedEdges (univ.erase z)) ∧
    G.MinimalObstruction D (univ.erase w,G.inducedEdges (univ.erase w)) ∧
    (univ : Finset V).erase z ≠ univ.erase w ∧
    G.commonCriticalEdges D = G.inducedEdges ((univ.erase z).erase w) ∧
    (G.commonCriticalEdges D).card = 2*evenOrder D r hr*D-3*r+1 ∧
    ∀ X : Fin 4 → Finset V, G.TightFamily D X →
      (G.commonCriticalEdges D \ interiorCopies (G := G) X).card = 4*D-3*r+1 := by
  classical
  have mz := minimal_endpoint_deletion hr cap cls size z (deleted z (Or.inl rfl))
  have mw := minimal_endpoint_deletion hr cap cls size w (deleted w (Or.inr rfl))
  let J := G.inducedEdges ((univ.erase z).erase w)
  let A := G.commonCriticalEdges D
  have sub : A ⊆ J := by
    intro e he
    have both := (mem_filter.mp he).2
    have hz := G.mem_inducedEdges.mp (both _ mz)
    have hw := G.mem_inducedEdges.mp (both _ mw)
    exact G.mem_inducedEdges.mpr ⟨mem_erase.mpr ⟨ne_of_mem_erase hw.1,hz.1⟩,
      mem_erase.mpr ⟨ne_of_mem_erase hw.2,hz.2⟩⟩
  obtain ⟨X,fam⟩ := cls.1
  have lb := (critical_common_edge_bounds hr large feasible cap bad cls X fam).1
  have cardJ : J.card = _ := value
  have eq : A = J := eq_of_subset_of_card_le sub (cardJ.le.trans lb)
  have total : A.card = 2*evenOrder D r hr*D-3*r+1 := (congrArg card eq).trans cardJ
  have different (h : (univ : Finset V).erase z = univ.erase w) : False :=
    notMem_erase z univ (h.symm ▸ mem_erase.mpr ⟨ne,mem_univ z⟩)
  refine ⟨mz,mw,different,eq,total,?_⟩
  intro X family
  have desc := (cls.2 _ family _).mp mz
  have sizes := (endpoint_sizes hr cap family desc size.le).2
  let q := evenOrder D r hr
  have qpos : 2 ≤ q := evenOrder_two_le D hr
  have sizeB : (univ.biUnion X).card = 4*(q-1) := by
    rw [card_biUnion (fun i _ j _ ij => family.2 i j ij)]
    simp [sizes,q]
  have book := G.interiorCopies_identity family
  rw [sizeB] at book
  let I := interiorCopies (G := G) X
  change 2*I.card+4*D = 4*(q-1)*D at book
  have subI : I ⊆ A := by
    intro e he
    apply (mem_commonCriticalEdges e).mpr
    obtain ⟨i,_,hit⟩ := mem_biUnion.mp he
    exact common_interior_edge cls family i hit
  have split := card_sdiff_add_card_eq_card subI
  have first : 4*(q-1)*D+4*D = 4*q*D := by rw [← Nat.add_mul]; congr 1
  have second : 2*(2*q*D) = 4*q*D := by ring
  change A.card = 2*q*D-3*r+1 at total
  change (A \ I).card = 4*D-3*r+1
  have qD := Nat.mul_le_mul_right D (show 4 ≤ 2*q by omega)
  omega

end Overfull.V64.Multigraph
