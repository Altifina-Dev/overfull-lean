import Overfull.V64AttachmentBounds
import Overfull.V64Endpoint

/-! Theorem 1.4(3) from the general structure at the two endpoint
orders. The bound at the unique omitted vertex uses Lemma 11.1. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Overfull.V64.Multigraph V E}

theorem endpointStructure_of_general {D r : ℕ} (hr : 0 < r) (large : 6*r < D)
    (feasible : G.Feasible D) (cap : G.MultiplicityLE r) (general : G.GeneralStructure D)
    (upper : G.order ≤ 4 * evenOrder D r hr + 2) : G.EndpointStructure D r (evenOrder D r hr) := by
  classical
  refine ⟨general,?_⟩
  intro X family S described
  obtain ⟨size,blocks⟩ := endpoint_sizes hr cap family described upper
  refine ⟨size,blocks,first_endpoint hr cap feasible family ((general.2 X family S).mpr described) described,?_⟩
  intro orderEq u hu
  refine ⟨second_endpoint_degree hr cap feasible family described orderEq hu,?_⟩
  have ord : Fintype.card V = 4 * evenOrder D r hr + 2 := orderEq
  have complement : S.1 = univ.erase u := by
    apply eq_of_subset_of_card_le
    · exact fun v hv => mem_erase.mpr ⟨fun h => hu (h ▸ hv), mem_univ _⟩
    · rw [card_erase_of_mem (mem_univ u), card_univ, size, ord]
      omega
  have incident : G.edgesBetween S.1 {u} = G.incidentEdges u := by
    ext e
    rw [complement,G.mem_edgesBetween,G.mem_incidentEdges]
    have ne := G.loopless e
    simp only [mem_erase,mem_univ,and_true,mem_singleton,Incident]
    grind
  have dis : Disjoint S.1 {u} := by simpa using hu
  have bound := described_attachment_bound hr large feasible cap family described dis (singleton_nonempty u)
  rw [incident] at bound
  change G.degree u ≤ _ at bound
  simp only [card_singleton,Nat.mul_one] at bound
  omega

end Overfull.V64.Multigraph
