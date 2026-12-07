import Overfull.V64SharpTrim

/-! Internal edge counts on the complements of one or two vertices. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] (G : Overfull.V64.Multigraph V E)

theorem edgeCount_erase_add_degree (z : V) :
    G.inducedEdgeCount (univ.erase z) + G.degree z = Fintype.card E := by
  have eq : G.inducedEdges (univ.erase z) = univ \ G.incidentEdges z := by
    ext e
    simp [Incident,eq_comm (a := z)]
  have card := card_sdiff_add_card_eq_card (subset_univ (G.incidentEdges z))
  rw [← eq,card_univ] at card
  exact card

theorem tight_erase_of_even_regular (z : V) {d : ℕ} (reg : G.Regular d) (even : Even G.order) :
    G.Tight d (univ.erase z) := by
  obtain ⟨k,hk⟩ := even
  have positive : 0 < G.order := Fintype.card_pos_iff.mpr ⟨z⟩
  have size : (univ.erase z).card = G.order-1 := by simp [order]
  have total : G.order*d = 2*Fintype.card E := by
    have weight (v : V) : G.degree v = d := reg v
    simpa [order,weight] using G.sum_degree
  have count := G.edgeCount_erase_add_degree z
  rw [reg] at count
  refine ⟨⟨k-1,by omega⟩, ?_⟩
  have expand : d*(G.order-2) + 2*d = G.order*d := by
    rw [Nat.mul_comm d,← Nat.add_mul]
    congr 1
    omega
  rw [size]
  have sub : G.order-1-1 = G.order-2 := by omega
  rw [sub]
  omega

theorem edgeCount_erase_two (a b : V) (ne : a ≠ b) :
    G.inducedEdgeCount ((univ.erase a).erase b) + G.degree a + G.degree b =
      Fintype.card E + G.multiplicity a b := by
  classical
  let A := G.incidentEdges a
  let B := G.incidentEdges b
  have eq : G.inducedEdges ((univ.erase a).erase b) = univ \ (A ∪ B) := by
    ext e
    simp only [mem_inducedEdges,mem_erase,mem_univ,and_true,mem_sdiff,mem_union,true_and,A,B,mem_incidentEdges,Incident]
    grind
  have inter : A ∩ B = G.parallelEdges a b := by
    ext e
    simp [A,B,parallelEdges,joins_iff_incident_distinct,ne]
  have inside := card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
  rw [← eq,card_univ] at inside
  have together := card_union_add_card_inter A B
  rw [inter] at together
  change (G.inducedEdges ((univ.erase a).erase b)).card + A.card + B.card =
    Fintype.card E + (G.parallelEdges a b).card
  omega

end Overfull.V64.Multigraph
