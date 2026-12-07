import Overfull.V69SharpClique
import Overfull.V64SharpEraseTight

/-! Each vertex of an interior that already supplies Δ−1 neighbors
supports at most one crossing copy. A missed vertex makes the boundary
strictly smaller than the interior order. -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64 Overfull.V64.Multigraph
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E) (B : Finset V)

theorem boundary_between : G.boundaryEdges B = G.edgesBetween B Bᶜ := by
  ext e
  simp only [boundaryEdges,mem_filter,mem_univ,true_and,crosses_iff_ends,mem_edgesBetween,mem_compl]
  tauto

theorem internal_add_exterior (v : B) : (G.inducedOn B).degree v + (G.edgesBetween {v.val} Bᶜ).card = G.degree v.val := by
  classical
  let I := G.incidentEdges v.val ∩ G.inducedEdges B
  have count : (G.inducedOn B).degree v = I.card := by
    apply card_bij (fun (e : G.inducedEdges B) _ => e.val)
    · intro e he
      exact mem_inter.mpr ⟨G.mem_incidentEdges.mpr ((G.incident_inducedOn_iff v e).mp
        ((G.inducedOn B).mem_incidentEdges.mp he)),e.property⟩
    · exact fun _ _ _ _ => Subtype.ext
    · intro e he
      let f : G.inducedEdges B := ⟨e,(mem_inter.mp he).2⟩
      exact ⟨f,(G.inducedOn B).mem_incidentEdges.mpr ((G.incident_inducedOn_iff v f).mpr
        (G.mem_incidentEdges.mp (mem_inter.mp he).1)),rfl⟩
  have split : G.incidentEdges v.val \ I = G.edgesBetween {v.val} Bᶜ := by
    ext e
    simp only [I,mem_sdiff,mem_inter,mem_incidentEdges,Incident,mem_inducedEdges,mem_edgesBetween,mem_singleton,mem_compl]
    have hv := v.property
    grind
  have sum := card_sdiff_add_card_eq_card (show I ⊆ G.incidentEdges v.val from inter_subset_left)
  rw [split] at sum
  change _ = (G.incidentEdges v.val).card
  omega

theorem boundary_per_vertex {D : ℕ} (bound : ∀ v, G.degree v ≤ D) (v : B)
    (degree : (G.inducedOn B).degree v = D-1) : (G.edgesBetween {v.val} Bᶜ).card ≤ 1 := by
  have eq := internal_add_exterior G B v
  have lim := bound v.val
  omega

theorem exterior_incident {v : V} (hv : v ∈ B) {e : E} (hit : G.Incident v e) (out : e ∉ G.inducedEdges B) :
    e ∈ G.edgesBetween {v} Bᶜ := by
  simp only [Incident] at hit
  rw [G.mem_inducedEdges] at out
  simp only [mem_edgesBetween,mem_singleton,mem_compl]
  grind

theorem small_if_missed {v : B}
    (loc : ∀ u : B, (G.edgesBetween {u.val} Bᶜ).card ≤ 1) (miss : G.edgesBetween {v.val} Bᶜ = ∅) :
    (G.boundaryEdges B).card < B.card := by
  rw [boundary_between,between_singles G B Bᶜ disjoint_compl_right]
  have strict : (∑ u : B, (G.edgesBetween {u.val} Bᶜ).card) < ∑ _u : B, 1 :=
    sum_lt_sum (fun u _ => loc u) ⟨v,mem_univ _,by rw [miss,card_empty]; decide⟩
  simpa using strict

end Overfull.V69.Sharp
