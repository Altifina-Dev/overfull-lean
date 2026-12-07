import Overfull.V64SharpEraseTight
import Overfull.V64ApplicationsCritical

/-! Truncating a single bundle leaves the complete deletion subgraph at
either endpoint unchanged, including its individually labeled colorings. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] (G : Overfull.V64.Multigraph V E) (K : Finset E)

omit [Fintype V] in
theorem tight_removeCopies_avoiding {X : Finset V} {d : ℕ} (tight : G.Tight d X)
    {z : V} (away : z ∉ X) (atZ : ∀ e ∈ K, G.Incident z e) : (G.removeCopies K).Tight d X := by
  have keeps : G.inducedEdges X ⊆ univ \ K := by
    intro e he
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    have a := G.mem_inducedEdges.mp he
    intro lost
    rcases atZ e lost with h | h
    · exact away (h ▸ a.1)
    · exact away (h ▸ a.2)
  refine ⟨tight.1,?_⟩
  change 2*(G.onEdges (univ \ K)).inducedEdgeCount X = _
  rw [G.inducedEdgeCount_onEdges,inter_eq_right.mpr keeps]
  exact tight.2

theorem tight_erase_removeCopies (z : V) {d : ℕ} (reg : G.Regular d) (even : Even G.order)
    (atZ : ∀ e ∈ K, G.Incident z e) : (G.removeCopies K).Tight d (univ.erase z) := by
  have old := G.tight_erase_of_even_regular z reg even
  refine ⟨old.1, ?_⟩
  have keeps : G.inducedEdges (univ.erase z) ⊆ univ \ K := by
    intro e he
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    have a := G.mem_inducedEdges.mp he
    intro lost
    rcases atZ e lost with h | h
    · exact (mem_erase.mp a.1).1 h.symm
    · exact (mem_erase.mp a.2).1 h.symm
  change 2*(G.onEdges (univ \ K)).inducedEdgeCount _ = _
  rw [G.inducedEdgeCount_onEdges,inter_eq_right.mpr keeps]
  exact old.2

theorem noncolorable_deleted_removeCopies (z : V) {d : ℕ} (reg : G.Regular d) (even : Even G.order)
    (bad : ¬ G.Colorable d) (atZ : ∀ e ∈ K, G.Incident z e) :
    ¬ ((G.removeCopies K).vertexDeletion z).Colorable d := by
  classical
  let H := G.removeCopies K
  let X := (univ : Finset V).erase z
  let embed (e : G.inducedEdges X) : H.inducedEdges X := by
    have ends := G.mem_inducedEdges.mp e.property
    have retained : e.val ∉ K := by
      intro removed
      rcases atZ _ removed with h | h
      · exact (mem_erase.mp ends.1).1 h.symm
      · exact (mem_erase.mp ends.2).1 h.symm
    let f : ↥((univ : Finset E) \ K) := ⟨e.val,mem_sdiff.mpr ⟨mem_univ _,retained⟩⟩
    exact ⟨f,H.mem_inducedEdges.mpr ends⟩
  rintro ⟨c,hc⟩
  apply bad
  apply G.colorable_of_vertexDeletion z reg even
  refine ⟨c ∘ embed, ?_⟩
  intro v e f he hf same
  have a : (H.vertexDeletion z).Incident v (embed e) := (H.incident_inducedOn_iff v (embed e)).mpr
    ((G.incident_inducedOn_iff v e).mp he)
  have b : (H.vertexDeletion z).Incident v (embed f) := (H.incident_inducedOn_iff v (embed f)).mpr
    ((G.incident_inducedOn_iff v f).mp hf)
  exact Subtype.ext (congrArg (fun e : H.inducedEdges X => e.val.val) (hc a b same))

end Overfull.V64.Multigraph
