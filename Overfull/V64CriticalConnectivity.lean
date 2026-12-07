import Overfull.V64SharpReplacementConnectivity
import Overfull.V64Endpoint

/-! A spanning inclusion-minimal noncolorable subgraph is connected. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Multigraph V E} {d : ℕ}

theorem connected_of_minimal_top (vertices : Nonempty V) (bad : ¬ G.Colorable d)
    (minimal : G.MinimalObstruction d (univ,univ)) : G.Connected := by
  refine ⟨vertices,?_⟩
  intro X pos proper
  by_contra no
  have shore (Y : Finset V) (ne : Y ≠ univ) : (G.onEdges (G.inducedEdges Y)).Colorable d := by
    by_contra h
    have eq := minimal.eq_of_ge (show G.NoncolorableSubgraph d (Y,G.inducedEdges Y) from ⟨Subset.rfl,h⟩)
      (show (Y,G.inducedEdges Y) ≤ (univ,univ) from ⟨subset_univ _,subset_univ _⟩)
    exact ne (congrArg Prod.fst eq.symm)
  obtain ⟨c,hc⟩ := shore X proper
  obtain ⟨c',hc'⟩ := shore Xᶜ (by simpa using pos.ne_empty)
  have both (e : E) := (G.not_crosses_iff_ends X e).mp (fun h => no ⟨e,h⟩)
  have old (e : E) (h : (G.ends e).1 ∈ X) : e ∈ G.inducedEdges X :=
    G.mem_inducedEdges.mpr ⟨h,(both e).mp h⟩
  have other (e : E) (h : (G.ends e).1 ∉ X) : e ∈ G.inducedEdges Xᶜ :=
    G.mem_inducedEdges.mpr ⟨mem_compl.mpr h,mem_compl.mpr (fun k => h ((both e).mpr k))⟩
  let color (e : E) := if h : (G.ends e).1 ∈ X then c ⟨e,old e h⟩ else c' ⟨e,other e h⟩
  apply bad
  refine ⟨color,?_⟩
  intro v e f he hf same
  have side {v : V} {e : E} (h : G.Incident v e) : v ∈ X ↔ (G.ends e).1 ∈ X := by
    rcases h with rfl | rfl
    · rfl
    · exact (both e).symm
  by_cases hv : v ∈ X
  · have a := (side he).mp hv
    have b := (side hf).mp hv
    simp only [color,dite_eq_left a,dite_eq_left b] at same
    exact congrArg Subtype.val (@hc v ⟨e,old e a⟩ ⟨f,old f b⟩ he hf same)
  · have a : (G.ends e).1 ∉ X := fun k => hv ((side he).mpr k)
    have b : (G.ends f).1 ∉ X := fun k => hv ((side hf).mpr k)
    simp only [color,dite_eq_right a,dite_eq_right b] at same
    exact congrArg Subtype.val (@hc' v ⟨e,other e a⟩ ⟨f,other f b⟩ he hf same)

end Overfull.V64.Multigraph
