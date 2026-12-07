import Overfull.V64SharpEndpoint
import Overfull.V64Reindex

/-! The existence clause at the end of Theorem 1.4(3), with threshold 4. -/

namespace Overfull.V64

theorem endpointSharpness_four : EndpointSharpness 4 := by
  intro D r hr _ large q
  obtain ⟨T,order,feasible,cap,chi,deficit,_⟩ := SharpExpansion.endpoint_witness hr large
  let i : T.Vertex ≃ Fin (4*q+2) := Fintype.equivFinOfCardEq order
  let j := Fintype.equivFin T.Edge
  let G := T.graph.reindex i j
  have f : G.Feasible D := T.graph.reindex_feasible i j feasible
  have c : G.MultiplicityLE r := T.graph.reindex_cap i j cap
  have ch : G.chromaticIndex = D+1 := (T.graph.reindex_chromaticIndex i j).trans chi
  have df : G.deficiency D = 2*(D-(4*r-1)) := (T.graph.reindex_deficiency i j D).trans deficit
  have size : G.order = 4*q+2 := Fintype.card_fin _
  refine ⟨_,G,f,c,by omega,?_⟩
  intro X family S described u outside
  have eq := Multigraph.second_endpoint_degree hr c f family described size outside
  rw [df] at eq
  omega

end Overfull.V64
