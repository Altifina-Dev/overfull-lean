import Overfull.PetersenExtension

/-! The first sharpness construction of v60, including its prescribed
order, edge count and a vertex of degree two. -/

namespace Overfull
open SimpleGraph PetersenReplacement

open scoped Classical in
theorem v60_sharp_general : ∀ d : ℕ, 3 ≤ d →
    let n := if Even d then 4*d+9 else 4*d+5
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.maxDegree = d ∧
      G.lineGraph.chromaticNumber = (d+1 : ℕ) ∧ NoOddOverfull G d ∧
      2*G.edgeFinset.card = d*(n-1) ∧ ∃ v, G.degree v = 2 := by
  classical
  intro d hd
  obtain ⟨r,rfl⟩ : ∃ r, d=r+3 := ⟨d-3,by omega⟩
  let n := if Even (r+3) then 4*(r+3)+9 else 4*(r+3)+5
  let idx : remaining r ≃ Fin n := (Fintype.equivFin _).trans (finCongr (general_order r))
  let G := (generalGraph r).comap idx.symm
  let iso : G ≃g generalGraph r := Iso.comap idx.symm _
  have maxD := iso.maxDegree_eq.trans (general_maxDegree r)
  refine ⟨G,iso.connected_iff.mpr (general_connected r),maxD,?_,?_,?_,?_⟩
  · apply index_of_noncolorable G maxD
    exact fun hc => general_not_colorable r (hc.of_hom iso.symm.toCopy.toLineGraphEmbedding.toHom)
  · exact noOddOverfull_of_copy iso.toCopy (fun S _ => general_no_overfull r S)
  · have count := Fintype.card_congr iso.mapEdgeSet
    rw [SimpleGraph.card_edgeSet,SimpleGraph.card_edgeSet] at count
    have nativeCount := (congrArg (fun x : ℕ => 2*x) count).trans (general_edge_count r)
    rw [general_order] at nativeCount
    convert! nativeCount using 1
  · exact ⟨iso.symm (hub r 0), (iso.symm.degree_eq _).trans (general_degree_two r)⟩

end Overfull
