import Overfull.V64SharpAttachmentFamily
import Overfull.V64DetachmentShores
import Overfull.V64SharpEndpoint

/-! All clauses of Theorem 10.1(4), including the stronger common
construction at t=1. The four blocks and both deleted subgraphs refer
to the same finite multigraph as the boundary count. -/

namespace Overfull.V64.SharpExpansion

open Finset Multigraph
open scoped Classical

structure AttachmentProperties (T : FiniteGraph) (Y : Finset T.Vertex) (q D r t : ℕ) : Prop where
  order_eq : T.graph.order = 4*q+1+t
  feasible : T.graph.Feasible D
  maximum : T.graph.maxDegree = D
  cap : T.graph.MultiplicityLE r
  chromaticIndex : T.graph.chromaticIndex = D+1
  tips : Y.card = t
  tight : T.graph.Tight D Yᶜ
  noncolorable : ¬ (T.graph.inducedOn Yᶜ).Colorable D
  blocks : FourBlockShore T.graph Yᶜ D q
  boundary : (T.graph.boundaryEdges Y).card = min D (2*(t*r)+2*r-1)

theorem attachment_with_blocks {D r t : ℕ} (hr : 0 < r) (ht : 0 < t) (large : 4*r ≤ D) :
    ∃ (T : FiniteGraph) (Y : Finset T.Vertex), AttachmentProperties T Y (evenOrder D r hr) D r t := by
  obtain ⟨s,Xs⟩ := attachment_expansion_with_blocks hr ht large
  obtain ⟨A,assign,retain,ord,feas,maximum,cap,chi,tips,tight,noncolor,cut⟩ := attachment_cut_data hr ht large s
  let z := s.mark 0
  let R := s.T.graph
  let T := s.T.detached z A assign
  let Y : Finset T.Vertex := detachedTips z (Fin t)
  let O := detachedOld z (Fin t)
  have complement : Yᶜ = O := s.T.detachedTips_complement z A assign
  refine ⟨T,Y,ord,feas,maximum,cap,chi,tips,tight,noncolor,?_,cut⟩
  obtain ⟨X,data,pairs⟩ := Xs
  let B (i : Fin 4) : Finset T.Vertex := detachedLiftSet z (Fin t) (X i)
  have size : O.card = 4*evenOrder D r hr+1 := by
    rw [card_detachedOld]
    change R.order - 1 = _
    have order : R.order = 4*evenOrder D r hr+2 := s.order_eq
    omega
  rw [complement]
  apply fourBlockShore_of_data (X := B) hr large size
  · intro i
    have away : z ∉ X i := (data i).2.2.2 0
    exact ⟨(card_detachedLiftSet z (Fin t) (X i) away).trans (data i).1,
      tight_detachedLiftSet z R A assign away retain (data i).2.1,detachedLiftSet_subset_old z (Fin t) (X i)⟩
  · exact fun i j ne => disjoint_detachedLiftSet z (Fin t) (pairs i j ne)

/-- Every prescribed t occurs. At t=1 the same example supplies both
deficient vertices and the exact edge count of their common deletion. -/
theorem sharpness_prescribed_attachments {D r t : ℕ} (hr : 0 < r) (ht : 0 < t) (large : 4*r ≤ D) :
    ∃ (T : FiniteGraph) (Y : Finset T.Vertex), AttachmentProperties T Y (evenOrder D r hr) D r t ∧
      (t = 1 → ∃ z w : T.Vertex, Y = {z} ∧ z ≠ w ∧
        T.graph.degree z = 4*r-1 ∧ T.graph.degree w = 4*r-1 ∧
        (∀ v, v ≠ z → v ≠ w → T.graph.degree v = D) ∧
        (∀ v, v = z ∨ v = w → T.graph.Tight D (univ.erase v) ∧ ¬ (T.graph.vertexDeletion v).Colorable D) ∧
        T.graph.inducedEdgeCount ((univ.erase z).erase w) = 2*evenOrder D r hr*D-3*r+1) := by
  classical
  by_cases one : t = 1
  · subst t
    obtain ⟨T,order,feas,cap,chi,_,z,w,zw,dz,dw,other,deleted,count,blocks,maximum⟩ := endpoint_witness_detailed hr large
    let Y : Finset T.Vertex := {z}
    have eq : Yᶜ = univ.erase z := by ext a; simp [Y]
    have cut : (T.graph.boundaryEdges Y).card = 4*r-1 := (singleton_boundary_card T.graph z).trans dz
    have old := deleted z (Or.inl rfl)
    refine ⟨T,Y,⟨by omega,feas,maximum,cap,chi,card_singleton z,?_,?_,?_,?_⟩,
      fun _ => ⟨z,w,rfl,zw,dz,dw,other,deleted,count⟩⟩
    · rw [eq]
      exact old.1
    · rw [eq]
      exact old.2
    · rw [eq]
      exact blocks
    · rw [cut,Nat.one_mul]
      omega
  · obtain ⟨T,Y,properties⟩ := attachment_with_blocks hr ht large
    exact ⟨T,Y,properties,fun h => (one h).elim⟩

end Overfull.V64.SharpExpansion
