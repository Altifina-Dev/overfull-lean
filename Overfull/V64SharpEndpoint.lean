import Overfull.V64SharpAttachmentExpansion
import Overfull.V64SharpTrim
import Overfull.V64SharpTrimDeletion
import Overfull.V64SharpFourShore
import Overfull.V64Endpoint

/-! The exact endpoint construction with one new vertex. Only the bundle
between w₄ and x₄ is truncated. Its two endpoints each have degree 4r−1. -/

namespace Overfull.V64.SharpExpansion

open Finset
open scoped Classical

theorem endpoint_witness_detailed {D r : ℕ} (hr : 0 < r) (large : 4*r ≤ D) :
    ∃ T : FiniteGraph, T.graph.order = 4*evenOrder D r hr+2 ∧ T.graph.Feasible D ∧
      T.graph.MultiplicityLE r ∧ T.graph.chromaticIndex = D+1 ∧
      T.graph.deficiency D = 2*(D-(4*r-1)) ∧
      ∃ z w : T.Vertex, z ≠ w ∧ T.graph.degree z = 4*r-1 ∧ T.graph.degree w = 4*r-1 ∧
        (∀ v, v ≠ z → v ≠ w → T.graph.degree v = D) ∧
        (∀ v, v = z ∨ v = w → T.graph.Tight D (univ.erase v) ∧ ¬ (T.graph.vertexDeletion v).Colorable D) ∧
        T.graph.inducedEdgeCount ((univ.erase z).erase w) = 2*evenOrder D r hr*D-3*r+1 ∧
        FourBlockShore T.graph (univ.erase z) D (evenOrder D r hr) ∧ T.graph.maxDegree = D := by
  classical
  obtain ⟨s,shapes⟩ := attachment_expansion_with_blocks (t := 1) hr (by decide) large
  let R := s.T.graph
  let z := s.mark 0
  let w := s.mark 1
  let u := s.mark 2
  have zw : z ≠ w := fun eq => (by decide : (0 : Fin 3) ≠ 1) (s.mark.injective eq)
  let lost := D-(4*r-1)
  have numbers := SharpPetersen.attachment_one hr large
  have Bsize : (R.parallelEdges z w).card = D-3*r+1 := s.spoke.trans numbers.2.2.1
  have psize : R.multiplicity z u = r := s.pentagon.trans numbers.2.1
  obtain ⟨K,sub,size⟩ := exists_subset_card_eq (by dsimp only [lost]; omega : lost ≤ (R.parallelEdges z w).card)
  let G := R.removeCopies K
  let T : FiniteGraph := {Vertex := s.T.Vertex, Edge := ↥((univ : Finset s.T.Edge) \ K), graph := G}
  have edge (e : s.T.Edge) (he : e ∈ K) : R.Joins z w e := (mem_filter.mp (sub he)).2
  have touchesZ (e : s.T.Edge) (he : e ∈ K) : R.Incident z e :=
    ((R.joins_iff_incident_distinct z w e).mp (edge e he)).2.1
  have touchesW (e : s.T.Edge) (he : e ∈ K) : R.Incident w e :=
    ((R.joins_iff_incident_distinct z w e).mp (edge e he)).2.2
  have lowered (a : s.T.Vertex) (atA : ∀ e ∈ K, R.Incident a e) : G.degree a = 4*r-1 := by
    rw [Multigraph.degree_removeCopies,card_sdiff_of_subset (fun e he => R.mem_incidentEdges.mpr (atA e he)),size]
    have deg : (R.incidentEdges a).card = D := s.reg a
    rw [deg]
    dsimp only [lost]
    omega
  have zDeg := lowered z touchesZ
  have wDeg := lowered w touchesW
  have other (v : s.T.Vertex) (vz : v ≠ z) (vw : v ≠ w) : G.degree v = D := by
    have apart : Disjoint (R.incidentEdges v) K := disjoint_left.mpr (by
      intro e hv he
      have inc := R.mem_incidentEdges.mp hv
      rcases edge e he with eq | eq <;> simp [Multigraph.Incident,eq,vz,vw] at inc)
    rw [Multigraph.degree_removeCopies,sdiff_eq_left.mpr apart]
    exact s.reg _
  have retained : G.multiplicity z w = r := by
    rw [Multigraph.multiplicity_removeCopies,card_sdiff_of_subset sub,size,Bsize]
    dsimp only [lost]
    omega
  have cap : G.MultiplicityLE r := by
    intro a b
    have below : G.multiplicity a b ≤ R.multiplicity a b := (R.multiplicity_removeCopies K a b).le.trans
      (card_le_card sdiff_subset)
    by_contra! high
    have heavy := s.heavy a b (high.trans_le below)
    have empty : s.X = ∅ := card_eq_zero.mp s.size
    have special := heavy.resolve_right (by simp [empty])
    change (a = z ∧ (b = w ∨ b = u)) ∨ (b = z ∧ (a = w ∨ a = u)) at special
    rcases special with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩
    · exact high.ne retained.symm
    · exact high.not_ge (below.trans psize.le)
    · exact high.ne ((swap_multiplicity G _ _).trans retained).symm
    · exact high.not_ge (below.trans ((swap_multiplicity R _ _).trans psize).le)
  obtain ⟨M,perfect,twice⟩ := s.cover
  have doubleCover := R.matchingCover_removeCopies K (show R.MatchingCover 2 (2*D) from
    ⟨M,fun j => (perfect j).1,twice⟩)
  have feasible := G.feasible_of_matchingCover (t := 2) (by decide) doubleCover
  have even : Even R.order := ⟨2*evenOrder D r hr+1,s.order_eq.trans (by omega)⟩
  have lower : ¬ G.Colorable D := fun h => s.lower (R.colorable_of_vertexDeletion z s.reg even
    (R.colorable_deleted_of_removeCopies K z touchesZ h))
  have up := G.chromaticIndex_le_of_colorable (R.colorable_removeCopies K s.upper)
  have lo : ¬ G.chromaticIndex ≤ D := fun h => lower (G.colorable_of_chromaticIndex_le h)
  have deficit (v : s.T.Vertex) : D-G.degree v = (if v = z then lost else 0) + (if v = w then lost else 0) := by
    by_cases hz : v = z
    · subst v
      simp [lost,zw,zDeg]
    by_cases hw : v = w
    · subst v
      simp [lost,zw.symm,wDeg]
    · simp [other v hz hw,hz,hw]
  have df : G.deficiency D = 2*lost := by
    change (∑ v, (D-G.degree v)) = 2*lost
    simp only [deficit,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    omega
  have remaining : Fintype.card ↥((univ : Finset s.T.Edge) \ K) + lost = Fintype.card s.T.Edge := by
    rw [Fintype.card_coe,← size]
    exact (card_sdiff_add_card_eq_card (subset_univ K)).trans card_univ
  let q := evenOrder D r hr
  have order : R.order = 4*q+2 := s.order_eq
  have total : (4*q+2)*D = 2*Fintype.card s.T.Edge := by
    have weight (v : s.T.Vertex) : R.degree v = D := s.reg v
    exact (congrArg (· * D) order.symm).trans (by simpa [Multigraph.order,weight] using R.sum_degree)
  have expand : (4*q+2)*D = 2*(2*q*D+D) := by ring
  have nonneg : 3*r ≤ 2*q*D := by
    have qmin : 2 ≤ q := evenOrder_two_le D hr
    have bound := Nat.mul_le_mul_right D (show 1 ≤ 2*q by omega)
    rw [Nat.one_mul] at bound
    omega
  have both := G.edgeCount_erase_two z w zw
  rw [zDeg,wDeg,retained] at both
  have count : G.inducedEdgeCount ((univ.erase z).erase w) = 2*q*D-3*r+1 := by
    dsimp only [lost] at remaining
    omega
  refine ⟨T,s.order_eq,feasible,cap,(show G.chromaticIndex = D+1 by omega),df,z,w,zw,zDeg,wDeg,other,?_,count,?_,?_⟩
  · intro v hv
    have touches : ∀ e ∈ K, R.Incident v e := hv.elim (fun h => h ▸ touchesZ) (fun h => h ▸ touchesW)
    exact ⟨R.tight_erase_removeCopies K v s.reg even touches,
      R.noncolorable_deleted_removeCopies K v s.reg even s.lower touches⟩
  · obtain ⟨X,data,dis⟩ := shapes
    have vertices : ((univ : Finset s.T.Vertex).erase z).card = 4*q+1 := by
      rw [card_erase_of_mem (mem_univ z),card_univ]
      change R.order - 1 = _
      omega
    apply fourBlockShore_of_data (X := X) hr large vertices _ dis
    intro i
    have away : z ∉ X i := (data i).2.2.2 0
    exact ⟨(data i).1,R.tight_removeCopies_avoiding K (data i).2.1 away touchesZ,
      fun v hv => mem_erase.mpr ⟨fun eq => away (eq ▸ hv),mem_univ _⟩⟩
  · have uz : u ≠ z := fun eq => (by decide : (2 : Fin 3) ≠ 0) (s.mark.injective eq)
    have uw : u ≠ w := fun eq => (by decide : (2 : Fin 3) ≠ 1) (s.mark.injective eq)
    exact le_antisymm (Finset.sup_le (fun a _ => feasible.1 a)) ((other u uz uw).symm.le.trans (G.degree_le_maxDegree u))

theorem endpoint_witness {D r : ℕ} (hr : 0 < r) (large : 4*r ≤ D) :
    ∃ T : FiniteGraph, T.graph.order = 4*evenOrder D r hr+2 ∧ T.graph.Feasible D ∧
      T.graph.MultiplicityLE r ∧ T.graph.chromaticIndex = D+1 ∧
      T.graph.deficiency D = 2*(D-(4*r-1)) ∧
      ∃ z w : T.Vertex, z ≠ w ∧ T.graph.degree z = 4*r-1 ∧ T.graph.degree w = 4*r-1 ∧
        ∀ v, v ≠ z → v ≠ w → T.graph.degree v = D := by
  obtain ⟨T,o,f,c,idx,df,z,w,zw,dz,dw,other,_,_⟩ := endpoint_witness_detailed hr large
  exact ⟨T,o,f,c,idx,df,z,w,zw,dz,dw,other⟩

end Overfull.V64.SharpExpansion
