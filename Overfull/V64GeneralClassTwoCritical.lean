import Overfull.V64GeneralClassCommonEight
import Overfull.V64GeneralClassCriticalEdges

/-! Proposition 11.6(1). There are precisely one or two critical subgraphs;
in the latter case their vertex sets differ by a single vertex exchange. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Overfull.V64.Multigraph V E}

omit [Fintype V] in
theorem inserted_edges_eq (U : Finset V) {v : V} (away : v ∉ U) :
    G.inducedEdgeCount (insert v U) = G.inducedEdgeCount U + (G.edgesBetween U {v}).card := by
  classical
  have dis : Disjoint U {v} := by simpa using away
  rw [← union_singleton,G.inducedEdgeCount_union dis,G.inducedEdgeCount_singleton,Nat.add_zero]

omit [Fintype V] in
theorem critical_tip_positive {D : ℕ} (U : Finset V) {v : V} (away : v ∉ U)
    (crit : G.MinimalObstruction D (insert v U,G.inducedEdges (insert v U))) :
    0 < (G.edgesBetween U {v}).card := by
  classical
  by_contra! h
  have same := inserted_edges_eq (G := G) U away
  rw [Nat.eq_zero_of_le_zero h,Nat.add_zero] at same
  have eq : G.inducedEdges U = G.inducedEdges (insert v U) := by
    apply eq_of_subset_of_card_le _ same.le
    intro e he
    obtain ⟨a,b⟩ := G.mem_inducedEdges.mp he
    exact G.mem_inducedEdges.mpr ⟨mem_insert_of_mem a,mem_insert_of_mem b⟩
  have bad : G.NoncolorableSubgraph D (U,G.inducedEdges U) := ⟨subset_rfl,eq ▸ crit.prop.2⟩
  have full := crit.eq_of_ge bad (show (U,G.inducedEdges U) ≤ (insert v U,G.inducedEdges (insert v U)) from
    ⟨subset_insert _ _,eq.le⟩)
  have impossible : insert v U = U := congrArg Prod.fst full
  exact away (impossible ▸ mem_insert_self v U)

theorem one_or_two_critical {D r : ℕ} (feasible : G.Feasible D) (cap : G.MultiplicityLE r) (large : 70*r < D)
    (bad : ¬ G.Colorable D) (cls : G.GeneralStructure D) (X : Fin 4 → Finset V) (family : G.TightFamily D X) :
    ∃ (C A : Finset V), C.card = 4 ∧ Disjoint (univ.biUnion X) C ∧
      (A.card = 1 ∨ A.card = 2) ∧ Disjoint ((univ.biUnion X) ∪ C) A ∧
      ∀ S, G.MinimalObstruction D S ↔ ∃ v ∈ A, S = (insert v ((univ.biUnion X) ∪ C),G.inducedEdges (insert v ((univ.biUnion X) ∪ C))) := by
  classical
  obtain ⟨S,initial⟩ := G.exists_minimalObstruction bad
  have desc := (cls.2 _ family S).mp initial
  obtain ⟨C,cSize,cDis,core⟩ := four_common_old feasible cap large family desc
  let T := univ.biUnion X ∪ C
  let J (v : V) := (insert v T,G.inducedEdges (insert v T))
  let A := univ.filter (fun v => v ∉ T ∧ G.MinimalObstruction D (J v))
  have memA (v : V) : v ∈ A ↔ v ∉ T ∧ G.MinimalObstruction D (J v) := by simp [A]
  have iff (S') : G.MinimalObstruction D S' ↔ ∃ v ∈ A, S' = J v := by
    constructor
    · intro minimal
      have d := (cls.2 _ family _).mp minimal
      obtain ⟨v,out,vs⟩ := core S' d
      have same : S' = J v := Prod.ext vs (d.1.trans (congrArg G.inducedEdges vs))
      exact ⟨v,(memA v).mpr ⟨out,same ▸ minimal⟩,same⟩
    · rintro ⟨v,h,rfl⟩
      exact ((memA v).mp h).2
  obtain ⟨u,hu,_⟩ := (iff S).mp initial
  have apart : Disjoint T A := disjoint_left.mpr fun v h k => ((memA v).mp k).1 h
  let h := (G.edgesBetween T {u}).card
  have positive : 0 < h := critical_tip_positive T ((memA u).mp hu).1 ((memA u).mp hu).2
  have value (v : V) (hv : v ∈ A) : 2*G.inducedEdgeCount T + 2*(G.edgesBetween T {v}).card = D*T.card := by
    obtain ⟨out,minimal⟩ := (memA v).mp hv
    have tight := ((cls.2 _ family (J v)).mp minimal).2.1.2
    change 2*G.inducedEdgeCount (insert v T) = D*((insert v T).card-1) at tight
    simpa only [inserted_edges_eq T out,card_insert_of_notMem out,Nat.add_sub_cancel,Nat.mul_add] using tight
  have fixed (v : V) (hv : v ∈ A) : (G.edgesBetween T {v}).card = h := by
    have vEq := value v hv
    have uEq := value u hu
    change _ = (G.edgesBetween T {u}).card
    omega
  have cut : A.card*h ≤ (G.boundaryEdges T).card := by
    have budget := card_le_card (G.edgesBetween_subset_boundary apart)
    rw [sum_to_singletons T A apart,sum_congr rfl fixed,sum_const,nsmul_eq_mul] at budget
    exact budget
  have sum : ∑ v ∈ T,G.degree v ≤ T.card*D := by
    calc _ ≤ ∑ _v ∈ T,D := sum_le_sum fun v _ => feasible.1 v
         _ = _ := by simp
  rw [G.sum_degree_shore,Nat.mul_comm T.card D] at sum
  have ub : (G.boundaryEdges T).card ≤ 2*h := by
    have eq := value u hu
    change 2*G.inducedEdgeCount T+2*h = _ at eq
    omega
  have two := Nat.le_of_mul_le_mul_right (cut.trans ub) positive
  have one := card_pos.mpr (show A.Nonempty from ⟨u,hu⟩)
  exact ⟨C,A,cSize,cDis,by omega,apart,iff⟩

end Overfull.V64.Multigraph
