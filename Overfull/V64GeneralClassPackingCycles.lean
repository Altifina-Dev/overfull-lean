import Overfull.V64GeneralClassPackingFibers
import Overfull.V64GeneralClassPetersenPentagons
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! Each quotient pentagon selects a single odd component. All components
that contain no surviving Petersen edge have even order. -/

namespace Overfull.V64.PetersenPacking

open Finset PetersenWeights Multigraph
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Overfull.V64.Multigraph V E} {D : ℕ} (p : PetersenPacking G D)

theorem odd_fibers_same_side {j : Row} (C : (G.onEdges (p.cycleEdges j)).bundleSupport.ConnectedComponent)
    {w z : PetersenVertex} (side : w ∈ shore j ↔ z ∈ shore j) :
    Odd (C.supp.toFinset ∩ vertexFiber p.project w).card ↔ Odd (C.supp.toFinset ∩ vertexFiber p.project z).card := by
  let P (v : PetersenVertex) := Odd (C.supp.toFinset ∩ vertexFiber p.project v).card
  have link (u v : PetersenVertex) (h : (linkedSlots j u v).Nonempty) : P u ↔ P v := by
    obtain ⟨s,hs⟩ := h
    obtain ⟨⟨a,b⟩,out⟩ := mem_linkedSlots.mp hs
    exact (p.odd_fiber_inter_component C a out).trans (p.odd_fiber_inter_component C b out).symm
  obtain ⟨u,left,right⟩ := pentagon_diameter_two j w z side
  exact (link w u left).trans (link u z right)

theorem unique_odd_fiber (j : Row) (w : PetersenVertex) :
    ∃! C : (G.onEdges (p.cycleEdges j)).bundleSupport.ConnectedComponent,
      Odd (C.supp.toFinset ∩ vertexFiber p.project w).card := by
  obtain ⟨s,hit,out⟩ := slot_on_pentagon j w
  let x := (G.ends (p.edge s).val).1
  let H := G.onEdges (p.cycleEdges j)
  let C := H.bundleSupport.connectedComponentMk x
  refine ⟨C,(p.odd_fiber_inter_component C hit out).mpr rfl,?_⟩
  intro Q odd
  exact ((Q.mem_supp_iff x).mp ((p.odd_fiber_inter_component Q hit out).mp odd)).symm

theorem cycle_side_closed (j : Row) (e : p.cycleEdges j) :
    p.project (G.ends e.val).1 ∈ shore j ↔ p.project (G.ends e.val).2 ∈ shore j := by
  apply linked_same_pentagon
  exact ⟨p.lifted.slot e.val,mem_linkedSlots.mpr ⟨⟨p.slot_at_vertex (Or.inl rfl),p.slot_at_vertex (Or.inr rfl)⟩,
    (p.mem_cycleEdges.mp e.property).2⟩⟩

private theorem card_partition (π : V → PetersenVertex) (U : Finset V) :
    U.card = ∑ w, (U ∩ vertexFiber π w).card := by
  rw [card_eq_sum_card_fiberwise (s := U) (f := π) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro w _
  congr 1
  ext v
  simp [mem_vertexFiber]

theorem two_odd_cycles (j : Row) : let H := G.onEdges (p.cycleEdges j)
    H.Regular 2 ∧ ∃ C Q : H.bundleSupport.ConnectedComponent, C ≠ Q ∧
      ∀ K : H.bundleSupport.ConnectedComponent, Odd K.supp.toFinset.card ↔ K = C ∨ K = Q := by
  classical
  intro H
  refine ⟨p.cycle_regular j,?_⟩
  have sizes := two_pentagon_sizes j
  obtain ⟨w,ws⟩ := card_pos.mp (show 0 < (shore j).card by omega)
  obtain ⟨z,zc⟩ := card_pos.mp (show 0 < (shore j)ᶜ.card by omega)
  have zs := mem_compl.mp zc
  obtain ⟨C,cOdd,cUniq⟩ := p.unique_odd_fiber j w
  obtain ⟨Q,qOdd,qUniq⟩ := p.unique_odd_fiber j z
  have different : C ≠ Q := by
    rintro rfl
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (C.supp.toFinset ∩ vertexFiber p.project w).card by
      obtain ⟨k,hk⟩ := cOdd; omega)
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (C.supp.toFinset ∩ vertexFiber p.project z).card by
      obtain ⟨k,hk⟩ := qOdd; omega)
    obtain ⟨ac,aw⟩ := mem_inter.mp ha
    obtain ⟨bc,bz⟩ := mem_inter.mp hb
    have path := C.reachable_of_mem_supp (Set.mem_toFinset.mp ac) (Set.mem_toFinset.mp bc)
    have side := reachable_preserves (G := H) (P := fun v => p.project v ∈ shore j) (p.cycle_side_closed j) path
    rw [mem_vertexFiber.mp aw,mem_vertexFiber.mp bz] at side
    exact zs (side.mp ws)
  refine ⟨C,Q,different,?_⟩
  intro K
  let f (u : PetersenVertex) := (K.supp.toFinset ∩ vertexFiber p.project u).card
  have left (u : PetersenVertex) (hin : u ∈ shore j) : Odd (f u) ↔ K = C := by
    have eq := p.odd_fibers_same_side K (w := u) (z := w) ⟨fun _ => ws,fun _ => hin⟩
    exact eq.trans ⟨cUniq K,fun same => same ▸ cOdd⟩
  have right (u : PetersenVertex) (hout : u ∉ shore j) : Odd (f u) ↔ K = Q := by
    have eq := p.odd_fibers_same_side K (w := u) (z := z) ⟨fun h => (hout h).elim,fun h => (zs h).elim⟩
    exact eq.trans ⟨qUniq K,fun same => same ▸ qOdd⟩
  have partition := card_partition p.project K.supp.toFinset
  change K.supp.toFinset.card = ∑ u, f u at partition
  rw [partition,odd_sum_iff_odd_card_odd]
  by_cases kc : K = C
  · have eq : univ.filter (fun u => Odd (f u)) = shore j := by
      ext u
      rw [mem_filter]
      by_cases h : u ∈ shore j
      · exact ⟨fun _ => h,fun _ => ⟨mem_univ _,(left u h).mpr kc⟩⟩
      · exact ⟨fun h' => (different (kc.symm.trans ((right u h).mp h'.2))).elim,fun hu => (h hu).elim⟩
    rw [eq,sizes.1]
    exact ⟨fun _ => Or.inl kc,fun _ => by decide⟩
  · by_cases kq : K = Q
    · have eq : univ.filter (fun u => Odd (f u)) = (shore j)ᶜ := by
        ext u
        rw [mem_filter,mem_compl]
        by_cases h : u ∈ shore j
        · exact ⟨fun h' => (kc ((left u h).mp h'.2)).elim,fun no => (no h).elim⟩
        · exact ⟨fun _ => h,fun _ => ⟨mem_univ _,(right u h).mpr kq⟩⟩
      rw [eq,sizes.2]
      exact ⟨fun _ => Or.inr kq,fun _ => by decide⟩
    · have eq : univ.filter (fun u => Odd (f u)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        by_cases h : u ∈ shore j
        · exact kc ((left u h).mp (mem_filter.mp hu).2)
        · exact kq ((right u h).mp (mem_filter.mp hu).2)
      simp [eq,kc,kq]

end Overfull.V64.PetersenPacking
