import Overfull.V64GeneralClassPackingGeometry
import Overfull.V64GeneralClassComponentParity

/-! A residual slot through a contracted vertex occurs once at each
original vertex in its fiber. Exactly one of these copies crosses its
boundary, so parity on each component detects that particular copy. -/

namespace Overfull.V64.PetersenPacking

open Finset PetersenWeights Multigraph
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Overfull.V64.Multigraph V E} {D : ℕ} (p : PetersenPacking G D)

noncomputable def cycleEdges (j : Row) : Finset E := p.lifted.residual \ p.lifted.rowSet j

theorem mem_cycleEdges {j : Row} {e : E} : e ∈ p.cycleEdges j ↔ p.lifted.label e = none ∧ p.lifted.slot e ∉ rowSlots j := by
  simp only [cycleEdges,mem_sdiff,p.lifted.mem_residual,p.lifted.mem_rowSet]
  tauto

theorem cycle_regular (j : Row) : (G.onEdges (p.cycleEdges j)).Regular 2 := by
  let R := p.lifted.residual
  let M := p.lifted.rowSet j
  have sub : M ⊆ R := fun _ h => p.lifted.mem_residual.mpr (p.lifted.mem_rowSet.mp h).1
  have split : p.cycleEdges j ∪ M = R := sdiff_union_of_subset sub
  intro v
  have dis : Disjoint (p.cycleEdges j) M := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have total := G.degree_onEdges_union dis v
  change (G.onEdges (p.cycleEdges j ∪ M)).degree v = _ at total
  rw [split,p.lifted.residual_regular v,(p.lifted.row_perfect j).1.degree_eq G,ite_eq_left ((p.lifted.row_perfect j).2 v)] at total
  change (G.onEdges (p.cycleEdges j)).degree v = _
  change 3 = (G.onEdges (p.cycleEdges j)).degree v+1 at total
  omega

noncomputable def slotCopies (s : Slot) : Finset E := univ.filter (fun e => p.lifted.slot e = s ∧ p.lifted.label e = none)

theorem mem_slotCopies {e : E} {s : Slot} : e ∈ p.slotCopies s ↔ p.lifted.slot e = s ∧ p.lifted.label e = none := by
  simp [slotCopies]

theorem real_mem_slot (s : Slot) : (p.edge s).val ∈ p.slotCopies s :=
  p.mem_slotCopies.mpr ⟨p.lifted_edge_slot s,p.lifted_edge_label s⟩

theorem slot_subset_cycle {s : Slot} {j : Row} (outside : s ∉ rowSlots j) : p.slotCopies s ⊆ p.cycleEdges j := by
  intro e he
  obtain ⟨eq,base⟩ := p.mem_slotCopies.mp he
  exact p.mem_cycleEdges.mpr ⟨base,eq ▸ outside⟩

theorem degree_slotCopies (v : V) {s : Slot} (hit : s ∈ vertexSlots (p.project v)) :
    (G.onEdges (p.slotCopies s)).degree v = 1 := by
  obtain ⟨e,good,uniq⟩ := p.slot_star v hit
  rw [G.degree_onEdges]
  apply card_eq_one.mpr
  refine ⟨e,?_⟩
  ext f
  simp only [mem_filter,p.mem_slotCopies,mem_singleton]
  exact ⟨fun ⟨use,inc⟩ => uniq f ⟨inc,use⟩,fun eq => eq ▸ ⟨good.2,good.1⟩⟩

theorem odd_fiber_inter_component {j : Row} (C : (G.onEdges (p.cycleEdges j)).bundleSupport.ConnectedComponent)
    {w : PetersenVertex} {s : Slot} (hit : s ∈ vertexSlots w) (outside : s ∉ rowSlots j) :
    Odd (C.supp.toFinset ∩ vertexFiber p.project w).card ↔ (G.ends (p.edge s).val).1 ∈ C.supp := by
  classical
  let U := C.supp.toFinset ∩ vertexFiber p.project w
  let S := p.slotCopies s
  let H := G.onEdges S
  let edge : S := ⟨(p.edge s).val,p.real_mem_slot s⟩
  have deg (v : V) (hv : v ∈ U) : H.degree v = 1 :=
    p.degree_slotCopies v ((mem_vertexFiber.mp (mem_inter.mp hv).2).symm ▸ hit)
  have book := H.sum_degree_shore U
  rw [sum_congr rfl deg,sum_const,nsmul_eq_mul,Nat.mul_one] at book
  let x := (G.ends edge.val).1
  let y := (G.ends edge.val).2
  have locus (k : S) : (G.ends k.val).1 ∈ C.supp.toFinset ↔ (G.ends k.val).2 ∈ C.supp.toFinset :=
    component_edges_closed C (p.slot_subset_cycle outside k.property)
  have meets : p.project x = w ∨ p.project y = w := by
    have read := (p.layout.incident_iff (p.edge s) w).mpr (by rwa [← p.slots,p.slot_edge])
    rcases read with h | h <;> first | exact Or.inl h.symm | exact Or.inr h.symm
  have ext : p.project x ≠ p.project y := (p.edge s).property
  have boundary (k : S) : k ∈ H.boundaryEdges U ↔ k = edge ∧ x ∈ C.supp := by
    have cut := H.crosses_iff_ends U k
    simp only [boundaryEdges,mem_filter,mem_univ,true_and,cut]
    change (((G.ends k.val).1 ∈ U ∨ (G.ends k.val).2 ∈ U) ∧
      ¬ ((G.ends k.val).1 ∈ U ∧ (G.ends k.val).2 ∈ U)) ↔ _
    have cl := locus k
    simp only [U,mem_inter,mem_vertexFiber,Set.mem_toFinset] at cl ⊢
    constructor
    · intro cross
      have diff : p.project (G.ends k.val).1 ≠ p.project (G.ends k.val).2 := by
        intro eq
        rw [eq] at cross
        exact cross.2 (cross.1.elim (fun h => ⟨h,cl.mp h.1,h.2⟩) (fun h => ⟨⟨cl.mpr h.1,h.2⟩,h⟩))
      obtain ⟨slot,base⟩ := p.mem_slotCopies.mp k.property
      have eq := p.lifted_surviving diff base
      rw [slot] at eq
      have physical : k = edge := Subtype.ext eq
      refine ⟨physical,?_⟩
      change (G.ends edge.val).1 ∈ C.supp
      rw [← physical]
      exact cross.1.elim And.left (fun h => cl.mpr h.1)
    · rintro ⟨rfl,mem⟩
      change x ∈ C.supp ↔ y ∈ C.supp at cl
      change ((x ∈ C.supp ∧ p.project x = w ∨ y ∈ C.supp ∧ p.project y = w) ∧
        ¬ ((x ∈ C.supp ∧ p.project x = w) ∧ (y ∈ C.supp ∧ p.project y = w)))
      exact ⟨meets.elim (fun h => Or.inl ⟨mem,h⟩) (fun h => Or.inr ⟨cl.mp mem,h⟩),
        fun h => ext (h.1.2.trans h.2.2.symm)⟩
  by_cases inside : x ∈ C.supp
  · have eq : H.boundaryEdges U = {edge} := by ext k; simp only [boundary,inside,and_true,mem_singleton]
    rw [eq,card_singleton] at book
    exact ⟨fun _ => inside,fun _ => ⟨_,book⟩⟩
  · have eq : H.boundaryEdges U = ∅ := by ext k; simp only [boundary,inside,and_false,notMem_empty]
    rw [eq,card_empty] at book
    change U.card = 2*H.inducedEdgeCount U+0 at book
    refine ⟨?_,fun h => (inside h).elim⟩
    rintro ⟨k,hk⟩
    change U.card = _ at hk
    omega

end Overfull.V64.PetersenPacking
