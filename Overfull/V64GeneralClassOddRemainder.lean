import Overfull.V64GeneralClassAlternatingShore
import Overfull.V64GeneralClassComponentParity
import Overfull.V64GeneralClassCriticalEdges
import Overfull.V64CriticalOverfullFactors

/-! Adding back a critical edge to its two-color alternating path closes
one odd cycle. The other components are paths or even cycles. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Overfull.V64.Multigraph V E}

/-- A component of a graph of maximum degree two is an odd cycle precisely
when all its vertices have degree two and its order is odd. -/
def OneOddCycleMaxTwo (F : Finset E) : Prop :=
  (∀ v, (G.onEdges F).degree v ≤ 2) ∧
  ∃! C : (G.onEdges F).bundleSupport.ConnectedComponent,
    Odd C.supp.toFinset.card ∧ ∀ v ∈ C.supp, (G.onEdges F).degree v = 2

theorem IsMatching.degree_missing {A : Finset E} (matchA : G.IsMatching A) (v : V) :
    (G.onEdges A).degree v = if v ∈ G.uncoveredBy A then 0 else 1 := by
  rw [matchA.degree_eq G]
  simp only [G.mem_uncoveredBy]
  split_ifs <;> tauto

theorem odd_cycle_after_deletion {D : ℕ} (e : E) (c : (univ.erase e) → Fin D)
    (hc : (G.onEdges (univ.erase e)).Proper c) (bad : ¬ G.Colorable D) {a b : Fin D}
    (ma : (G.ends e).1 ∈ G.uncoveredBy (deletionClass e c a))
    (mb : (G.ends e).2 ∈ G.uncoveredBy (deletionClass e c b)) :
    G.OneOddCycleMaxTwo (insert e (deletionClass e c a ∪ deletionClass e c b)) := by
  classical
  let x := (G.ends e).1
  let y := (G.ends e).2
  let A := deletionClass e c a
  let B := deletionClass e c b
  let F := insert e (A ∪ B)
  let H := G.onEdges F
  have ab : a ≠ b := fun eq => G.disjoint_missing_at_ends e hc bad a ma (eq.symm ▸ mb)
  have both := deletionClass_disjoint e c ab
  have matchA := G.deletionClass_matching e hc a
  have matchB := G.deletionClass_matching e hc b
  have ne : x ≠ y := G.loopless e
  have ea : e ∉ A := deleted_not_mem_class e c a
  have eb : e ∉ B := deleted_not_mem_class e c b
  have inc : e ∈ F := mem_insert_self ..
  have subA : A ⊆ F := fun _ h => mem_insert_of_mem (mem_union_left _ h)
  have add (v : V) : H.degree v = (if G.Incident v e then 1 else 0) +
      (if v ∈ G.uncoveredBy A then 0 else 1) + (if v ∈ G.uncoveredBy B then 0 else 1) := by
    rw [← matchA.degree_missing v,← matchB.degree_missing v,Nat.add_assoc,← G.degree_onEdges_union both]
    rw [G.degree_onEdges,G.degree_onEdges]
    by_cases h : G.Incident v e <;> simp [F,filter_insert,ea,eb,h,Nat.add_comm] <;> rfl
  obtain ⟨U,xU,yU,closed,miss⟩ := deletion_alternating_shore e c hc bad ma mb
  have xA : x ∈ G.uncoveredBy A := ma
  have yB : y ∈ G.uncoveredBy B := mb
  have degree (v : V) : H.degree v ≤ 2 := by
    rw [add]
    by_cases h : G.Incident v e
    · rcases h with hx | hy
      · change v = x at hx
        subst v
        simp only [xA,ite_true]
        split_ifs <;> omega
      · change v = y at hy
        subst v
        simp only [yB,ite_true]
        split_ifs <;> omega
    · simp only [h,ite_false,Nat.zero_add]
      split_ifs <;> omega
  let C := H.bundleSupport.connectedComponentMk x
  have xC : x ∈ C.supp := rfl
  have localU (v : V) (hv : v ∈ C.supp) : v ∈ U :=
    (reachable_preserves (G := H) (P := fun w => w ∈ U) (fun k => closed k.val k.property)
      (C.reachable_of_mem_supp xC hv)).mp xU
  have regular (v : V) (hv : v ∈ C.supp) : H.degree v = 2 := by
    obtain ⟨atx,aty⟩ := miss v (localU v hv)
    change (v ∈ G.uncoveredBy A ↔ v = x) at atx
    change (v ∈ G.uncoveredBy B ↔ v = y) at aty
    simp only [add,atx,aty]
    simp only [show G.Incident v e ↔ v = x ∨ v = y from Iff.rfl]
    split_ifs <;> grind
  have missing : C.supp.toFinset ∩ G.uncoveredBy A = {x} := by
    ext v
    rw [mem_inter,Set.mem_toFinset,mem_singleton]
    exact ⟨fun ⟨hv,ha⟩ => (miss v (localU v hv)).1.mp ha,fun eq => eq ▸ ⟨xC,xA⟩⟩
  have localCount := component_missing_parity matchA subA C
  rw [missing,card_singleton] at localCount
  refine ⟨degree,C,⟨⟨_,localCount⟩,regular⟩,?_⟩
  rintro Q ⟨odd,two⟩
  by_contra diff
  have noX : x ∉ Q.supp := fun h => diff ((Q.mem_supp_iff x).mp h).symm
  have noY : y ∉ Q.supp := by
    have eq := component_edges_closed Q inc
    simpa only [Set.mem_toFinset] using mt eq.mpr (show x ∉ Q.supp.toFinset from fun h => noX (Set.mem_toFinset.mp h))
  have noMissing : Q.supp.toFinset ∩ G.uncoveredBy A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨vQ,hole⟩ := mem_inter.mp hv
    have read := two v (Set.mem_toFinset.mp vQ)
    have away : ¬ G.Incident v e := fun (h : v = x ∨ v = y) =>
      h.elim (fun eq => noX (eq ▸ Set.mem_toFinset.mp vQ)) (fun eq => noY (eq ▸ Set.mem_toFinset.mp vQ))
    change H.degree v = 2 at read
    rw [add,ite_eq_right away,ite_eq_left hole] at read
    split_ifs at read <;> omega
  have counts := component_missing_parity matchA subA Q
  rw [noMissing,card_empty] at counts
  obtain ⟨k,hk⟩ := odd
  omega

theorem odd_remainder_of_colorable_deletion {D : ℕ} (degrees : ∀ v, G.degree v ≤ D)
    (bad : ¬ G.Colorable D) (e : E) (col : (G.onEdges (univ.erase e)).Colorable D) :
    ∃ (F : Finset E) (M : Fin (D-2) → Finset E), G.OneOddCycleMaxTwo F ∧ G.PartitionsComplement F M := by
  obtain ⟨c,hc⟩ := col
  have missing (v : V) (inc : G.Incident v e) : ∃ a : Fin D, v ∈ G.uncoveredBy (deletionClass e c a) := by
    have less := G.deletion_degree_at e inc
    have count := G.card_missing_classes e hc v
    have max := degrees v
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (univ.filter fun i => v ∈ G.uncoveredBy (deletionClass e c i)).card by omega)
    exact ⟨a,(mem_filter.mp ha).2⟩
  obtain ⟨a,ma⟩ := missing (G.ends e).1 (Or.inl rfl)
  obtain ⟨b,mb⟩ := missing (G.ends e).2 (Or.inr rfl)
  have ab : a ≠ b := fun eq => G.disjoint_missing_at_ends e hc bad a ma (eq.symm ▸ mb)
  obtain ⟨M,_,part,_⟩ := G.partition_from_deletion e c hc a b ab
  exact ⟨_,M,odd_cycle_after_deletion e c hc bad ma mb,part⟩

end Overfull.V64.Multigraph
