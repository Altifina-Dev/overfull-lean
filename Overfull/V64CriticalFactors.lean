import Overfull.V64CriticalDensityTheorem
import Overfull.V64CoreBounds
import Overfull.V64SplitBundles
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Matchings, uncovered vertices, and the odd component of the two-factor
in Corollary 12.1(2). Components are taken in the simple support, so two
parallel edges form an even component of a two-factor. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E)

def SpanningTwoFactor (F : Finset E) : Prop := (G.onEdges F).Regular 2

def TwoFactorWithOneOddCycle (F : Finset E) : Prop :=
  G.SpanningTwoFactor F ∧
  ∃! C : (G.onEdges F).bundleSupport.ConnectedComponent, Odd C.supp.toFinset.card

noncomputable def uncoveredBy (M : Finset E) : Finset V :=
  univ.filter fun v => ¬ ∃ e ∈ M, G.Incident v e

theorem mem_uncoveredBy (M : Finset E) (v : V) :
    v ∈ G.uncoveredBy M ↔ ¬ ∃ e ∈ M, G.Incident v e := by simp [uncoveredBy]

omit [Fintype V] [Fintype E] in
theorem IsMatching.degree_eq {M : Finset E} (matchM : G.IsMatching M) (v : V) :
    (G.onEdges M).degree v = if ∃ e ∈ M, G.Incident v e then 1 else 0 := by
  rw [G.degree_onEdges]
  split_ifs with h
  · obtain ⟨e,he,hv⟩ := h
    apply card_eq_one.mpr
    refine ⟨e,?_⟩
    ext f
    simp only [mem_filter,mem_singleton]
    exact ⟨fun h => matchM h.1 he h.2 hv,fun eq => eq ▸ ⟨he,hv⟩⟩
  · apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun f hf => h ⟨f,(mem_filter.mp hf).1,(mem_filter.mp hf).2⟩

omit [Fintype V] [Fintype E] in
theorem degree_onEdges_union {A B : Finset E} (disj : Disjoint A B) (v : V) :
    (G.onEdges (A ∪ B)).degree v = (G.onEdges A).degree v + (G.onEdges B).degree v := by
  simp only [degree_onEdges,filter_union]
  exact card_union_of_disjoint (disj.mono (filter_subset _ _) (filter_subset _ _))

/-- The factor consists of two disjoint matchings, each missing one endpoint
of the distinguished edge, together with that edge itself. -/
theorem twoFactor_of_almost_perfect (e : E) {A B : Finset E}
    (ma : G.IsMatching A) (mb : G.IsMatching B) (disj : Disjoint A B)
    (ea : e ∉ A) (eb : e ∉ B)
    (xa : G.uncoveredBy A = {(G.ends e).1}) (xb : G.uncoveredBy B = {(G.ends e).2}) :
    G.TwoFactorWithOneOddCycle (insert e (A ∪ B)) := by
  let F := insert e (A ∪ B)
  have miss (M : Finset E) {x : V} (h : G.uncoveredBy M = {x}) (v : V) :
      (∃ f ∈ M, G.Incident v f) ↔ v ≠ x := by
    have H := G.mem_uncoveredBy M v
    rw [h,mem_singleton] at H
    exact ⟨fun present same => H.mp same present,fun ne => not_not.mp (fun no => ne (H.mpr no))⟩
  have da (v : V) : (G.onEdges A).degree v = if v = (G.ends e).1 then 0 else 1 := by
    rw [ma.degree_eq G]
    have h := miss A xa v
    split_ifs with hit same same <;> first | rfl | exact (h.mp hit same).elim | exact (hit (h.mpr same)).elim
  have db (v : V) : (G.onEdges B).degree v = if v = (G.ends e).2 then 0 else 1 := by
    rw [mb.degree_eq G]
    have h := miss B xb v
    split_ifs with hit same same <;> first | rfl | exact (h.mp hit same).elim | exact (hit (h.mpr same)).elim
  have no : e ∉ A ∪ B := by simp [ea,eb]
  have add (v : V) : (G.onEdges F).degree v =
      (if G.Incident v e then 1 else 0) + (G.onEdges A).degree v + (G.onEdges B).degree v := by
    rw [Nat.add_assoc, ← G.degree_onEdges_union disj]
    rw [G.degree_onEdges,G.degree_onEdges]
    by_cases h : G.Incident v e <;> simp [F,filter_insert,no,h,Nat.add_comm]
  have subA : A ⊆ F := fun _ h => mem_insert_of_mem (mem_union_left _ h)
  let H := (G.onEdges F).bundleSupport
  have parity (C : H.ConnectedComponent) : Odd C.supp.toFinset.card ↔ (G.ends e).1 ∈ C.supp := by
    let U := C.supp.toFinset
    have closed (f : A) : (G.ends f.val).1 ∈ U ↔ (G.ends f.val).2 ∈ U := by
      let g : F := ⟨f.val,subA f.property⟩
      have adj : H.Adj (G.ends f.val).1 (G.ends f.val).2 :=
        ((G.onEdges F).edge_mem_bundleSupport _).mpr ⟨g,(G.onEdges F).mem_bundle_iff.mpr rfl⟩
      simpa only [U,Set.mem_toFinset] using C.mem_supp_congr_adj adj
    have empty : ((G.onEdges A).boundaryEdges U).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro f hf
      have crossing := ((G.onEdges A).crosses_iff_ends U f).mp (mem_filter.mp hf).2
      have h := closed f
      change ((G.ends f.val).1 ∈ U ∨ (G.ends f.val).2 ∈ U) ∧ ¬ _ at crossing
      tauto
    have sum := (G.onEdges A).sum_degree_shore U
    simp_rw [da] at sum
    rw [empty,add_zero] at sum
    have eval : (∑ v ∈ U, if v = (G.ends e).1 then 0 else 1 : ℕ) = (U.erase (G.ends e).1).card := by
      calc _ = ∑ v ∈ U, if v ≠ (G.ends e).1 then 1 else 0 := by
             apply sum_congr rfl
             intro v _
             split_ifs <;> tauto
           _ = _ := by
             rw [← card_filter]
             congr 1
             ext v
             simp [and_comm]
    rw [eval] at sum
    by_cases inside : (G.ends e).1 ∈ U
    · rw [card_erase_of_mem inside] at sum
      have pos := card_pos.mpr ⟨_,inside⟩
      have hu : (G.ends e).1 ∈ C.supp := Set.mem_toFinset.mp inside
      exact ⟨fun _ => hu,fun _ => ⟨(G.onEdges A).inducedEdgeCount U,by change U.card = _; omega⟩⟩
    · rw [erase_eq_of_notMem inside] at sum
      have hu : (G.ends e).1 ∉ C.supp := fun h => inside (Set.mem_toFinset.mpr h)
      refine ⟨?_,fun h => (hu h).elim⟩
      rintro ⟨k,hk⟩
      change U.card = _ at hk
      omega
  constructor
  · intro v
    rw [add,da,db]
    have ne := G.loopless e
    unfold Incident
    split_ifs <;> grind
  · refine ⟨H.connectedComponentMk (G.ends e).1,(parity _).mpr rfl,?_⟩
    intro C odd
    exact ((C.mem_supp_iff _).mp ((parity C).mp odd)).symm

/-- A spanning two-factor bounds every independent set, including when a
component is a pair of vertices joined by two distinct copies. -/
theorem independent_card_of_spanningTwoFactor {F : Finset E} (reg : G.SpanningTwoFactor F)
    {I : Finset V} (indep : G.inducedEdges I = ∅) : I.card ≤ G.order/2 := by
  let K := G.onEdges F
  have empty : K.inducedEdgeCount I = 0 := by
    change (G.onEdges F).inducedEdgeCount I = _
    rw [G.inducedEdgeCount_onEdges,indep,inter_empty,card_empty]
  have d2 (v : V) : K.degree v = 2 := reg v
  have h := K.sum_degree_shore I
  have h' := K.sum_degree_shore Iᶜ
  simp only [d2,sum_const,nsmul_eq_mul,Nat.cast_id,empty,mul_zero,zero_add] at h h'
  rw [K.boundaryEdges_compl] at h'
  have compl := card_compl_add_card I
  change _ = G.order at compl
  omega

end Overfull.V64.Multigraph
