import Overfull.V64GeneralClassPackingFamily
import Overfull.V64CriticalFactors

/-! Degree accounting for disjoint perfect matchings and their complement.
A regular graph with all but one factor already packed is factorable. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E I : Type*} [Fintype E] {G : Overfull.V64.Multigraph V E}

omit [Fintype E] in
theorem perfect_union_degree {M : I → Finset E} (perfect : ∀ i, G.IsPerfectMatching (M i))
    (apart : ∀ i j, i ≠ j → Disjoint (M i) (M j)) (s : Finset I) (v : V) :
    (G.onEdges (s.biUnion M)).degree v = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [G.degree_onEdges]
    simp
  | insert i s hi ih =>
    have dis : Disjoint (M i) (s.biUnion M) := by
      apply disjoint_left.mpr
      intro e he union
      obtain ⟨j,hj,h⟩ := mem_biUnion.mp union
      exact disjoint_left.mp (apart i j (fun eq => hi (eq ▸ hj))) he h
    rw [biUnion_insert,card_insert_of_notMem hi,G.degree_onEdges_union dis,ih,(perfect i).1.degree_eq G]
    rw [ite_eq_left ((perfect i).2 v),Nat.add_comm]

theorem remaining_packing_regular [Fintype I] {M : I → Finset E} (perfect : ∀ i, G.IsPerfectMatching (M i))
    (apart : ∀ i j, i ≠ j → Disjoint (M i) (M j)) {D : ℕ} (reg : G.Regular D) :
    (G.onEdges (univ.biUnion M)ᶜ).Regular (D-Fintype.card I) := by
  classical
  intro v
  let U := univ.biUnion M
  have inside : (G.onEdges U).degree v = Fintype.card I := (perfect_union_degree perfect apart univ v).trans card_univ
  have split := G.degree_onEdges_union (disjoint_compl_right (a := U)) v
  have whole : (G.onEdges (U ∪ Uᶜ)).degree v = D := by
    rw [union_compl,G.degree_onEdges]
    exact (by simpa only [degree,incidentEdges] using reg v)
  change (G.onEdges Uᶜ).degree v = _
  rw [whole,inside] at split
  omega

omit [Fintype E] in
theorem perfect_of_regular_one {F : Finset E} (reg : (G.onEdges F).Regular 1) : G.IsPerfectMatching F := by
  have unique (v : V) : ∃! e, e ∈ F ∧ G.Incident v e := by
    have d := reg v
    rw [G.degree_onEdges] at d
    obtain ⟨e,he⟩ := card_eq_one.mp d
    have iff (f : E) : f ∈ F ∧ G.Incident v f ↔ f = e := by
      rw [← mem_filter (p := G.Incident v),he,mem_singleton]
    exact ⟨e,(iff e).mpr rfl,fun f h => (iff f).mp h⟩
  constructor
  · intro v e f he hf ae af
    obtain ⟨x,_,u⟩ := unique v
    exact (u e ⟨he,ae⟩).trans (u f ⟨hf,af⟩).symm
  · intro v
    obtain ⟨e,⟨he,hv⟩,_⟩ := unique v
    exact ⟨e,he,hv⟩

theorem packing_max_of_nonfactorizable {D k : ℕ} (hd : 0 < D) (reg : G.Regular D)
    (bad : ¬ G.OneFactorization D) (pack : G.DisjointPerfectPacking k) : k ≤ D-2 := by
  classical
  by_contra! h
  obtain ⟨P,perf,dis⟩ := pack
  have enough : D-1 ≤ k := by omega
  let M (i : Fin (D-1)) := P (Fin.castLE enough i)
  have perfect (i) : G.IsPerfectMatching (M i) := perf _
  have apart (i j) (ne : i ≠ j) : Disjoint (M i) (M j) :=
    dis _ _ (fun eq => ne (Fin.ext (congrArg (fun x : Fin k => x.val) eq)))
  let leftover := (univ.biUnion M)ᶜ
  have reg1 : (G.onEdges leftover).Regular 1 := by
    have h := remaining_packing_regular perfect apart reg
    simpa only [Fintype.card_fin,show D-(D-1) = 1 by omega] using h
  let I := Option (Fin (D-1))
  let C (i : I) := i.elim leftover M
  have full (e : E) : ∃ i, e ∈ C i := by
    by_cases inside : e ∈ univ.biUnion M
    · obtain ⟨i,_,hit⟩ := mem_biUnion.mp inside
      exact ⟨some i,hit⟩
    · exact ⟨none,mem_compl.mpr inside⟩
  have matchC (i : I) : G.IsPerfectMatching (C i) := by
    cases i with
    | none => exact perfect_of_regular_one reg1
    | some i => exact perfect i
  let ν : I ≃ Fin D := Fintype.equivFinOfCardEq (by rw [Fintype.card_option,Fintype.card_fin]; omega)
  apply bad
  apply (G.colorable_iff_oneFactorization_of_regular reg).mp
  refine ⟨fun e => ν (full e).choose,?_⟩
  intro v e f ae af eq
  have same := ν.injective eq
  exact (matchC (full f).choose).1 (same ▸ (full e).choose_spec) (full f).choose_spec ae af

end Overfull.V64.Multigraph
