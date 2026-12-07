import Overfull.V64BoundaryCompletionOpen

/-! The parity of a selected color after the auxiliary edges are erased, in
the proof of Theorem 4.1: "Erase all auxiliary edges. Before erasure, each
selected color had even degree at every label; its auxiliary edges
contributed one incidence precisely at each odd label. Thus its remaining
edges have coverage parity `p_j` at each label `j`." The edges of one color
are the edges of the circuits of that color, and every circuit meets every
edge cut of the labels an even number of times. -/

namespace Overfull.V64

open Finset ContractCircuit
open scoped Classical

theorem selectedColorParity : SelectedColorParity := by
  intro X P E T C _ A cs real paint edgeColor unique cover realizes a side
  obtain ⟨Ta,hTa⟩ : ∃ Ta : Finset T, Ta = univ.filter fun i => paint i = a := ⟨_,rfl⟩
  rw [← hTa]
  have listSum : ((Ta.toList.map cs).map Circuit.edges).sum = ∑ i ∈ Ta, (cs i).edges := by
    rw [List.map_map,Finset.sum_map_toList]
    rfl
  have partition : ((univ.filter fun e : real => edgeColor e = a).val.map Subtype.val) +
      (Ta.val.map fun i => (cs i).edges.filter fun e => e ∉ real).sum =
      ((Ta.toList.map cs).map Circuit.edges).sum := by
    rw [listSum]
    ext e
    rw [Multiset.count_add]
    have auxCount : Multiset.count e
        (Ta.val.map fun i => (cs i).edges.filter fun e => e ∉ real).sum =
        ∑ i ∈ Ta, Multiset.count e ((cs i).edges.filter fun e => e ∉ real) :=
      Multiset.count_sum' (s := Ta) (a := e)
        (f := fun i => (cs i).edges.filter fun e => e ∉ real)
    have allCount : Multiset.count e (∑ i ∈ Ta, (cs i).edges) =
        ∑ i ∈ Ta, Multiset.count e (cs i).edges := Multiset.count_sum'
    rw [auxCount,allCount]
    by_cases he : e ∈ real
    · have zero : ∑ i ∈ Ta, Multiset.count e ((cs i).edges.filter fun e => e ∉ real) = 0 :=
        Finset.sum_eq_zero fun i _ =>
          Multiset.count_eq_zero_of_notMem fun h => (Multiset.mem_filter.mp h).2 he
      rw [zero,Nat.add_zero]
      obtain ⟨i₀,hi₀⟩ := cover e he
      have one : Multiset.count e (cs i₀).edges = 1 :=
        Multiset.count_eq_one_of_mem (cs i₀).distinctEdges hi₀
      have others : ∀ i ∈ Ta, i ≠ i₀ → Multiset.count e (cs i).edges = 0 := fun i _ ne =>
        Multiset.count_eq_zero_of_notMem fun h => ne (unique i i₀ e h hi₀)
      have color : edgeColor ⟨e,he⟩ = paint i₀ := realizes.1 i₀ ⟨e,he⟩ hi₀
      have copy : Multiset.count e
          ((univ.filter fun e : real => edgeColor e = a).val.map Subtype.val) =
          Multiset.count (⟨e,he⟩ : real) (univ.filter fun e : real => edgeColor e = a).val :=
        Multiset.count_map_eq_count' _ _ Subtype.val_injective ⟨e,he⟩
      rw [copy]
      by_cases mem : i₀ ∈ Ta
      · have pa : paint i₀ = a := by
          rw [hTa] at mem
          exact (mem_filter.mp mem).2
        rw [Finset.sum_eq_single_of_mem i₀ mem others,one]
        exact Multiset.count_eq_one_of_mem (univ.filter fun e : real => edgeColor e = a).nodup
          (mem_filter.mpr ⟨mem_univ _,color.trans pa⟩)
      · have pa : paint i₀ ≠ a := fun eq => mem (by
          rw [hTa]
          exact mem_filter.mpr ⟨mem_univ _,eq⟩)
        have zeroAll : ∑ i ∈ Ta, Multiset.count e (cs i).edges = 0 :=
          Finset.sum_eq_zero fun i hi => others i hi fun eq => mem (eq ▸ hi)
        rw [zeroAll]
        exact Multiset.count_eq_zero_of_notMem fun h =>
          pa (color.symm.trans (mem_filter.mp h).2)
    · have left : Multiset.count e
          ((univ.filter fun e : real => edgeColor e = a).val.map Subtype.val) = 0 :=
        Multiset.count_eq_zero_of_notMem fun h => by
          obtain ⟨x,_,eq⟩ := Multiset.mem_map.mp h
          exact he (eq ▸ x.property)
      rw [left,Nat.zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Multiset.count_filter,ite_eq_left he]
  exact ColorCircuits.parity_after_aux A (Ta.toList.map cs) _ _ partition side

end Overfull.V64
