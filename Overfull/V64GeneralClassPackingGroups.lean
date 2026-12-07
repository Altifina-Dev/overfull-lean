import Overfull.V64GeneralClassPackingComplement

/-! Corollary 11.5(3). Reserve the whole two-factor for a specified
part of size at least two and distribute the remaining perfect matchings. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype E] {G : Overfull.V64.Multigraph V E}

def DegreePartition {s : ℕ} (d : Fin s → ℕ) : Prop :=
  ∃ A : Fin s → Finset E, univ.biUnion A = univ ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    ∀ i, (G.onEdges (A i)).Regular (d i)

theorem degreePartition_of_packing {s D : ℕ} {d : Fin s → ℕ} (total : ∑ i, d i = D)
    {j : Fin s} (large : 2 ≤ d j) (reg : G.Regular D) (pack : G.DisjointPerfectPacking (D-2)) :
    G.DegreePartition d := by
  classical
  obtain ⟨M,perfect,apart⟩ := pack
  let n (i : Fin s) := if i = j then d i-2 else d i
  have split (i : Fin s) : n i + (if i = j then 2 else 0) = d i := by
    by_cases h : i = j <;> simp [n,h]
    omega
  have sum := sum_congr (s₁ := univ) rfl (fun i _ => split i)
  rw [sum_add_distrib,total] at sum
  simp only [sum_ite_eq',mem_univ,ite_true] at sum
  let I := (i : Fin s) × Fin (n i)
  have size : Fintype.card I = D-2 := by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; omega
  let ν : I ≃ Fin (D-2) := Fintype.equivFinOfCardEq size
  let group (i : Fin s) := univ.filter (fun t : Fin (D-2) => (ν.symm t).1 = i)
  have groupCard (i : Fin s) : (group i).card = n i := by
    let f : Fin (n i) ↪ Fin (D-2) := ⟨fun a => ν ⟨i,a⟩,fun a b eq => by
      exact Sigma.mk.inj_iff.mp (ν.injective eq) |>.2 |> eq_of_heq⟩
    have eq : group i = univ.map f := by
      ext t
      obtain ⟨⟨a,b⟩,rfl⟩ := ν.surjective t
      simp only [group,mem_filter,mem_univ,true_and,Equiv.symm_apply_apply,mem_map]
      constructor
      · rintro rfl
        exact ⟨b,rfl⟩
      · rintro ⟨x,h⟩
        exact (congrArg Sigma.fst (ν.injective h)).symm
    rw [eq,card_map,card_univ,Fintype.card_fin]
  let B (i : Fin s) := (group i).biUnion M
  let leftover := (univ.biUnion M)ᶜ
  let A (i : Fin s) := if i = j then B i ∪ leftover else B i
  have allB (i) : B i ⊆ univ.biUnion M := by
    intro e he
    obtain ⟨t,_,h⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨t,mem_univ _,h⟩
  have safe (i) : Disjoint (B i) leftover := disjoint_compl_right.mono_left (allB i)
  have distinct (i l : Fin s) (ne : i ≠ l) : Disjoint (B i) (B l) := by
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨a,ha,ae⟩ := mem_biUnion.mp he
    obtain ⟨b,hb,be⟩ := mem_biUnion.mp hf
    have ab : a = b := by by_contra h; exact disjoint_left.mp (apart a b h) ae be
    subst b
    exact ne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have regularB (i v) : (G.onEdges (B i)).degree v = n i :=
    (perfect_union_degree perfect apart (group i) v).trans (groupCard i)
  have regularL : (G.onEdges leftover).Regular 2 := by
    have left := remaining_packing_regular perfect apart reg
    simpa only [Fintype.card_fin,show D-(D-2) = 2 by omega] using left
  refine ⟨A,eq_univ_iff_forall.mpr ?_,?_,?_⟩
  · intro e
    by_cases inM : e ∈ univ.biUnion M
    · obtain ⟨t,_,mt⟩ := mem_biUnion.mp inM
      let i := (ν.symm t).1
      have eB : e ∈ B i := mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,rfl⟩,mt⟩
      refine mem_biUnion.mpr ⟨i,mem_univ _,?_⟩
      by_cases h : i = j
      · exact (show A i = B i ∪ leftover by simp [A,h]) ▸ mem_union_left _ eB
      · simpa only [A,ite_eq_right h] using eB
    · exact mem_biUnion.mpr ⟨j,mem_univ _,by simp [A,leftover,inM]⟩
  · intro i l ne
    by_cases hi : i = j <;> by_cases hl : l = j
    · exact (ne (hi.trans hl.symm)).elim
    · simpa [A,hi,hl] using disjoint_union_left.mpr ⟨distinct i l ne,(safe l).symm⟩
    · simpa [A,hi,hl] using disjoint_union_right.mpr ⟨distinct i l ne,safe i⟩
    · simpa [A,hi,hl] using distinct i l ne
  · intro i v
    by_cases h : i = j
    · rw [show A i = B i ∪ leftover by simp [A,h],G.degree_onEdges_union (safe i),regularB,regularL]
      simpa only [h,ite_true] using split i
    · rw [show A i = B i by simp [A,h],regularB]
      simp [n,h]

end Overfull.V64.Multigraph
