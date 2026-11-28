import Overfull.BalancePaletteCounts
import Overfull.ExteriorCores

/-! Incidence parity survives the insertion of within-part edges. -/

namespace Overfull.ExteriorParity
open Finset SimpleGraph KempeSelection PaletteBounds BalancePaletteCounts
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem count_by_edges {d : ℕ} (f : G.lineGraph.Coloring (Fin d)) (c : Fin d) (A : Finset V) :
    (A.filter (fun v => hit f v c)).card =
      ∑ e ∈ colorClass f c, (e.val.toFinset ∩ A).card := by
  have eq : A.filter (fun v => hit f v c) = (colorClass f c).biUnion (fun e => e.val.toFinset ∩ A) := by
    ext v
    constructor
    · intro hv
      obtain ⟨av,e,mem,col⟩ := mem_filter.mp hv
      exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,col⟩,
        mem_inter.mpr ⟨Sym2.mem_toFinset.mpr mem,av⟩⟩
    · intro hv
      obtain ⟨e,he,hm⟩ := mem_biUnion.mp hv
      exact mem_filter.mpr ⟨(mem_inter.mp hm).2,e,Sym2.mem_toFinset.mp (mem_inter.mp hm).1,(mem_filter.mp he).2⟩
  rw [eq,card_biUnion]
  intro e he e' hf ne
  apply Finset.disjoint_left.mpr
  intro v h h'
  exact f.valid (lineGraph_adj_iff_exists.mpr ⟨ne,v,Sym2.mem_toFinset.mp (mem_inter.mp h).1,
    Sym2.mem_toFinset.mp (mem_inter.mp h').1⟩) ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)

theorem insertion_parity (H J : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel J.Adj]
    (sub : H ≤ J) {d : ℕ} (f : H.lineGraph.Coloring (Fin d)) (g : J.lineGraph.Coloring (Fin d))
    (keep : ∀ e : H.edgeSet, g ⟨e.val,edgeSet_mono sub e.property⟩=f e) (A : Finset V)
    (inside : ∀ u v, J.Adj u v → ¬H.Adj u v → (u ∈ A ↔ v ∈ A)) (c : Fin d) :
    Even (((A.filter (fun v => hit g v c)).card : ℤ) - (A.filter (fun v => hit f v c)).card) := by
  let m : H.edgeSet ↪ J.edgeSet := ⟨fun e => ⟨e.val,edgeSet_mono sub e.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun z : J.edgeSet => z.val) h)⟩
  let old := (colorClass f c).map m
  let all := colorClass g c
  have hold : old ⊆ all := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_map.mp he
    exact mem_filter.mpr ⟨mem_univ _,(keep x).trans (mem_filter.mp hx).2⟩
  let k (e : J.edgeSet) := (e.val.toFinset ∩ A).card
  have oldCount : (∑ e ∈ old,k e) = ∑ e ∈ colorClass f c, (e.val.toFinset ∩ A).card := sum_map _ _ _
  have add := sum_sdiff (f := k) hold
  have even (e : J.edgeSet) (he : e ∈ all \ old) : k e =
      (if e.val.out.1 ∈ A then 1 else 0) + (if e.val.out.1 ∈ A then 1 else 0) := by
    let u := e.val.out.1
    let v := e.val.out.2
    have eq : e.val=s(u,v) := e.val.out_eq.symm
    have adj : J.Adj u v := J.mem_edgeSet.mp (eq ▸ e.property)
    have no : ¬ H.Adj u v := by
      intro h
      let x : H.edgeSet := ⟨e.val,eq ▸ H.mem_edgeSet.mpr h⟩
      have col := (mem_filter.mp (mem_sdiff.mp he).1).2
      exact (mem_sdiff.mp he).2 (mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,(keep x).symm.trans col⟩,rfl⟩)
    have iff := inside u v adj no
    change (e.val.toFinset ∩ A).card = (if u∈A then 1 else 0) + (if u∈A then 1 else 0)
    by_cases hu : u∈A
    · have hv := iff.mp hu
      have subset : e.val.toFinset ⊆ A := by
        intro w hw
        have mem := Sym2.mem_toFinset.mp hw
        rw [eq] at mem
        rcases Sym2.mem_iff.mp mem with rfl|rfl
        · exact hu
        · exact hv
      rw [inter_eq_left.mpr subset,Sym2.card_toFinset_of_not_isDiag _ (J.not_isDiag_of_mem_edgeSet e.property)]
      simp [hu]
    · have hv := mt iff.mpr hu
      have empty : e.val.toFinset ∩ A=∅ := by
        rw [eq,Sym2.toFinset_mk_eq]
        ext w
        simp only [mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
        rintro ⟨rfl|rfl,hw⟩
        · exact hu hw
        · exact hv hw
      simp [empty,hu]
  let extra := ∑ e ∈ all \ old, if e.val.out.1 ∈ A then 1 else 0
  have rem : (∑ e ∈ all \ old,k e) = extra+extra := (sum_congr rfl even).trans (sum_add_distrib ..)
  rw [count_by_edges,count_by_edges,←oldCount]
  change Even ((↑(∑ e ∈ all,k e) : ℤ) - ↑(∑ e ∈ old,k e))
  exact ⟨extra,by omega⟩

end Overfull.ExteriorParity
