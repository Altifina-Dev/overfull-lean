import Overfull.PaletteBalance

/-! Integers counting incidences recover the actual row sizes, colour
parities, and shore equalities of a request presented to the absorber. -/
namespace Overfull.PaletteBalance
open Finset SimpleGraph PalettePacking
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [Fintype C] [DecidableRel G.Adj] [DecidableEq C] in
theorem row_sum (O : Finset G.edgeSet) (Z : Finset (V × C)) (v : V) :
    (∑ e∈O.disjSum Z, row G v e) =
      ((O.filter fun e => v∈e.val).card:ℤ)-(Z.filter fun p => p.1=v).card := by
  rw [sum_disjSum,←sum_boole,←sum_boole,sub_eq_add_neg,←sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  rintro ⟨w,c⟩ _
  by_cases h : w=v <;> simp [row,h]

omit [Fintype V] [Fintype C] [DecidableRel G.Adj] [DecidableEq V] in
theorem col_sum (O : Finset G.edgeSet) (Z : Finset (V × C)) (c : C) :
    (∑ e∈O.disjSum Z, column G (fun _ => 1) c e) =
      ((Z.filter fun p => p.2=c).card:ℤ) := by
  rw [sum_disjSum,←sum_boole]
  simp [column]

omit [Fintype V] [Fintype C] [DecidableRel G.Adj] in
theorem signed_sum (O : Finset G.edgeSet) (Z : Finset (V × C)) (A : Finset V) (c : C) :
    (∑ e∈O.disjSum Z, column G (fun v => if v∈A then 1 else -1) c e) =
      ((Z.filter fun p => p.1∈A ∧ p.2=c).card:ℤ)-(Z.filter fun p => p.1∉A ∧ p.2=c).card := by
  rw [sum_disjSum,←sum_boole,←sum_boole,←sum_sub_distrib]
  simp only [column,sum_const_zero,zero_add]
  apply sum_congr rfl
  rintro ⟨v,d⟩ _
  by_cases h : v∈A <;> by_cases e : d=c <;> simp [h,e]

omit [Fintype V] [Fintype C] [DecidableRel G.Adj] in
theorem ordinary_iff (O : Finset G.edgeSet) (Z : Finset (V × C)) :
    Balanced G none (O.disjSum Z) ↔
      (∀ v, (O.filter fun e => v∈e.val).card=(Z.filter fun p => p.1=v).card) ∧
      ∀ c, Even ((Z.filter fun p => p.2=c).card) := by
  simp only [Balanced,row_sum,col_sum,sub_eq_zero,Int.natCast_inj]
  simp

omit [Fintype V] [Fintype C] [DecidableRel G.Adj] in
theorem bipartite_iff (O : Finset G.edgeSet) (Z : Finset (V × C)) (A : Finset V) :
    Balanced G (some A) (O.disjSum Z) ↔
      (∀ v, (O.filter fun e => v∈e.val).card=(Z.filter fun p => p.1=v).card) ∧
      ∀ c, (Z.filter fun p => p.1∈A ∧ p.2=c).card=(Z.filter fun p => p.1∉A ∧ p.2=c).card := by
  simp only [Balanced,row_sum,signed_sum,sub_eq_zero,Int.natCast_inj]

omit [Fintype V] [Fintype C] [DecidableRel G.Adj] in
theorem support_eq (t : Tile G (C:=C)) :
    (PalettePacking.support G t : Set (Req G (C:=C)))=triangleSupport G t := by
  ext x
  rcases x with e|⟨v,c⟩
  · exact support_left G t e
  · exact support_right G t v c

theorem of_decomposable (shore : Option (Finset V)) (s : Finset (Req G (C:=C)))
    (P : V → Set C) (cover : Decomposable (triangleSupport G) (allowedTriangle G P) s)
    (cross : ∀ A, shore=some A → ∀ e, Crosses G A e) : Balanced G shore s := by
  classical
  obtain ⟨use,_,subset,own⟩ := cover
  let I := univ.filter use
  have covered : I.biUnion (PalettePacking.support G)=s := by
    ext e
    constructor
    · intro he
      obtain ⟨i,hi,him⟩ := mem_biUnion.mp he
      exact subset _ (mem_filter.mp hi).2 (support_eq G i ▸ him)
    · intro he
      obtain ⟨i,⟨hi,him⟩,_⟩ := own e he
      refine mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,?_⟩
      change e∈(PalettePacking.support G i : Set _)
      rwa [support_eq]
  rw [←covered]
  refine balance_biUnion G shore I _ ?_ (fun i _ => tile G shore i (fun A eq => cross A eq i.1))
  intro i hi j hj ne
  apply Finset.disjoint_left.mpr
  intro e ei ej
  have ei' : e∈triangleSupport G i := support_eq G i ▸ ei
  have ej' : e∈triangleSupport G j := support_eq G j ▸ ej
  obtain ⟨t,_,uniq⟩ := own e (subset _ (mem_filter.mp hi).2 ei')
  exact ne ((uniq i ⟨(mem_filter.mp hi).2,ei'⟩).trans (uniq j ⟨(mem_filter.mp hj).2,ej'⟩).symm)

end Overfull.PaletteBalance
