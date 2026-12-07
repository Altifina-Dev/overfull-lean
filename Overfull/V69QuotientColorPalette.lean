import Overfull.V69IntervalMatching
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin

/-! Indexed semantics of the compressed palette. Only the specifications
refer to the expanded list of colors. -/

namespace Overfull.V69.QuotientColor

open Finset Intervals Cover

variable {α β : Type*} [Inhabited α] [Inhabited β]

def atColor (L : Runs α) (i : ℕ) : α := (expand L)[i]?.getD default

theorem at_map (h : α → β) (L : Runs α) (i : ℕ) (inside : i < width L) :
    atColor (mapRuns h L) i = h (atColor L i) := by
  have bound : i < (expand L).length := by simpa using inside
  simp [atColor,expand_map,List.getElem?_map,List.getElem?_eq_getElem bound]

omit [Inhabited β] in
theorem window_sum (L : Runs α) (f : α → ℕ) {lo len : ℕ} (inside : lo+len ≤ width L) :
    windowMass lo len f L = ∑ i ∈ Ico lo (lo+len), f (atColor L i) := by
  let W := ((expand L).drop lo).take len
  have size : W.length = len := by simp [W]; omega
  have eq : W = List.ofFn (fun i : Fin len => atColor L (lo+i.val)) := by
    apply List.ext_getElem (by simp [size])
    intro i hi _
    have bound : lo+i < (expand L).length := by rw [length_expand]; rw [size] at hi; omega
    simp [W,atColor,List.getElem?_eq_getElem bound]
  rw [windowMass_spec]
  change (W.map f).sum = _
  rw [eq,List.map_ofFn,List.sum_ofFn,sum_Ico_eq_sum_range]
  simpa [Function.comp_def] using Fin.sum_univ_eq_sum_range (fun i => f (atColor L (lo+i))) len

omit [Inhabited β] in
theorem overlay_at (L : Runs α) (f : α → α) {lo len i : ℕ}
    (inside : lo+len ≤ width L) (hi : i < width L) :
    atColor (overlay lo len f L) i =
      if i ∈ Ico lo (lo+len) then f (atColor L i) else atColor L i := by
  have sz : (expand L).length = width L := length_expand _
  have fst : ((expand L).take lo).length = lo := by simp; omega
  have snd : ((((expand L).drop lo).take len).map f).length = len := by simp; omega
  unfold atColor
  rw [(overlay_spec ..).1,List.append_assoc]
  by_cases a : i < lo
  · rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt a]
    simp [mem_Ico,show ¬lo ≤ i by omega]
  · rw [List.getElem?_append_right (by omega),fst]
    by_cases b : i < lo+len
    · rw [List.getElem?_append_left (by omega),List.getElem?_map,List.getElem?_take_of_lt (by omega),List.getElem?_drop]
      have ix : lo+(i-lo) = i := by omega
      simp [ix,mem_Ico,show lo ≤ i by omega,b,List.getElem?_eq_getElem (by omega : i < (expand L).length)]
    · rw [List.getElem?_append_right (by omega),snd,List.getElem?_drop,List.getElem?_drop]
      have ix : lo+(len+(i-lo-len))=i := by omega
      simp [ix,mem_Ico,b]

end Overfull.V69.QuotientColor
