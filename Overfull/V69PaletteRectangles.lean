import Overfull.V69PaletteRectangleLoad

/-! The bounded-load rectangle decomposition of v69, Lemma 5.6. -/

namespace Overfull.V69.Palette
open Finset Rectangles
open scoped Classical

/-- A nonnegative weighted sum of allowed rectangles represents the given
matrix at every cell. Each rectangle uses distinct rows and columns. The
load at a cell counts every transfer end there with its absolute weight. -/
theorem layer_rectangles (n k : ℕ) (hn : 0 < n) (hk : 0 < k) {h : ℝ} (hh : 0 ≤ h)
    (g : Fin n → Fin k → ℝ) (row : ∀ v, ∑ i, g v i = 0) (col : ∀ i, ∑ v, g v i = 0)
    (bound : ∀ v i, |g v i| ≤ h) (ban : Fin k → Finset (Fin n))
    (sparse : ∀ i, 12*(ban i).card ≤ n) (zero : ∀ v i, v ∈ ban i → g v i = 0) :
    ∃ (I : Type) (_ : Fintype I) (t : I → Rectangle (Fin n) (Fin k)) (p : I → ℝ),
      (∀ a, 0 ≤ p a ∧ (t a).v ≠ (t a).w ∧ (t a).i ≠ (t a).j ∧ (t a).Allowed ban) ∧
      (∀ v i, g v i = ∑ a, p a * (t a).eval (cell v i)) ∧
      ∀ v i, ∑ a, p a * (t a).ends (cell v i) ≤ 13*h := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let T := Term (Fin n) (Fin k)
  let keep (a : T) : Prop := 0 < mass g ban a ∧ (rect a).v ≠ (rect a).w ∧ (rect a).i ≠ (rect a).j
  let S := univ.filter keep
  have sp (i : Fin k) : 12*(ban i).card ≤ Fintype.card (Fin n) := by simpa using sparse i
  have mem (a : S) : keep a.val := (mem_filter.mp a.property).2
  refine ⟨S,inferInstance,fun a => rect a.val,fun a => mass g ban a.val,?_,?_,?_⟩
  · intro a
    exact ⟨(mem a).1.le,(mem a).2.1,(mem a).2.2,mass_allowed g ban sp zero (mem a).1⟩
  · intro v i
    rw [sum_coe_sort S (fun a => mass g ban a * (rect a).eval (cell v i))]
    have eq := total_eval g ban sp row col (cell v i)
    rw [show (∑ w, ∑ j, g w j * cell v i w j) = g v i by simp [cell,mul_ite]] at eq
    rw [← eq]
    symm
    apply sum_subset (subset_univ S)
    intro a _ ha
    have out : ¬keep a := fun yes => ha (mem_filter.mpr ⟨mem_univ _,yes⟩)
    by_cases z : 0 < mass g ban a
    · have bad : (rect a).v = (rect a).w ∨ (rect a).i = (rect a).j := by
        dsimp only [keep] at out
        tauto
      rcases bad with r | c
      · simp [Rectangle.eval,r]
      · simp [Rectangle.eval,c]
    · simp [le_antisymm (le_of_not_gt z) (mass_nonneg g ban sp a)]
  · intro v i
    rw [sum_coe_sort S (fun a => mass g ban a * (rect a).ends (cell v i))]
    apply le_trans _ (load_bound g ban sp row col hh bound v i)
    exact sum_le_univ_sum_of_nonneg fun a => mul_nonneg (mass_nonneg g ban sp a)
      (add_nonneg (add_nonneg (cell_nonneg ..) (cell_nonneg ..))
        (add_nonneg (cell_nonneg ..) (cell_nonneg ..)))

end Overfull.V69.Palette
