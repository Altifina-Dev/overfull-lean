import Overfull.V69QuotientColorWindows

/-! Reading the positive binary repetition counts in a returned list as a graph coloring. -/

namespace Overfull.V69.QuotientColor

open Finset Cover Intervals Extraction Overfull.V64

/-- Each listed run is a matching in the simple support, and its coefficient is positive.
Every edge bundle is covered with its prescribed multiplicity by the D slots of the list. -/
def Certificate {n : ℕ} {E : Type*} [Fintype E] (G : Multigraph (Fin n) E)
    (μ : Pair n → ℕ) (D : ℕ) (L : Runs (Row n)) : Prop :=
  (∀ w ∈ L, 0 < w.2 ∧ G.SupportMatching w.1) ∧ (L.map Prod.snd).sum = D ∧
  ∀ p : Pair n, (L.map (fun w => if p ∈ w.1 then w.2 else 0)).sum = μ p

private theorem width_sum {α : Type*} (L : Runs α) : width L = (L.map Prod.snd).sum := by
  induction L with
  | nil => rfl
  | cons w t ih => rcases w with ⟨x,k⟩; simp [width,ih]

private theorem copies_sum {n : ℕ} (p : Pair n) (L : Runs (Row n)) :
    copies p L = (L.map (fun w => if p ∈ w.1 then w.2 else 0)).sum := by
  induction L with
  | nil => rfl
  | cons w t ih =>
    rcases w with ⟨x,k⟩
    change k*(if p ∈ x then 1 else 0)+copies p t = _
    by_cases h : p ∈ x <;> simp [h,ih]

private theorem coefficient_at_le {n : ℕ} (L : Runs (Row n)) {w : Row n × ℕ} (inL : w ∈ L) :
    w.2 ≤ counts L w.1 := by
  induction L with
  | nil => simp at inL
  | cons h t ih =>
    obtain ⟨M,k⟩ := h
    rcases List.mem_cons.mp inL with rfl | mem
    · simp [counts,restore]
    · apply (ih mem).trans
      simp only [counts,restore]
      omega

theorem certificate_of_model {n : ℕ} {E : Type*} [Fintype E] (G : Multigraph (Fin n) E)
    (μ : Pair n → ℕ) (weights : ∀ p, μ p = (G.bundle p).card) {D : ℕ} {L : Runs (Row n)}
    (pos : ∀ w ∈ L, 0 < w.2) (ok : Model column matching (data μ D) (counts L)) :
    Certificate G μ D L := by
  refine ⟨fun w hw => ⟨pos w hw,live_of_model G μ weights ok
    ((pos w hw).trans_le (coefficient_at_le L hw))⟩,?_,fun p => ?_⟩
  · rw [← width_sum]
    exact model_width L ok
  · rw [← copies_sum]
    exact model_copies L ok p

private theorem filter_sum {α : Type*} (f : α × ℕ → ℕ) (zero : ∀ x, f (x,0) = 0)
    (L : Runs α) : ((L.filter (fun w => decide (0 < w.2))).map f).sum = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons w t ih =>
    obtain ⟨x,k⟩ := w
    by_cases e : k = 0
    · subst k; simp [zero,ih]
    · simp [Nat.pos_of_ne_zero e,ih]

theorem small_certificate {n : ℕ} {E : Type*} [Fintype E] (G : Multigraph (Fin n) E)
    (μ : Pair n → ℕ) (weights : ∀ p, μ p = (G.bundle p).card) {D : ℕ} {L : Runs (Row n)}
    (found : BoundedOrder.color μ D = some L) : Certificate G μ D (positiveRows L) := by
  obtain ⟨rows,total,bundles⟩ := BoundedOrder.color_output μ G weights found
  refine ⟨fun w hw => ⟨of_decide_eq_true (List.mem_filter.mp hw).2,
    rows w (List.mem_filter.mp hw).1⟩,?_,fun p => ?_⟩
  · exact (filter_sum Prod.snd (fun _ => rfl) L).trans total
  · exact (filter_sum (fun w => if p ∈ w.1 then w.2 else 0) (by simp) L).trans (bundles p)

theorem Certificate.count_bits {n : ℕ} {E : Type*} [Fintype E] {G : Multigraph (Fin n) E}
    {μ : Pair n → ℕ} {D : ℕ} {L : Runs (Row n)} (ok : Certificate G μ D L) {w} (hw : w ∈ L) :
    w.2.size ≤ D.size := by
  apply Nat.size_le_size
  rw [← ok.2.1]
  have inSum {x : ℕ} (T : List ℕ) (member : x ∈ T) : x ≤ T.sum := by
    induction T with
    | nil => simp at member
    | cons h t ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp member with rfl | inside
      · omega
      · exact (ih inside).trans (Nat.le_add_left ..)
  exact inSum _ (List.mem_map.mpr ⟨w,hw,rfl⟩)

end Overfull.V69.QuotientColor
