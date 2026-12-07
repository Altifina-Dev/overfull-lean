import Overfull.V69IntervalMatching

/-! Free reserve colors for one parallel class. Each occupied color is
charged to one of the two ends of the requested pair. -/

namespace Overfull.V69.Intervals

open Finset Overfull.V69.Cover

variable {n : ℕ}

theorem free_pair (a b : Fin n) (M : Row n) :
    free s(a,b) M = true ↔ touches a M = false ∧ touches b M = false := by
  rw [free_iff]
  simp only [touches,decide_eq_false_iff_not,Sym2.mem_iff]
  grind

theorem reserve_capacity (a b : Fin n) (L : Runs (Row n)) :
    width L ≤ supply (free s(a,b)) L +
      mass (fun M => if touches a M then 1 else 0) L +
      mass (fun M => if touches b M then 1 else 0) L := by
  induction L with
  | nil => simp [width,supply,mass]
  | cons h t ih =>
    obtain ⟨M,k⟩ := h
    have single := free_pair a b M
    change k+width t ≤ (k*(if free s(a,b) M then 1 else 0)+supply (free s(a,b)) t) +
      (k*(if touches a M then 1 else 0)+_) + (k*(if touches b M then 1 else 0)+_)
    cases h₁ : touches a M <;> cases h₂ : touches b M <;> simp_all <;> omega

private theorem row_touch (v : Fin n) (M : Row n) :
    (if touches v M then 1 else 0 : ℕ) ≤ ∑ u : Fin n, if s(v,u) ∈ M then 1 else 0 := by
  by_cases occupied : touches v M = true
  · obtain ⟨p,hp,hv⟩ := of_decide_eq_true occupied
    obtain ⟨u,rfl⟩ := Sym2.mem_iff_exists.mp hv
    have h := Finset.single_le_sum (f := fun u : Fin n => if s(v,u) ∈ M then 1 else 0)
      (fun a _ => Nat.zero_le _) (mem_univ u)
    simpa [occupied,hp] using h
  · simp [occupied]

theorem touch_mass_le_sum (v : Fin n) (L : Runs (Row n)) :
    mass (fun M => if touches v M then 1 else 0) L ≤ ∑ u : Fin n, copies s(v,u) L := by
  induction L with
  | nil => simp [mass,copies]
  | cons h t ih =>
    obtain ⟨M,k⟩ := h
    simp only [copies,mass,Finset.sum_add_distrib,← Finset.mul_sum] at ih ⊢
    exact Nat.add_le_add (Nat.mul_le_mul_left k (row_touch v M)) ih

theorem touch_mass_eq_sum (v : Fin n) (L : Runs (Row n)) (valid : ∀ r ∈ L, matching r.1) :
    mass (fun M => if touches v M then 1 else 0) L = ∑ u : Fin n, copies s(v,u) L := by
  induction L with
  | nil => simp [mass,copies]
  | cons h t ih =>
    obtain ⟨M,k⟩ := h
    have row : (if touches v M then 1 else 0 : ℕ) = ∑ u : Fin n, if s(v,u) ∈ M then 1 else 0 := by
      by_cases occupied : touches v M = true
      · obtain ⟨p,hp,hv⟩ := of_decide_eq_true occupied
        obtain ⟨u,rfl⟩ := Sym2.mem_iff_exists.mp hv
        have single : ∀ w : Fin n, s(v,w) ∈ M ↔ w=u := by
          intro w
          constructor
          · intro hw
            have same := valid (M,k) (List.mem_cons_self ..) _ hw _ hp v (by simp) (by simp)
            simp at same
            grind
          · rintro rfl; exact hp
        simp [occupied,single]
      · have empty (w : Fin n) : s(v,w) ∉ M := fun h =>
          occupied (decide_eq_true (show ∃ p ∈ M, v ∈ p from ⟨_,h,by simp⟩))
        simp [occupied,empty]
    have tail := ih (fun r hr => valid r (List.mem_cons_of_mem _ hr))
    simp only [copies,mass,Finset.sum_add_distrib,← Finset.mul_sum] at tail ⊢
    rw [row,tail]

theorem all_split {α : Type*} (P : α × ℕ → Prop) (L : Runs α) (n : ℕ)
    (valid : ∀ r ∈ L, P r) (sub : ∀ x k j, P (x,k) → 0 < j → j ≤ k → P (x,j)) :
    (∀ r ∈ (splitAt n L).1, P r) ∧ (∀ r ∈ (splitAt n L).2, P r) := by
  induction L generalizing n with
  | nil => simp [splitAt]
  | cons h t ih =>
    obtain ⟨x,k⟩ := h
    have old := valid (x,k) (List.mem_cons_self ..)
    have tail (r) (hr : r ∈ t) := valid r (List.mem_cons_of_mem _ hr)
    simp only [splitAt]
    split
    · exact ⟨by simp,valid⟩
    split
    next small =>
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨sub x k n old (by omega) (by omega),sub x k (k-n) old (by omega) (by omega),tail⟩
    · obtain ⟨left,right⟩ := ih (n-k) tail
      simpa only [List.forall_mem_cons] using And.intro (And.intro old left) right

theorem allocation_positive {α : Type*} (ok : α → Bool) (add : α → α) (L : Runs α) (n : ℕ)
    (valid : ∀ r ∈ L, 0 < r.2) : ∀ r ∈ allocate ok add n L, 0 < r.2 := by
  induction L generalizing n with
  | nil => simp [allocate]
  | cons h t ih =>
    obtain ⟨x,k⟩ := h
    have old := valid (x,k) (List.mem_cons_self ..)
    have tail (r) (hr : r ∈ t) := valid r (List.mem_cons_of_mem _ hr)
    simp only [allocate]
    split
    · exact valid
    split
    · split
      · simp only [List.forall_mem_cons]
        exact ⟨by omega,by omega,tail⟩
      · simpa only [List.forall_mem_cons] using And.intro old (ih (n-k) tail)
    · simpa only [List.forall_mem_cons] using And.intro old (ih n tail)

end Overfull.V69.Intervals
