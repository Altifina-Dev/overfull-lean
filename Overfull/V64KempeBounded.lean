import Overfull.V64KempeExact
import Overfull.SwitchAtoms
import Mathlib.Tactic.Ring

/-! A bounded positive transfer of copies between two colors after the
signed differences have been made exact. -/

namespace Overfull.V64.Kempe

open Finset Overfull.SwitchPieces
open scoped Classical

variable {V E C L : Type*} [Fintype V] [Fintype E] [Fintype L] {G : Multigraph V E}

/-- The copies of one color. -/
noncomputable def colorClass (f : Coloring G C) (c : C) : Finset E :=
  univ.filter (fun e => f e = c)

omit [Fintype V] [Fintype L] in
theorem mem_colorClass (f : Coloring G C) (c : C) (e : E) : e ∈ colorClass f c ↔ f e = c := by
  simp [colorClass]

theorem total_plain (f : Coloring G C) (c : C) (lab : V → L) :
    (∑ l, partScore f c lab l (fun _ => true)) = 2 * ((colorClass f c).card : ℤ) := by
  simp only [partScore,coverage_eq_dart_sum,sideWeight,ite_true]
  rw [sum_comm]
  have inner (r : E × Bool) :
      (∑ l : L, if f r.1 = c then (if lab (start G r) = l then (1:ℤ) else 0) else 0) =
        if f r.1 = c then 1 else 0 := by
    split_ifs <;> simp
  rw [sum_congr rfl (fun r _ => inner r),Fintype.sum_prod_type]
  have each (e : E) : (∑ _b : Bool, if f e = c then (1:ℤ) else 0) = if f e = c then 2 else 0 := by
    split_ifs <;> simp
  rw [sum_congr rfl (fun e _ => each e),← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

private theorem charge_even_iff {I K : Type*} [DecidableEq I] [DecidableEq K]
    (lab : I → K) (P : Finset I) (k : K) (S : Finset I) :
    Even (charge lab P k S) ↔ Even (fiber lab k S).card := by
  rw [charge_count]
  have h := card_inter_add_card_sdiff (fiber lab k S) P
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨(fiber lab k S).card/2,by omega⟩
  · rintro ⟨i,hi⟩
    exact ⟨((fiber lab k S ∩ P).card:ℤ)-i,by omega⟩

/-- Switch a positive number of copies, at most the number of real labels
plus the number of signed labels. Private labels at doubly covered vertices
contribute zero to the transfer, regardless of the lengths of the paths. -/
theorem bounded_color_switch (f : Coloring G C) {a b : C}
    (lab : V → L) (side : V → Bool) (real signed : Finset L)
    (saturated : ∀ v, lab v ∉ real → ∀ c, hit f v c)
    (parity : ∀ l, Even (partScore f a lab l (fun _ => true) - partScore f b lab l (fun _ => true)))
    (fixed : ∀ l ∈ signed, partScore f a lab l side = partScore f b lab l side)
    (larger : (colorClass f b).card < (colorClass f a).card) :
    ∃ f' : Coloring G C, ∃ q : ℕ, 0 < q ∧ q ≤ real.card + signed.card ∧
      (colorClass f' a).card + q = (colorClass f a).card ∧
      (colorClass f' b).card = (colorClass f b).card + q ∧
      (∀ c, c ≠ a → c ≠ b → (colorClass f' c).card = (colorClass f c).card) ∧
      BalancePreserved f f' lab ∧ ∀ l ∈ signed, ∀ c, partScore f' c lab l side = partScore f c lab l side := by
  have ab : a ≠ b := fun e => (e ▸ larger).false
  let labels := label f a b lab
  let P := positiveEnds f a b side
  let W := positiveEnds f a b (fun _ => true)
  let tracked : V ⊕ L → Prop := Sum.elim (fun _ => False) (fun l => l ∈ signed)
  let w (x : End f a b) : ℤ := ∑ l : L,
    if labels x = .inr l then (if x ∈ W then 1 else -1) else 0
  have total (S : Finset (End f a b)) : ∑ x ∈ S, w x = ∑ l : L, endSum S lab (.inr l) (fun _ => true) := by
    exact sum_comm
  have ok : Compatible (reverse f a b) labels P tracked univ := by
    refine ⟨fun _ _ => mem_univ _,?_,?_⟩
    · intro j
      apply (charge_even_iff labels W j univ).mp
      change Even (endSum univ lab j (fun _ => true))
      cases j with
      | inl v => rw [full_double_endSum f ab]; exact ⟨0,rfl⟩
      | inr l => rw [full_real_endSum f ab]; exact parity l
    · intro j hj
      cases j with
      | inl _ => exact hj.elim
      | inr l =>
        change endSum univ lab (.inr l) side = 0
        rw [full_real_endSum f ab,fixed l hj,sub_self]
  have positive : 0 < ∑ x ∈ univ, w x := by
    rw [total]
    simp_rw [full_real_endSum f ab]
    rw [sum_sub_distrib,total_plain,total_plain]
    omega
  obtain ⟨S,_,sel,sw,small⟩ := bounded_positive (reverse f a b) (reverse_inv f a b)
    (reverse_free f a b) labels P tracked w univ ok positive
  obtain ⟨f',values⟩ := proper_switch f a b lab S sel.closed (fun v => sel.even (.inl v))
  have changes := switched_real_endSum ab S sel.closed values lab
  let transferSize := ∑ x ∈ S, w x
  have left : 2*((colorClass f a).card : ℤ) - 2*((colorClass f' a).card : ℤ) = transferSize := by
    rw [← total_plain f a lab,← total_plain f' a lab,← sum_sub_distrib]
    exact (sum_congr rfl (fun l _ => (changes l (fun _ => true)).1)).trans (total S).symm
  have right : 2*((colorClass f' b).card : ℤ) - 2*((colorClass f b).card : ℤ) = transferSize := by
    rw [← total_plain f' b lab,← total_plain f b lab,← sum_sub_distrib]
    exact (sum_congr rfl (fun l _ => (changes l (fun _ => true)).2)).trans (total S).symm
  have cap : transferSize ≤ 2*((real.card : ℤ)+signed.card) := by
    change ∑ x ∈ S, w x ≤ _
    rw [total]
    calc
      _ ≤ ∑ l : L, ((if l ∈ real then 2 else 0) + (if l ∈ signed then 2 else 0) : ℤ) := by
        apply sum_le_sum
        intro l _
        have h := (abs_le.mp (charge_abs_le labels W (.inr l) S)).2
        change endSum S lab (.inr l) (fun _ => true) ≤ _ at h
        have k := small (.inr l)
        by_cases relevant : l ∈ real
        · by_cases yes : l ∈ signed <;> simp [tracked,relevant,yes] at k ⊢ <;> omega
        · have empty : fiber labels (.inr l) S = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro x hx
            have labEq := (mem_filter.mp hx).2
            change label f a b lab x = .inr l at labEq
            by_cases atL : lab (start G x.val) = l
            · have p := saturated (start G x.val) (atL ▸ relevant)
              simp [label,p a,p b] at labEq
            · by_cases dbl : hit f (start G x.val) a ∧ hit f (start G x.val) b <;>
                simp [label,dbl,atL] at labEq
          rw [empty,card_empty,Nat.cast_zero] at h
          by_cases yes : l ∈ signed <;> simp [relevant,yes] <;> omega
      _ = _ := by
        rw [sum_add_distrib,← sum_filter,← sum_filter]
        simp
        ring
  have pos : 0 < transferSize := sw
  let q := (colorClass f a).card - (colorClass f' a).card
  refine ⟨f',q,by dsimp [q]; omega,by dsimp [q]; omega,by dsimp [q]; omega,by dsimp [q]; omega,?_,?_,?_⟩
  · intro c ca cb
    have same : ∀ l, partScore f' c lab l (fun _ => true) = partScore f c lab l (fun _ => true) :=
      fun l => partScore_other S values ca cb lab l _
    have equal : (∑ l, partScore f' c lab l (fun _ => true)) = ∑ l, partScore f c lab l (fun _ => true) :=
      sum_congr rfl (fun l _ => same l)
    rw [total_plain,total_plain] at equal
    omega
  · refine ⟨?_,?_⟩
    · intro v hv c
      have both := double_covered_after ab S values v ⟨hv a,hv b⟩
      by_cases ca : c = a
      · exact ca ▸ both.1
      by_cases cb : c = b
      · exact cb ▸ both.2
      · exact (hit_other_iff S values ca cb v).mpr (hv c)
    · intro l c
      have parity := (charge_even_iff labels W (.inr l) S).mpr (sel.even (.inr l))
      change Even (endSum S lab (.inr l) (fun _ => true)) at parity
      obtain ⟨i,hi⟩ := parity
      have ch := changes l (fun _ => true)
      by_cases ca : c = a
      · subst c; exact ⟨-i,by omega⟩
      by_cases cb : c = b
      · subst c; exact ⟨i,by omega⟩
      · rw [partScore_other S values ca cb,sub_self]; exact ⟨0,rfl⟩
  · intro l hl c
    have z : endSum S lab (.inr l) side = 0 := sel.zero (.inr l) hl
    have ch := changes l side
    by_cases ca : c = a
    · subst c; omega
    by_cases cb : c = b
    · subst c; omega
    · exact partScore_other S values ca cb lab l side

end Overfull.V64.Kempe
