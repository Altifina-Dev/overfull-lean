import Overfull.SwitchPieces

/-! A minimal admissible switch meets an unsigned label at most twice and
a signed label at most four times. We open one label and compare the signs
on the two-ended pieces, without having to orient the quotient trails. -/

namespace Overfull.SwitchPieces
open Finset
open scoped Classical

variable {I L : Type*} [DecidableEq I] [DecidableEq L]

private theorem pair_charge (lab : I → L) (P : Finset I) (l : L) (A : Finset I)
    (two : (fiber lab l A).card=2) :
    charge lab P l A = -2 ∨ charge lab P l A = 0 ∨ charge lab P l A = 2 := by
  rw [charge_count]
  have h := card_inter_add_card_sdiff (fiber lab l A) P
  omega

private theorem fiber_union {A B : Finset I} (dis : Disjoint A B) (lab : I → L) (l : L) :
    (fiber lab l (A ∪ B)).card = (fiber lab l A).card + (fiber lab l B).card := by
  rw [fiber,filter_union]
  exact card_union_of_disjoint (dis.mono (filter_subset ..) (filter_subset ..))

private theorem Compatible.union {g : I → I} {lab : I → L} {P : Finset I}
    {tracked : L → Prop} {A B : Finset I} (hA : Compatible g lab P tracked A)
    (hB : Compatible g lab P tracked B) (dis : Disjoint A B) :
    Compatible g lab P tracked (A ∪ B) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with h|h
    · exact mem_union_left _ (hA.closed x h)
    · exact mem_union_right _ (hB.closed x h)
  · intro l
    rw [fiber_union dis]
    exact (hA.even l).add (hB.even l)
  · intro l hl
    change ∑ x ∈ A ∪ B, _ = 0
    rw [sum_union dis]
    exact (congrArg₂ (·+·) (hA.zero l hl) (hB.zero l hl)).trans (by norm_num)

omit [DecidableEq I] in
private theorem two_nonempty (lab : I → L) (t : L) (A : Finset I)
    (two : (fiber lab t A).card=2) : A.Nonempty := by
  have h := card_le_card (filter_subset (fun x => lab x=t) A)
  exact card_pos.mp (show 0 < A.card by change (fiber lab t A).card ≤ A.card at h; omega)

private def directed (flip : Bool) (x : ℤ) := if flip then -x else x

private theorem nonpositive_pair (g : I → I) (gi : Function.Involutive g) (gf : ∀ x, g x ≠ x)
    (lab : I → L) (P : Finset I) (tracked : L → Prop) [DecidablePred tracked]
    (t : L) (flip : Bool) (S : Finset I)
    (ok : Compatible g lab P (fun l => tracked l ∧ l ≠ t) S)
    (neg : directed flip (charge lab P t S) < 0) :
    ∃ A ⊆ S, Compatible g lab P (fun l => tracked l ∧ l ≠ t) A ∧
      (fiber lab t A).card = 2 ∧ directed flip (charge lab P t A) ≤ 0 := by
  suffices ∀ n (R : Finset I), R.card=n → Compatible g lab P (fun l => tracked l ∧ l≠t) R →
      directed flip (charge lab P t R) < 0 →
      ∃ A ⊆ R, Compatible g lab P (fun l => tracked l ∧ l≠t) A ∧
        (fiber lab t A).card=2 ∧ directed flip (charge lab P t A) ≤ 0 from this _ S rfl ok neg
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro R hn hR hneg
    have pos : 0 < (fiber lab t R).card := by
      have h := charge_abs_le lab P t R
      rw [abs_le] at h
      cases flip <;> simp [directed] at hneg <;> omega
    obtain ⟨A,sub,hA,two⟩ := two_at_label g gi gf lab P tracked t R hR pos
    by_cases good : directed flip (charge lab P t A) ≤ 0
    · exact ⟨A,sub,hA,two,good⟩
    have dec : (R \ A).card < n := by
      have h := card_sdiff_add_card_eq_card sub
      have p := card_pos.mpr (two_nonempty lab t A two)
      omega
    have rem : directed flip (charge lab P t (R \ A)) < 0 := by
      rw [charge_diff sub]
      cases flip <;> simp [directed] at * <;> omega
    obtain ⟨B,subB,hB,sz,sg⟩ := ih _ dec (R \ A) rfl (hR.diff hA gi sub) rem
    exact ⟨B,subB.trans sdiff_subset,hB,sz,sg⟩

private theorem make_full {g : I → I} {lab : I → L} {P : Finset I}
    {tracked : L → Prop} {t : L} {A : Finset I}
    (hA : Compatible g lab P (fun l => tracked l ∧ l ≠ t) A)
    (zt : tracked t → charge lab P t A=0) : Compatible g lab P tracked A := by
  refine ⟨hA.closed,hA.even,?_⟩
  intro l hl
  by_cases eq : l=t
  · subst l
    exact zt hl
  · exact hA.zero l ⟨hl,eq⟩

/-- At an overused label there is a proper, nonempty compatible sub-switch. -/
theorem split_at_large (g : I → I) (gi : Function.Involutive g) (gf : ∀ x, g x≠x)
    (lab : I → L) (P : Finset I) (tracked : L → Prop) [DecidablePred tracked]
    (S : Finset I) (ok : Compatible g lab P tracked S) (t : L)
    (large : (if tracked t then 4 else 2) < (fiber lab t S).card) :
    ∃ A ⊆ S, Compatible g lab P tracked A ∧ A.Nonempty ∧ A ≠ S := by
  have pos : 0 < (fiber lab t S).card := by split at large <;> omega
  have openS : Compatible g lab P (fun l => tracked l ∧ l≠t) S :=
    ⟨ok.closed,ok.even,fun l h => ok.zero l h.1⟩
  obtain ⟨A,sub,hA,two⟩ := two_at_label g gi gf lab P tracked t S openS pos
  have aNon := two_nonempty lab t A two
  have aNe : A ≠ S := by rintro rfl; split at large <;> omega
  by_cases sign : tracked t
  · simp only [sign,ite_true] at large
    by_cases zero : charge lab P t A=0
    · exact ⟨A,sub,make_full hA (fun _ => zero),aNon,aNe⟩
    let flip : Bool := decide (charge lab P t A < 0)
    have rem : directed flip (charge lab P t (S \ A)) < 0 := by
      rw [charge_diff sub,ok.zero t sign]
      by_cases hn : charge lab P t A < 0 <;> simp [directed,flip,hn]
      omega
    obtain ⟨B,bsub,hB,bTwo,bSign⟩ := nonpositive_pair g gi gf lab P tracked t flip (S \ A)
      (openS.diff hA gi sub) rem
    by_cases bz : charge lab P t B=0
    · exact ⟨B,bsub.trans sdiff_subset,make_full hB (fun _ => bz),two_nonempty lab t B bTwo,
        fun eq => by rw [eq] at bTwo; omega⟩
    have dis : Disjoint A B := sdiff_disjoint.symm.mono_right bsub
    have cancel : charge lab P t A + charge lab P t B=0 := by
      have ca := pair_charge lab P t A two
      have cb := pair_charge lab P t B bTwo
      by_cases hn : charge lab P t A < 0 <;> simp [directed,flip,hn] at bSign <;> omega
    have unionZero : charge lab P t (A ∪ B)=0 := (sum_union dis).trans cancel
    refine ⟨A ∪ B,union_subset sub (bsub.trans sdiff_subset),
      make_full (hA.union hB dis) (fun _ => unionZero),aNon.mono subset_union_left,?_⟩
    intro eq
    have h := fiber_union dis lab t
    rw [eq,two,bTwo] at h
    omega
  · exact ⟨A,sub,make_full hA (fun h => (sign h).elim),aNon,aNe⟩

/-- Split off switches until one with positive total weight and the sharp
per-label bounds is reached. The weight may have either sign on each end. -/
theorem bounded_positive (g : I → I) (gi : Function.Involutive g) (gf : ∀ x, g x≠x)
    (lab : I → L) (P : Finset I) (tracked : L → Prop) [DecidablePred tracked]
    (w : I → ℤ) (S : Finset I) (ok : Compatible g lab P tracked S)
    (pos : 0 < ∑ x ∈ S, w x) :
    ∃ A ⊆ S, Compatible g lab P tracked A ∧ 0 < ∑ x ∈ A, w x ∧
      ∀ l, (fiber lab l A).card ≤ if tracked l then 4 else 2 := by
  suffices ∀ n (R : Finset I), R.card=n → Compatible g lab P tracked R → 0 < ∑ x ∈ R, w x →
      ∃ A ⊆ R, Compatible g lab P tracked A ∧ 0 < ∑ x ∈ A, w x ∧
        ∀ l, (fiber lab l A).card ≤ if tracked l then 4 else 2 from this _ S rfl ok pos
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro R hn hR positive
    by_cases all : ∀ l, (fiber lab l R).card ≤ if tracked l then 4 else 2
    · exact ⟨R,subset_rfl,hR,positive,all⟩
    push Not at all
    obtain ⟨t,large⟩ := all
    obtain ⟨B,sub,hB,nonempty,ne⟩ := split_at_large g gi gf lab P tracked R hR t large
    have go {B : Finset I} (sub : B ⊆ R) (lt : B.card < n) (hB : Compatible g lab P tracked B)
        (pos : 0 < ∑ x ∈ B, w x) : ∃ A ⊆ R, Compatible g lab P tracked A ∧
        0 < ∑ x ∈ A, w x ∧ ∀ l, (fiber lab l A).card ≤ if tracked l then 4 else 2 := by
      obtain ⟨A,hA,okA,wa,small⟩ := ih _ lt B rfl hB pos
      exact ⟨A,hA.trans sub,okA,wa,small⟩
    by_cases bp : 0 < ∑ x ∈ B, w x
    · exact go sub ((card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)).trans_eq hn) hB bp
    · have p := card_pos.mpr nonempty
      have sz := card_sdiff_add_card_eq_card sub
      apply go (B := R \ B) sdiff_subset (by omega) (hR.diff hB gi sub)
      rw [sum_sdiff_eq_sub sub]
      omega

end Overfull.SwitchPieces
