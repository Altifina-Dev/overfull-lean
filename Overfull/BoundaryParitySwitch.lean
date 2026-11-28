import Overfull.BoundaryFiveShore
import Mathlib.Data.ZMod.Basic

/-! Correcting all original label parities after the combined parts are
correct, by composing two-colour switches along walks of the switch graph. -/

namespace Overfull.BoundaryParity

open Finset SimpleGraph
open scoped Classical

variable {L C T : Type*} [DecidableEq L] [DecidableEq C]
abbrev Bit := ZMod 2

private def point {A : Type*} [DecidableEq A] (a x : A) : Bit := if x=a then 1 else 0

/-- A two-colour switch reverses precisely the four prescribed parity bits. -/
def Switch (bad : T → L → C → Bit) (s t : T) (x y : L) (a b : C) : Prop :=
  ∀ i c, bad t i c = bad s i c + (point x i-point y i)*(point a c-point b c)

private theorem switches_walk (bad : T → L → C → Bit) (G : SimpleGraph L)
    (localStep : ∀ (s : T) {x y}, G.Adj x y → ∀ {a b : C}, a≠b → ∃ t, Switch bad s t x y a b)
    {a b : C} (ab : a≠b) {x y : L} (p : G.Walk x y) (s : T) :
    ∃ t, Switch bad s t x y a b := by
  induction p generalizing s with
  | nil => exact ⟨s,fun i c => by simp⟩
  | cons h p ih =>
    obtain ⟨s',h'⟩ := localStep s h ab
    obtain ⟨t,ht⟩ := ih s'
    exact ⟨t,fun i c => by rw [ht,h']; ring⟩

variable [Fintype L] [Fintype C]

omit [Fintype L] in
private theorem row_switch (bad : T → L → C → Bit) {s t : T} {x y : L} {a b : C}
    (h : Switch bad s t x y a b) (i : L) : ∑ c, bad t i c = ∑ c, bad s i c := by
  unfold Switch at h
  simp_rw [h]
  rw [sum_add_distrib,←mul_sum,sum_sub_distrib]
  simp [point]

omit [Fintype C] in
private theorem column_switch (bad : T → L → C → Bit) {s t : T} {x y : L} {a b : C}
    (h : Switch bad s t x y a b) (root : L → L) (same : root x=root y) (j : L) (c : C) :
    ∑ i ∈ univ.filter (fun i => root i=j), bad t i c =
      ∑ i ∈ univ.filter (fun i => root i=j), bad s i c := by
  unfold Switch at h
  simp_rw [h]
  rw [sum_add_distrib,←sum_mul,sum_sub_distrib]
  simp [point,same]

private def remaining (bad : T → L → C → Bit) (root : L → L) (s : T) : Finset (L×C) :=
  univ.filter fun z => root z.1 ≠ z.1 ∧ bad s z.1 z.2 ≠ 0

private theorem one_bit : ∀ z : Bit, z≠0 → z=1 := by decide
private theorem one_pair : (1+1 : Bit)=0 := by decide

/-- Fixing the wrong original parts needs only the local switches, row parity
of wrong colours, and the initially correct parity on each combined part.
All switches are performed on states of the original type. -/
theorem fix_parts (bad : T → L → C → Bit) (G : SimpleGraph L) (root : L → L)
    (sameRoot : ∀ i, root (root i)=root i) (connected : ∀ i, G.Reachable i (root i))
    (localStep : ∀ (s : T) {x y}, G.Adj x y → ∀ {a b : C}, a≠b → ∃ t, Switch bad s t x y a b)
    (s : T) (rows : ∀ i, ∑ c, bad s i c=0)
    (columns : ∀ j c, ∑ i ∈ univ.filter (fun i => root i=j), bad s i c=0) :
    ∃ t, ∀ i c, bad t i c=0 := by
  classical
  generalize sizeEq : (remaining bad root s).card = n
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases empty : remaining bad root s = ∅
    · refine ⟨s,?_⟩
      have clean (i c) (nr : root i ≠ i) : bad s i c=0 := by
        by_contra ne
        have m : (i,c)∈remaining bad root s := mem_filter.mpr ⟨mem_univ _,nr,ne⟩
        simp [empty] at m
      intro j c
      by_cases fixed : root j=j
      · have single : ∑ i ∈ univ.filter (fun i => root i=j), bad s i c = bad s j c := by
          apply sum_eq_single
          · intro i hi neq
            exact clean i c ((mem_filter.mp hi).2 ▸ Ne.symm neq)
          · simp [fixed]
        exact single.symm.trans (columns j c)
      · exact clean j c fixed
    · obtain ⟨⟨i,a⟩,hm⟩ := nonempty_iff_ne_empty.mpr empty
      obtain ⟨nonroot,wrong⟩ := (mem_filter.mp hm).2
      obtain ⟨b,ab,wrongB⟩ : ∃ b, a≠b ∧ bad s i b≠0 := by
        by_contra! h
        have single : ∑ c, bad s i c = bad s i a := sum_eq_single a
          (fun c _ neq => h c (Ne.symm neq)) (by simp)
        exact wrong (single.symm.trans (rows i))
      obtain ⟨p⟩ := connected i
      obtain ⟨t,step⟩ := switches_walk bad G localStep ab p s
      have changes (j : L) (c : C) (nj : root j≠j) (newBad : bad t j c≠0) : bad s j c≠0 := by
        have non : j≠root i := by rintro rfl; exact nj (sameRoot i)
        by_cases curr : j=i
        · subst j
          by_cases ac : c=a
          · simpa [ac] using wrong
          by_cases bc : c=b
          · simpa [bc] using wrongB
          rw [step i c] at newBad
          simpa [point,ac,bc] using newBad
        · rw [step j c] at newBad
          simpa [point,curr,non] using newBad
      have sub : remaining bad root t ⊆ remaining bad root s := by
        rintro ⟨j,c⟩ hj
        obtain ⟨nr,ne⟩ := (mem_filter.mp hj).2
        exact mem_filter.mpr ⟨mem_univ _,nr,changes j c nr ne⟩
      have fixedA : bad t i a=0 := by
        rw [step,one_bit _ wrong]
        simpa [point,ab,Ne.symm nonroot] using one_pair
      have strict : remaining bad root t ⊂ remaining bad root s :=
        Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => by
          have m : (i,a)∈remaining bad root t := eq ▸ hm
          exact (mem_filter.mp m).2.2 fixedA⟩
      exact ih (remaining bad root t).card (sizeEq ▸ card_lt_card strict) t
        (fun j => (row_switch bad step j).trans (rows j))
        (fun j c => (column_switch bad step root (sameRoot i).symm j c).trans (columns j c)) rfl

end Overfull.BoundaryParity
