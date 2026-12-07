import Overfull.V69PaletteCirculationSlots
import Mathlib.Data.Sym.Sym2

/-! Address each private arc by its unordered endpoint pair and one of the
two directions. Skew tests give exactly the balance required by the digons. -/

namespace Overfull.V69.Palette.Circulation
open Finset
open scoped Classical

variable {P X : Type*} [DecidableEq X]

def key (ends : P → X × X) (p : P) := s((ends p).1,(ends p).2)
noncomputable def backwards (ends : P → X × X) (p : P) : Bool :=
  decide (ends p ≠ (key ends p).out)

noncomputable def ordered (l : Sym2 X) (b : Bool) : X × X := if b then l.out.swap else l.out

omit [DecidableEq X] in
private theorem possibilities (ends : P → X × X) (p : P) :
    ends p = (key ends p).out ∨ ends p = (key ends p).out.swap := by
  have eq : s((ends p).1,(ends p).2) = s((key ends p).out.1,(key ends p).out.2) := (key ends p).out_eq.symm
  rcases Sym2.eq_iff.mp eq with h | h <;> first | exact Or.inl (Prod.ext h.1 h.2) | exact Or.inr (Prod.ext h.1 h.2)

theorem direction (ends : P → X × X) (p : P) : ordered (key ends p) (backwards ends p) = ends p := by
  rcases possibilities ends p with h | h
  · simp [ordered,backwards,h]
  · by_cases eq : ends p = (key ends p).out
    · simp [ordered,backwards,eq]
    · simp [ordered,backwards,eq,h.symm]

theorem bucket_iff [Fintype P] (ends : P → X × X) (loop : ∀ p, (ends p).1 ≠ (ends p).2)
    (l : Sym2 X) (b : Bool) (p : P) :
    p ∈ bucket (key ends) (backwards ends) l b ↔ ends p = ordered l b := by
  constructor
  · intro hp
    obtain ⟨kl,bb⟩ := (mem_filter.mp hp).2
    simpa only [kl,bb] using (direction ends p).symm
  · intro eq
    have kl : key ends p = l := by
      unfold key
      rw [eq]
      cases b <;> first | exact l.out_eq | exact (Sym2.eq_swap ..).trans l.out_eq
    refine mem_filter.mpr ⟨mem_univ _,kl,?_⟩
    rw [backwards,kl]
    cases b
    · simp [ordered] at eq
      simp [eq]
    · have h : ends p = l.out.swap := eq
      have ne : ends p ≠ l.out := by
        intro same
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd same
        exact loop p (h1.trans h2.symm)
      simp [ne]

variable [Fintype P]

theorem directional_counts (ends : P → X × X) (loop : ∀ p, (ends p).1 ≠ (ends p).2)
    (chosen : P → Prop)
    (balance : ∀ F : X → X → ℤ, (∀ x y, F x y = -F y x) →
      ∑ p, (if chosen p then F (ends p).1 (ends p).2 else 0) = 0)
    (l : Sym2 X) :
    ((bucket (key ends) (backwards ends) l false).filter chosen).card =
      ((bucket (key ends) (backwards ends) l true).filter chosen).card := by
  let F (x y : X) : ℤ := (if (x,y)=l.out then 1 else 0) - (if (y,x)=l.out then 1 else 0)
  have skew (x y : X) : F x y = -F y x := by dsimp only [F]; omega
  have selected (b : Bool) : (((bucket (key ends) (backwards ends) l b).filter chosen).card:ℤ) =
      ∑ p, if chosen p ∧ ends p = ordered l b then 1 else 0 := by
    have eq : (bucket (key ends) (backwards ends) l b).filter chosen =
        univ.filter (fun p => chosen p ∧ ends p = ordered l b) := by
      ext p
      simp [bucket_iff ends loop,and_comm]
    rw [eq,card_filter]
    push_cast
    rfl
  have point (p : P) : (if chosen p then F (ends p).1 (ends p).2 else 0) =
      (if chosen p ∧ ends p = ordered l false then 1 else 0) -
      (if chosen p ∧ ends p = ordered l true then 1 else 0) := by
    have swap : ((ends p).2,(ends p).1) = l.out ↔ ends p = l.out.swap := by
      change (ends p).swap = l.out ↔ _
      exact ⟨fun h => (congrArg Prod.swap h),fun h => congrArg Prod.swap h⟩
    by_cases keep : chosen p <;> simp [keep,F,ordered,swap]
  have H := balance F skew
  simp only [point,sum_sub_distrib,←selected] at H
  exact_mod_cast sub_eq_zero.mp H

end Overfull.V69.Palette.Circulation
