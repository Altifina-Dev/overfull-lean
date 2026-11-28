import Overfull.CaoChenMarkedSwitch

/-! A capped potential for missing colors at finitely many marked vertices. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical
variable {V : Type} {D : ℕ} {G : SimpleGraph V} (c : PEC G (Fin D))

noncomputable def commonMarks (B : Finset (Fin D)) (v : V) := B ∩ missing c v

noncomputable def markScore (T : Finset V) (B : Finset (Fin D)) (k : ℕ) :=
  ∑ v∈T, min k (commonMarks c B v).card

theorem choose_marks (B : Finset (Fin D)) (k : ℕ) :
    ∃ E : V → Finset (Fin D), ∀ v, E v⊆commonMarks c B v ∧ (E v).card=min k (commonMarks c B v).card := by
  classical
  choose E h using fun v => exists_subset_card_eq (min_le_right k (commonMarks c B v).card)
  exact ⟨E,h⟩

theorem maximize_marks {x y : V} (hole : Hole c x y) (C B : Finset (Fin D)) (T : Finset V) (k : ℕ) :
    ∃ f : PEC G (Fin D), Hole f x y ∧ Guard x C c f ∧
      ∀ g : PEC G (Fin D), Hole g x y → Guard x C c g → markScore g T B k≤markScore f T B k := by
  classical
  have bound (f : PEC G (Fin D)) : markScore f T B k≤T.card*k := by
    simpa [markScore] using sum_le_sum (s:=T) (fun v _ => min_le_left k (commonMarks f B v).card)
  let A := (range (T.card*k+1)).filter (fun n => ∃ f : PEC G (Fin D),
    Hole f x y ∧ Guard x C c f ∧ markScore f T B k=n)
  have mem (f : PEC G (Fin D)) (fh : Hole f x y) (fg : Guard x C c f) : markScore f T B k∈A :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bound f)),f,fh,fg,rfl⟩
  have ne : A.Nonempty := ⟨_,mem c hole (.refl ..)⟩
  obtain ⟨f,fh,fg,eq⟩ := (mem_filter.mp (max'_mem A ne)).2
  exact ⟨f,fh,fg,fun g gh gg => eq ▸ le_max' A _ (mem g gh gg)⟩

theorem swap_gains_mark (T : Finset V) (B : Finset (Fin D)) (k : ℕ) (E : V → Finset (Fin D))
    (spec : ∀ v, E v⊆commonMarks c B v ∧ (E v).card=min k (commonMarks c B v).card)
    {a b : Fin D} {w : V} (inT : w∈T) (free : c.IsFree w a) (aB : a∉B) (bB : b∈B)
    (poor : (commonMarks c B w).card<k) (new : b∉E w)
    (hold : ∀ v∈T, b∈E v → ¬(c.kempeGraph a b).Reachable w v) :
    markScore c T B k < markScore (c.kempeSwap a b w) T B k := by
  classical
  let f := c.kempeSwap a b w
  have keep (v : V) (hv : v∈T) : E v⊆commonMarks f B v := by
    intro d hd
    obtain ⟨dB,used⟩ := mem_inter.mp ((spec v).1 hd)
    refine mem_inter.mpr ⟨dB,(mem_missing ..).mpr ?_⟩
    have old := (mem_missing ..).mp used
    by_cases db : d=b
    · subst d
      exact (c.isFree_kempeSwap_of_not_reachable _ _ (hold v hv hd) _).mpr old
    · have da : d≠a := fun eq => aB (eq ▸ dB)
      exact fun u use => old u ((swap_fixed_color c da db w v u).mp use)
  have fresh : b∈commonMarks f B w := mem_inter.mpr ⟨bB,(mem_missing ..).mpr
    ((c.isFree_kempeSwap_of_reachable a b (Reachable.refl w) b).mpr (by simpa using free))⟩
  have inc (v) (hv : v∈T) : min k (commonMarks c B v).card≤min k (commonMarks f B v).card :=
    le_min (min_le_left ..) ((spec v).2 ▸ card_le_card (keep v hv))
  have gain : min k (commonMarks c B w).card < min k (commonMarks f B w).card := by
    have sub := card_le_card (insert_subset fresh (keep w inT))
    rw [card_insert_of_notMem new,(spec w).2,min_eq_right poor.le] at sub
    omega
  exact sum_lt_sum (fun v hv => inc v hv) ⟨_,inT,gain⟩

end Overfull.CaoChen
