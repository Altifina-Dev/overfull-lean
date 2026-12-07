import Overfull.V69QuotientColorRounds

/-! Initial pair assignments are overlaid on copies of the original
interval rows. The first coordinate retains the existing color class;
the second accumulates exactly the surviving assignments. -/

namespace Overfull.V69.QuotientColor

open Finset Cover Intervals

variable {n s : ℕ}

def addAt (p : Pair n) (state : Row n × Row n) : Row n × Row n :=
  (state.1, if free p state.1 then insert p state.2 else state.2)

def paint (L : Runs (Row n)) (r : ℕ) (pos : Fin n → Fin s) (ν : Pair n → ℕ) :
    List (Pair n) → Runs (Row n × Row n)
  | [] => mapRuns (fun M => (M,∅)) L
  | p :: ps => overlay ((roundOf pos p).val*r) (ν p) (addAt p) (paint L r pos ν ps)

def pairs (n : ℕ) := (BoundedOrder.pairs n).dedup

def initial (L : Runs (Row n)) (r : ℕ) (pos : Fin n → Fin s) (ν : Pair n → ℕ) : Runs (Row n) :=
  mapRuns (fun z => z.1 ∪ z.2) (paint L r pos ν (pairs n))

theorem overlay_width {α : Type*} (L : Runs α) (lo len : ℕ) (f : α → α) :
    width (overlay lo len f L) = width L := by
  have eq := congrArg List.length (overlay_spec lo len f L).1
  simp only [length_expand,List.length_append,List.length_take,List.length_map,List.length_drop] at eq
  omega

theorem map_width {α β : Type*} (f : α → β) (L : Runs α) : width (mapRuns f L) = width L := by
  simpa only [length_expand,List.length_map] using congrArg List.length (expand_map f L)

theorem paint_size (L : Runs (Row n)) (r : ℕ) (pos : Fin n → Fin s) (ν : Pair n → ℕ) (ps) :
    width (paint L r pos ν ps) = width L ∧ (paint L r pos ν ps).length ≤ L.length+2*ps.length := by
  induction ps with
  | nil => exact ⟨map_width ..,by simp [paint,mapRuns]⟩
  | cons p ps ih =>
    refine ⟨(overlay_width ..).trans ih.1,?_⟩
    exact (overlay_spec ..).2.trans (by simp only [List.length_cons]; omega)

theorem paint_at (L : Runs (Row n)) (r : ℕ) (pos : Fin n → Fin s) (ν : Pair n → ℕ)
    (cap : ∀ p, ν p ≤ r) (fits : s*r ≤ width L) (ps) {i : ℕ} (hi : i < width L) :
    (atColor (paint L r pos ν ps) i).1 = atColor L i ∧
    ∀ q, q ∈ (atColor (paint L r pos ν ps) i).2 ↔ q ∈ ps ∧ i ∈ assigned r pos ν q ∧ free q (atColor L i) := by
  induction ps with
  | nil => simp [paint,at_map _ _ _ hi]
  | cons p ps ih =>
    have w := (paint_size L r pos ν ps).1
    have inRange := (assigned_bounds r pos ν p (cap p)).trans fits
    rw [paint,overlay_at _ _ (by omega) (by omega)]
    rw [←show assigned r pos ν p = Ico ((roundOf pos p).val*r) ((roundOf pos p).val*r+ν p) from rfl]
    by_cases active : i ∈ assigned r pos ν p
    · simp only [ite_eq_left active,addAt,ih.1,true_and,List.mem_cons]
      intro q
      by_cases good : free p (atColor L i) = true
      · simp only [ite_eq_left good,mem_insert,ih.2]
        grind
      · simp only [ite_eq_right good,ih.2]
        grind
    · simp only [ite_eq_right active,ih.1,true_and,List.mem_cons,ih.2]
      grind

theorem initial_size (L : Runs (Row n)) (r : ℕ) (pos : Fin n → Fin s) (ν : Pair n → ℕ) :
    width (initial L r pos ν) = width L ∧ (initial L r pos ν).length ≤ L.length+2*n*n := by
  obtain ⟨w,sz⟩ := paint_size L r pos ν (pairs n)
  have size := (List.dedup_sublist (BoundedOrder.pairs n)).length_le
  have card : (BoundedOrder.pairs n).length = n*n := by simp [BoundedOrder.pairs,List.length_flatMap]
  refine ⟨(map_width ..).trans w,?_⟩
  simp only [initial,mapRuns,List.length_map]
  apply sz.trans
  rw [Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (size.trans_eq card)) _

theorem initial_at (L : Runs (Row n)) (r : ℕ) (pos : Fin n → Fin s) (ν : Pair n → ℕ)
    (cap : ∀ p, ν p ≤ r) (fits : s*r ≤ width L) {i : ℕ} (hi : i < width L) (p : Pair n) :
    p ∈ atColor (initial L r pos ν) i ↔ p ∈ atColor L i ∨ i ∈ assigned r pos ν p ∧ free p (atColor L i) := by
  have h := paint_at L r pos ν cap fits (pairs n) hi
  rw [initial,at_map _ _ _ ((paint_size ..).1.symm ▸ hi),mem_union,h.1,h.2]
  simp [pairs,BoundedOrder.mem_pairs]

end Overfull.V69.QuotientColor
