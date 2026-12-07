import Overfull.V69QuotientColorExtendProgram
import Overfull.V69QuotientColorAlgorithmResources

/-! Run visits in the two passes through the parallel classes of the large-order branch. -/

namespace Overfull.V69.QuotientColor

open Finset Cover Intervals

/-- Entries inspected by a single split before it reaches its endpoint. -/
def splitVisits {α : Type*} (i : ℕ) : Runs α → ℕ
  | [] => 0
  | (_,k)::t => 1 + if i=0 ∨ i<k then 0 else splitVisits (i-k) t

theorem splitVisits_le {α : Type*} (L : Runs α) (i : ℕ) : splitVisits i L ≤ L.length := by
  induction L generalizing i with
  | nil => rfl
  | cons w t ih =>
    obtain ⟨x,k⟩ := w
    simp only [splitVisits,List.length_cons]
    split <;> first | omega | exact (by have := ih (i-k); omega)

/-- Run inspections in the two splits, run mapping and two list appends of an overlay.
The extra length of the initial segment allows either association of the appends. -/
def overlayVisits {α : Type*} (lo len : ℕ) (L : Runs α) :=
  let p := splitAt lo L
  let q := splitAt len p.2
  splitVisits lo L + splitVisits len p.2 + 2*p.1.length + 2*q.1.length

theorem overlayVisits_le {α : Type*} (L : Runs α) (lo len : ℕ) : overlayVisits lo len L ≤ 6*(L.length+2) := by
  have p := (split_spec L lo).2.2
  have q := (split_spec (splitAt lo L).2 len).2.2
  have v := splitVisits_le L lo
  have w := splitVisits_le (splitAt lo L).2 len
  dsimp only [overlayVisits]
  omega

variable {n s : ℕ}

def countedPaint (L : Runs (Row n)) (r : ℕ) (pos : Fin n → Fin s) (ν : Pair n → ℕ) :
    List (Pair n) → Runs (Row n × Row n) × ℕ
  | [] => (mapRuns (fun M => (M,∅)) L,L.length)
  | p :: ps =>
    let t := countedPaint L r pos ν ps
    let lo := (roundOf pos p).val*r
    (overlay lo (ν p) (addAt p) t.1,t.2+overlayVisits lo (ν p) t.1)

theorem countedPaint_spec (L : Runs (Row n)) (r : ℕ) (pos : Fin n → Fin s) (ν : Pair n → ℕ)
    (ps : List (Pair n)) :
    (countedPaint L r pos ν ps).1 = paint L r pos ν ps ∧
    (countedPaint L r pos ν ps).2 ≤ L.length + ps.length*(6*(L.length+2*ps.length+2)) := by
  induction ps with
  | nil => simp [countedPaint,paint]
  | cons p ps ih =>
    let t := countedPaint L r pos ν ps
    change overlay _ _ _ t.1 = _ ∧ t.2 + overlayVisits _ _ t.1 ≤ _
    refine ⟨by rw [show t.1 = _ from ih.1]; rfl,?_⟩
    have size : t.1.length ≤ L.length+2*ps.length := ih.1 ▸ (paint_size L r pos ν ps).2
    have visit := (overlayVisits_le t.1 ((roundOf pos p).val*r) (ν p)).trans
      (Nat.mul_le_mul_left 6 (Nat.add_le_add_right size 2))
    have step := Nat.add_le_add ih.2 visit
    simp only [List.length_cons]
    apply step.trans
    have mono : 6*(L.length+2*ps.length+2) ≤ 6*(L.length+2*(ps.length+1)+2) := by omega
    rw [Nat.add_mul,one_mul]
    exact (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ mono) _) mono).trans_eq
      (by omega)

/-- First-fit visits at most the length of the current list in each reserve step. -/
def countedRepair (L : Runs (Row n)) (need : Pair n → ℕ) : List (Pair n) → Runs (Row n) × ℕ
  | [] => (L,0)
  | p :: ps =>
    let t := countedRepair L need ps
    (fit p (need p) t.1,t.2+t.1.length)

theorem countedRepair_spec (L : Runs (Row n)) (need : Pair n → ℕ) (ps : List (Pair n)) :
    (countedRepair L need ps).1 = repair L need ps ∧
    (countedRepair L need ps).2 ≤ ps.length*(L.length+ps.length) := by
  induction ps with
  | nil => simp [countedRepair,repair]
  | cons p ps ih =>
    let t := countedRepair L need ps
    change fit p (need p) t.1 = _ ∧ t.2+t.1.length ≤ _
    refine ⟨by rw [show t.1 = _ from ih.1]; rfl,?_⟩
    have len : t.1.length ≤ L.length+ps.length := ih.1 ▸ (repair_size L need ps).2.1
    apply (Nat.add_le_add ih.2 len).trans
    simp only [List.length_cons,Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)

theorem slot_limit (k : ℕ) (S : Finset (Fin n)) (H : ℕ) (small : S.card ≤ H) :
    slots k S ≤ n+k*H+1 := by
  have card : Sᶜ.card ≤ n := by simpa using card_le_univ Sᶜ
  have := Nat.mul_le_mul_left k small
  unfold slots
  omega

/-- Sum of the visits to run entries when painting and repairing every parallel class,
including the two scans which calculate its remaining demand. The widths of the
intervals enter only as binary numbers and are absent from this bound. -/
theorem extension_sweeps (front reserve : Runs (Row n)) (r : ℕ) (pos : Fin n → Fin s)
    (ν : Pair n → ℕ) {b : ℕ} (f : front.length ≤ b) (g : reserve.length ≤ b) :
    let ps := pairs n
    let P := initial front r pos ν
    (countedPaint front r pos ν ps).2 + (countedRepair reserve (needed front P ν) ps).2 +
      ps.length*(front.length+P.length) ≤
      b+(n*n)*(6*(b+2*(n*n)+2))+(n*n)*(b+n*n)+(n*n)*(b+(b+2*(n*n))) := by
  let ps := pairs n
  let P := initial front r pos ν
  have size : ps.length ≤ n*n := (List.dedup_sublist (BoundedOrder.pairs n)).length_le.trans_eq
    (BoundedOrder.dimensions (fun _ : Pair n => 0)).1
  have painted : P.length ≤ b+2*(n*n) := (initial_size front r pos ν).2.trans
    (by rw [Nat.mul_assoc]; exact Nat.add_le_add_right f _)
  have h := (countedPaint_spec front r pos ν ps).2
  have j := (countedRepair_spec reserve (needed front P ν) ps).2
  apply Nat.add_le_add (Nat.add_le_add (h.trans _) (j.trans _))
  · exact Nat.mul_le_mul size (Nat.add_le_add f painted)
  · apply Nat.add_le_add f
    apply Nat.mul_le_mul size
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add f (Nat.mul_le_mul_left _ size)) _)
  · exact Nat.mul_le_mul size (Nat.add_le_add g size)

end Overfull.V69.QuotientColor
