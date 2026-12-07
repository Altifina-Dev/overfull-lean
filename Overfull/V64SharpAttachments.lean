import Overfull.V64SharpPetersen

/-! The Petersen weights and the exact truncation count in Section 10(4).
Rows 0, 1, and 3 are the three single-spoke matchings used there. -/

namespace Overfull.V64.SharpPetersen

open Finset PetersenWeights

def attachments (D r t : ℕ) : Row → ℕ :=
  let remaining := D - 2*r - 1
  let first := min (t*r-1) remaining
  ![r-1, r-1, 0, first, 0, remaining-first]

private theorem attachment_values (D r t : ℕ) :
    let c := attachments D r t
    degree c = 3 + ((r-1) + (r-1) + min (t*r-1) (D-2*r-1) +
      ((D-2*r-1) - min (t*r-1) (D-2*r-1))) ∧
    copies c 7 = 1 + (r-1) + (r-1) ∧
    copies c 9 = 1 + min (t*r-1) (D-2*r-1) ∧
    copies c 14 = 1 + ((D-2*r-1) - min (t*r-1) (D-2*r-1)) ∧
    copies c 6 = 1 + (r-1) ∧ copies c 8 = 1 + (r-1) := by
  simp [attachments, copies, rows, degree, Fin.sum_univ_succ, Nat.add_assoc]

/-- The three pairs at w₄ have respective slots 7 (to the replaced w₂),
9 (to w₁) and 14 (to x₄). The latter two have capacity tr after separation. -/
theorem attachment_bundles {D r t : ℕ} (hr : 0 < r) (ht : 0 < t) (large : 4*r ≤ D) :
    let c := attachments D r t
    degree c = D ∧ copies c 7 = 2*r-1 ∧ copies c 6 = r ∧ copies c 8 = r ∧
    copies c 7 + min (t*r) (copies c 9) + min (t*r) (copies c 14) =
      min D (2*(t*r) + 2*r-1) := by
  obtain ⟨total, block, first, spoke, insideA, insideB⟩ := attachment_values D r t
  have pos := Nat.mul_pos ht hr
  dsimp only
  rw [total, block, first, spoke, insideA, insideB]
  omega

theorem attachment_one {D r : ℕ} (hr : 0 < r) (large : 4*r ≤ D) :
    let c := attachments D r 1
    copies c 7 = 2*r-1 ∧ copies c 9 = r ∧ copies c 14 = D-3*r+1 ∧
      copies c 7 + min r (copies c 9) + min r (copies c 14) = 4*r-1 := by
  obtain ⟨_, block, first, spoke, _, _⟩ := attachment_values D r 1
  dsimp only
  rw [block, first, spoke, Nat.one_mul]
  omega

theorem attachment_balance {D r t : ℕ} (hr : 0 < r) (large : 4*r ≤ D) :
    let c := attachments D r t
    (2*r-1) + (copies c 14 + copies c 9) = D := by
  obtain ⟨_,_,first,spoke,_,_⟩ := attachment_values D r t
  dsimp only
  rw [first,spoke]
  omega

/-- The quotient prior to replacing four vertices, with its odd pentagon,
its double cover, and the prescribed numbers on the three bundles. -/
theorem attachment_quotient {D r t : ℕ} (hr : 0 < r) (ht : 0 < t) (large : 4*r ≤ D) :
    let c := attachments D r t
    PetersenObstruction (graph c) D ∧ (graph c).PerfectMatchingCover 2 (2*D) ∧
      (graph c).chromaticIndex = D+1 ∧
      (graph c).multiplicity (true,2) (true,4) +
        min (t*r) ((graph c).multiplicity (true,4) (true,1)) +
        min (t*r) ((graph c).multiplicity (false,4) (true,4)) =
        min D (2*(t*r)+2*r-1) := by
  let c := attachments D r t
  have data := attachment_bundles hr ht large
  have deg : degree c = D := data.1
  change PetersenObstruction (graph c) D ∧ (graph c).PerfectMatchingCover 2 (2*D) ∧
    (graph c).chromaticIndex = D+1 ∧ _
  refine ⟨by simpa only [deg] using obstruction c, by simpa only [deg] using doubleCover c,
    by simpa only [deg] using chromaticIndex c, ?_⟩
  have bundle (s : Slot) : (graph c).multiplicity (ends s).1 (ends s).2 = copies c s :=
    ((layout c).weight_eq_multiplicity s).symm.trans (weight c s)
  have s₇ : (graph c).multiplicity (true,2) (true,4) = copies c 7 := bundle 7
  have s₉ : (graph c).multiplicity (true,4) (true,1) = copies c 9 := bundle 9
  have s₁₄ : (graph c).multiplicity (false,4) (true,4) = copies c 14 := bundle 14
  change (graph c).multiplicity _ _ + min _ ((graph c).multiplicity _ _) +
    min _ ((graph c).multiplicity _ _) = _
  rw [s₇, s₉, s₁₄]
  exact data.2.2.2.2

end Overfull.V64.SharpPetersen
