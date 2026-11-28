import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact integer bounds in Theorems 1.1 and 1.3, and the slack bound
used to eliminate an exceptional five-label configuration in §4.2. -/

namespace Overfull

theorem general_order_bound (n d : ℕ) :
    2 * ((n - 1) / 8) ≤ d ↔ n ≤ 8 * (d / 2) + 8 := by omega

theorem general_order_bound_even (n r : ℕ) :
    2 * ((n - 1) / 8) ≤ 2 * r ↔ n ≤ 4 * (2 * r) + 8 := by omega

theorem general_order_bound_odd (n r : ℕ) :
    2 * ((n - 1) / 8) ≤ 2 * r + 1 ↔ n ≤ 4 * (2 * r + 1) + 4 := by omega

theorem regular_order_bound (n d : ℕ) (even : n % 2 = 0) :
    2 * (n / 10) ≤ d ↔ n ≤ 10 * (d / 2) + 8 := by omega

theorem regular_order_bound_even (n r : ℕ) (even : n % 2 = 0) :
    2 * (n / 10) ≤ 2 * r ↔ n ≤ 5 * (2 * r) + 8 := by omega

theorem regular_order_bound_odd (n r : ℕ) (even : n % 2 = 0) :
    2 * (n / 10) ≤ 2 * r + 1 ↔ n ≤ 5 * (2 * r + 1) + 3 := by omega

/-- The smallest of four even blocks with an original vertex outside them
satisfies (4.3). The size premise also allows additional uncovered vertices. -/
theorem four_block_bound {a n d : ℕ} (even : a % 2 = 0)
    (room : 4 * a + 1 ≤ n) (degree : 2 * ((n - 1) / 8) ≤ d) : a ≤ d := by omega

/-- The corresponding argument for five even blocks in Lemma 4.5. -/
theorem five_block_bound {a n d : ℕ} (even : a % 2 = 0)
    (room : 5 * a ≤ n) (degree : 2 * (n / 10) ≤ d) : a ≤ d := by omega

/-- Numerical step in (4.4) and its version with leaves in Lemma 4.5.
Here `t` original vertices and `leaves` leaves represent the four incidences.
`eRest` and `eMarked` count edges in the unmarked and marked vertex sets. -/
theorem boundary_slack_pos {a d t leaves eRest eMarked : ℤ}
    (ha : 12 < a) (had : a ≤ d) (ht : 0 ≤ t) (hl : 0 ≤ leaves)
    (hmarks : t + leaves ≤ 3) (hsimple : 2 * eRest ≤ (a - t) * (a - t - 1))
    (hedges : 0 ≤ eMarked) :
    0 < d * (a - 2 * t) - 2 * eRest + 2 * eMarked - 2 * leaves := by
  have hprod := mul_nonneg (show 0 ≤ d - a by omega) (show 0 ≤ a - 2*t by omega)
  have hcost : t * (t + 1) + 2 * leaves ≤ 12 := by
    have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases this with h | h | h | h <;> subst t <;> omega
  nlinarith

end Overfull
