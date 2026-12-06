import Overfull.V64DetachmentStep
import Mathlib.Data.Nat.Choose.Basic

/-! Integer bounds carried by the unfinished vertices in the detachment.
The same proportion argument treats a count per vertex and a count per pair. -/

namespace Overfull.V64.Detachment

/-- The selected integer is a floor or a ceiling. -/
def Rounds (x : ℝ) (n : ℕ) : Prop := ⌊x⌋ ≤ (n : ℤ) ∧ (n : ℤ) ≤ ⌈x⌉

private theorem integer_window {z a b : ℤ} {q : ℝ} (low : (a : ℝ) ≤ q) (hi : q ≤ (b : ℝ))
    (near : q-1 < (z : ℝ) ∧ (z : ℝ) < q+1) : a ≤ z ∧ z ≤ b := by
  have lp : (a:ℝ)-1 < z := by linarith only [low,near.1]
  have hp : (z:ℝ) < b+1 := by linarith only [hi,near.2]
  have l : a-1 < z := by exact_mod_cast lp
  have h : z < b+1 := by exact_mod_cast hp
  omega

/-- If a block of m objects has a per-slot capacity interval [a,b], splitting
off a rounded proportional share for l slots leaves valid bounds on both sides. -/
theorem split_capacity {m n l r a b : ℕ} (slots : 0 < l+r)
    (low : a*(l+r) ≤ m) (hi : m ≤ b*(l+r))
    (pick : Rounds ((m:ℝ)*l/(l+r)) n) :
    a*l ≤ n ∧ n ≤ b*l ∧ n ≤ m ∧ a*r ≤ m-n ∧ m-n ≤ b*r := by
  let q := (m:ℝ)*l/(l+r)
  change ⌊q⌋ ≤ (n:ℤ) ∧ (n:ℤ) ≤ ⌈q⌉ at pick
  have kp : 0 < (l:ℝ)+r := by exact_mod_cast slots
  have ll : (a:ℝ)*((l:ℝ)+r) ≤ m := by exact_mod_cast low
  have hh : (m:ℝ) ≤ b*((l:ℝ)+r) := by exact_mod_cast hi
  have est (u : ℕ) : (a:ℝ)*u ≤ (m:ℝ)*u/(l+r) ∧ (m:ℝ)*u/(l+r) ≤ b*u := by
    constructor
    · apply (le_div_iff₀ kp).mpr
      simpa only [mul_right_comm] using mul_le_mul_of_nonneg_right ll (Nat.cast_nonneg u)
    · apply (div_le_iff₀ kp).mpr
      simpa only [mul_right_comm] using mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg u)
  have next : (m:ℝ)-q = m*r/(l+r) := by dsimp [q]; field_simp; ring
  have near : q-1 < n ∧ (n:ℝ) < q+1 := by
    exact ⟨(Int.sub_one_lt_floor q).trans_le (by exact_mod_cast pick.1),
      (show (n:ℝ) ≤ ⌈q⌉ by exact_mod_cast pick.2).trans_lt (Int.ceil_lt_add_one q)⟩
  have first := integer_window (z := n) (a := (a:ℤ)*l) (b := (b:ℤ)*l) (q := q)
    (by simpa [q] using (est l).1) (by simpa [q] using (est l).2) near
  have second := integer_window (z := (m:ℤ)-n) (a := (a:ℤ)*r) (b := (b:ℤ)*r) (q := (m:ℝ)-q)
    (by rw [next]; simpa using (est r).1) (by rw [next]; simpa using (est r).2)
    (by push_cast; constructor <;> linarith only [near.1,near.2])
  have first' : a*l ≤ n ∧ n ≤ b*l := by exact_mod_cast first
  have nm : n ≤ m := by
    have nz : 0 ≤ (a:ℤ)*r := by positivity
    omega
  have second' : a*r ≤ m-n ∧ m-n ≤ b*r := by
    exact_mod_cast (show ((a:ℤ)*r ≤ ((m-n:ℕ):ℤ) ∧ ((m-n:ℕ):ℤ) ≤ (b:ℤ)*r) by
      rwa [Nat.cast_sub nm])
  exact ⟨first'.1,first'.2,nm,second'⟩

theorem vertex_step {m n k a b : ℕ} (low : a*(k+1) ≤ m) (hi : m ≤ b*(k+1))
    (pick : Rounds ((m:ℝ)/(k+1)) n) :
    a ≤ n ∧ n ≤ b ∧ n ≤ m ∧ a*k ≤ m-n ∧ m-n ≤ b*k := by
  simpa only [Nat.mul_one] using split_capacity (l := 1) (r := k) (by omega)
    (by simpa [Nat.add_comm] using low) (by simpa [Nat.add_comm] using hi)
    (by simpa [add_comm] using pick)

theorem pair_step {m n k a b : ℕ} (low : a*(k+2).choose 2 ≤ m)
    (hi : m ≤ b*(k+2).choose 2) (pick : Rounds (2*(m:ℝ)/(k+2)) n) :
    a*(k+1) ≤ n ∧ n ≤ b*(k+1) ∧ n ≤ m ∧
      a*(k+1).choose 2 ≤ m-n ∧ m-n ≤ b*(k+1).choose 2 := by
  have split : (k+2).choose 2 = k+1+(k+1).choose 2 := by
    rw [Nat.choose_succ_succ' (k+1) 1, Nat.choose_one_right]
  have twice (k : ℕ) : 2*(k+1).choose 2 = (k+1)*k := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.choose_succ_succ' (k+1) 1, Nat.choose_one_right, Nat.mul_add,ih]; ring
  have denom : 2*((k+1:ℝ)+(k+1).choose 2) = (k+1)*(k+2) := by
    have hh : 2*(((k+1).choose 2 : ℕ):ℝ) = (k+1)*k := by exact_mod_cast twice k
    linarith only [hh, show ((k:ℝ)+1)*(k+2) = 2*(k+1)+(k+1)*k by ring]
  apply split_capacity (by omega) (by rwa [← split]) (by rwa [← split])
  convert pick using 1
  push_cast
  field_simp
  nlinarith only [congrArg (fun x : ℝ => x*m) denom]

end Overfull.V64.Detachment
