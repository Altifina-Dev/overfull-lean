import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith

/-! Bounded differences for a uniformly random marking of a fixed finite
edge set. Counts of different walks may use the same edge mark.
Conditioning on one mark at a time gives the exponential-moment bound. -/

namespace Overfull.V64.Marking

open Finset
open scoped BigOperators
open scoped Classical

def BoundedChanges {I : Type*} (f : (I → Bool) → ℝ) (c : I → ℝ) : Prop :=
  ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i

private theorem split_mean {n : ℕ} (f : (Fin (n+1) → Bool) → ℝ) :
    (𝔼 x, f x) = ((𝔼 y, f (Fin.cons true y)) + (𝔼 y, f (Fin.cons false y)))/2 := by
  let e := Fin.consEquiv (n := n) (fun _ => Bool)
  have equivalent := Fintype.expect_equiv e (fun x => f (Fin.cons x.1 x.2)) f (fun _ => rfl)
  rw [← equivalent]
  have prod := expect_product' (univ : Finset Bool) (univ : Finset (Fin n → Bool))
    (fun b y => f (Fin.cons b y))
  rw [univ_product_univ] at prod
  rw [prod, Fintype.expect_eq_sum_div_card]
  simp

private theorem mgf_fin {n : ℕ} (f : (Fin n → Bool) → ℝ) (c : Fin n → ℝ)
    (change : BoundedChanges f c) (t : ℝ) :
    (𝔼 x, Real.exp (t*(f x - (𝔼 y, f y)))) ≤ Real.exp (t^2*(∑ i, c i ^ 2)/8) := by
  induction n with
  | zero =>
    let z : Fin 0 → Bool := Fin.elim0
    have eq (x : Fin 0 → Bool) : f x = f z := congrArg f (Subsingleton.elim _ _)
    simp only [eq, Fintype.expect_const, sub_self, mul_zero, Real.exp_zero, univ_eq_empty,
      sum_empty, zero_div, le_refl]
  | succ n ih =>
    let F (b : Bool) (y : Fin n → Bool) := f (Fin.cons b y)
    let M (b : Bool) := 𝔼 y, F b y
    let mid := (M true + M false)/2
    let K := t^2*(∑ i : Fin n, c i.succ ^ 2)/8
    have means : (𝔼 y, f y) = mid := split_mean f
    have ch (b : Bool) : BoundedChanges (F b) (fun i => c i.succ) := by
      intro i x y off
      apply change i.succ
      intro j
      refine Fin.cases (by simp) (fun j hj => ?_) j
      simpa only [Fin.cons_succ] using off j (fun e => hj (congrArg Fin.succ e))
    have first (y : Fin n → Bool) : |F true y - F false y| ≤ c 0 := by
      apply change 0
      intro j
      refine Fin.cases (by simp) (fun j _ => ?_) j
      simp
    have upper : M true - M false ≤ c 0 := by
      rw [show M true - M false = (𝔼 y, (F true y - F false y)) from (expect_sub_distrib _ _ _).symm]
      exact expect_le univ_nonempty fun y _ => (abs_le.mp (first y)).2
    have lower : -(c 0) ≤ M true - M false := by
      rw [show M true - M false = (𝔼 y, (F true y - F false y)) from (expect_sub_distrib _ _ _).symm]
      exact le_expect univ_nonempty fun y _ => (abs_le.mp (first y)).1
    have exps (b : Bool) :
        (𝔼 y, Real.exp (t*(F b y-mid))) ≤ Real.exp (t*(M b-mid)) * Real.exp K := by
      have decomp (y) : Real.exp (t*(F b y-mid)) =
          Real.exp (t*(M b-mid)) * Real.exp (t*(F b y-M b)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      simp_rw [decomp]
      rw [← mul_expect]
      exact mul_le_mul_of_nonneg_left (ih (F b) _ (ch b)) (Real.exp_pos _).le
    let s := t * (M true - M false)/2
    have s1 : t*(M true-mid) = s := by dsimp [s, mid]; ring
    have s0 : t*(M false-mid) = -s := by dsimp [s, mid]; ring
    have square : s^2/2 ≤ t^2*c 0^2/8 := by
      have ab := mul_nonneg (show 0 ≤ c 0 - (M true - M false) by linarith)
        (show 0 ≤ c 0 + (M true - M false) by linarith)
      dsimp [s]
      nlinarith only [mul_nonneg (sq_nonneg t) ab]
    rw [means, split_mean]
    change ((𝔼 y, Real.exp (t*(F true y-mid))) + (𝔼 y, Real.exp (t*(F false y-mid))))/2 ≤ _
    calc
      _ ≤ ((Real.exp s + Real.exp (-s))/2) * Real.exp K := by
        have h1 := exps true
        have h0 := exps false
        rw [s1] at h1
        rw [s0] at h0
        linarith
      _ = Real.cosh s * Real.exp K := by rw [Real.cosh_eq]
      _ ≤ Real.exp (t^2*c 0^2/8) * Real.exp K := mul_le_mul_of_nonneg_right
        ((Real.cosh_le_exp_half_sq s).trans (Real.exp_le_exp.mpr square)) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, Fin.sum_univ_succ]; dsimp [K]; congr 1; ring

/-- McDiarmid's exponential moment estimate for arbitrary functions of a
finite collection of independent fair signs. The constants bound the change
caused by resampling one sign while keeping every other sign fixed. -/
theorem bounded_differences_mgf {I : Type*} [Fintype I] (f : (I → Bool) → ℝ) (c : I → ℝ)
    (change : BoundedChanges f c) (t : ℝ) :
    (𝔼 x, Real.exp (t*(f x - (𝔼 y, f y)))) ≤ Real.exp (t^2*(∑ i, c i ^ 2)/8) := by
  classical
  let e := Fintype.equivFin I
  let lift (a : Fin (Fintype.card I) → Bool) := fun i : I => a (e i)
  let reindex : (Fin (Fintype.card I) → Bool) ≃ (I → Bool) := e.symm.arrowCongr (Equiv.refl Bool)
  have mean (g : (I → Bool) → ℝ) : (𝔼 a, g (lift a)) = 𝔼 x, g x :=
    Fintype.expect_equiv reindex _ _ (fun _ => rfl)
  have ch : BoundedChanges (fun a => f (lift a)) (fun k => c (e.symm k)) := by
    intro k a b off
    apply change (e.symm k)
    intro j hj
    exact off (e j) (fun eq => hj (e.eq_symm_apply.mpr eq))
  have bound := mgf_fin (fun a => f (lift a)) _ ch t
  rw [mean f, mean (fun x => Real.exp (t*(f x - (𝔼 y, f y))))] at bound
  have sumEq := e.symm.sum_comp (fun i => c i ^ 2)
  simpa only [sumEq] using bound

/-- One assignment of edge marks satisfies every requested lower bound
when the sum of their exponential tail estimates is below one. -/
theorem simultaneous_lower {I J : Type*} [Fintype I] [Fintype J]
    (f : J → (I → Bool) → ℝ) (c : J → I → ℝ) (a t : J → ℝ)
    (change : ∀ j, BoundedChanges (f j) (c j)) (tp : ∀ j, 0 < t j)
    (budget : (∑ j, Real.exp ((t j)^2*(∑ i, c j i ^ 2)/8 - t j*a j)) < 1) :
    ∃ ω : I → Bool, ∀ j, (𝔼 y, f j y) - a j < f j ω := by
  let cost (ω : I → Bool) (j : J) :=
    Real.exp ((-t j)*(f j ω - (𝔼 y, f j y)) - t j*a j)
  have rowBound (j : J) : (𝔼 ω, cost ω j) ≤
      Real.exp ((t j)^2*(∑ i, c j i ^ 2)/8 - t j*a j) := by
    simp only [cost, Real.exp_sub, div_eq_mul_inv]
    rw [← expect_mul]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Real.exp_pos _).le)
    simpa only [neg_sq, div_eq_mul_inv] using bounded_differences_mgf (f j) (c j) (change j) (-t j)
  have avg : (𝔼 ω, ∑ j, cost ω j) < 1 := by
    rw [expect_sum_comm]
    exact (sum_le_sum (fun j _ => rowBound j)).trans_lt budget
  obtain ⟨ω, _, hω⟩ := exists_lt_of_expect_lt univ_nonempty avg
  refine ⟨ω, fun j => ?_⟩
  have h := (single_le_sum (s := univ) (f := cost ω)
    (fun k _ => (Real.exp_pos _).le) (mem_univ j)).trans_lt hω
  have neg := Real.exp_lt_one_iff.mp h
  change (-t j)*(f j ω - (𝔼 y, f j y)) - t j*a j < 0 at neg
  apply lt_of_mul_lt_mul_left (a := t j) _ (tp j).le
  linarith

/-- Lower-tail probability for a uniformly random marking, written as
the mean of the indicator of the undesired event. -/
theorem lower_tail_of_sum_le {I : Type*} [Fintype I] (f : (I → Bool) → ℝ) (c : I → ℝ)
    (change : BoundedChanges f c) {a S : ℝ} (ap : 0 < a) (sp : 0 < S)
    (cap : ∑ i, c i ^ 2 ≤ S) :
    (𝔼 ω, (if f ω ≤ (𝔼 y, f y) - a then (1:ℝ) else 0)) ≤
      Real.exp (-2*a^2/S) := by
  let t := 4*a/S
  have tp : 0 < t := div_pos (by linarith) sp
  have point (ω : I → Bool) :
      (if f ω ≤ (𝔼 y, f y) - a then (1:ℝ) else 0) ≤
      Real.exp ((-t)*(f ω - (𝔼 y, f y)) - t*a) := by
    split_ifs with h
    · apply Real.one_le_exp
      nlinarith only [mul_nonneg tp.le (sub_nonneg.mpr h)]
    · exact (Real.exp_pos _).le
  apply (expect_le_expect (s := univ) (fun ω _ => point ω)).trans
  simp_rw [Real.exp_sub, div_eq_mul_inv]
  rw [← expect_mul]
  have bound := bounded_differences_mgf f c change (-t)
  rw [neg_sq] at bound
  have weaken : Real.exp (t^2*(∑ i, c i ^ 2)/8) ≤ Real.exp (t^2*S/8) := by gcongr
  apply (mul_le_mul_of_nonneg_right (bound.trans weaken) (inv_nonneg.mpr (Real.exp_pos _).le)).trans
  change Real.exp (t^2*S/8) * (Real.exp (t*a))⁻¹ ≤ _
  rw [← div_eq_mul_inv, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  change t^2*S/8 - t*a ≤ -2*a^2*S⁻¹
  apply le_of_eq
  dsimp [t]
  field_simp [sp.ne']
  ring

/-- The sharp fair-sign lower-tail estimate with the sum of squared
coordinate changes as denominator. -/
theorem lower_tail {I : Type*} [Fintype I] (f : (I → Bool) → ℝ) (c : I → ℝ)
    (change : BoundedChanges f c) {a : ℝ} (ap : 0 < a) (sp : 0 < ∑ i, c i ^ 2) :
    (𝔼 ω, (if f ω ≤ (𝔼 y, f y) - a then (1:ℝ) else 0)) ≤
      Real.exp (-2*a^2/(∑ i, c i ^ 2)) :=
  lower_tail_of_sum_le f c change ap sp le_rfl

theorem two_sided_tail {I : Type*} [Fintype I] (f : (I → Bool) → ℝ) (c : I → ℝ)
    (change : BoundedChanges f c) {a S : ℝ} (ap : 0 < a) (sp : 0 < S)
    (cap : ∑ i, c i ^ 2 ≤ S) :
    (𝔼 ω, (if a ≤ |f ω - (𝔼 y, f y)| then (1:ℝ) else 0)) ≤
      2*Real.exp (-2*a^2/S) := by
  have change' : BoundedChanges (fun ω => -f ω) c := by
    intro i x y off
    rw [show -f x - -f y = -(f x - f y) by ring, abs_neg]
    exact change i x y off
  let lo (ω : I → Bool) : ℝ := if f ω ≤ (𝔼 y, f y) - a then 1 else 0
  let hi (ω : I → Bool) : ℝ := if -f ω ≤ (𝔼 y, -f y) - a then 1 else 0
  have point (ω : I → Bool) :
      (if a ≤ |f ω - (𝔼 y, f y)| then (1:ℝ) else 0) ≤ lo ω + hi ω := by
    simp only [lo, hi, expect_neg_distrib, le_abs]
    split_ifs <;> grind
  apply (expect_le_expect (s := univ) (fun ω _ => point ω)).trans
  rw [expect_add_distrib, two_mul]
  exact add_le_add (lower_tail_of_sum_le _ _ change ap sp cap)
    (lower_tail_of_sum_le _ _ change' ap sp cap)

end Overfull.V64.Marking
