import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Linarith

/-! The bounded-differences exponential moment on a product of finite probability spaces. -/

namespace Overfull.V69.BoundedDifferences

open MeasureTheory ProbabilityTheory Finset

/-- Resampling one coordinate while fixing every other one changes the function by at most
the specified amount for that coordinate. The coordinate spaces may all be different. -/
def BoundedChanges {I : Type*} {X : I → Type*} (f : (∀ i, X i) → ℝ) (c : I → ℝ) : Prop :=
  ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i

private theorem integral_split {n : ℕ} {X : Fin (n+1) → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (f : (∀ i, X i) → ℝ) :
    ∫ x, f x ∂Measure.pi μ =
      ∫ b, ∫ y, f (Fin.cons b y) ∂Measure.pi (fun i : Fin n => μ i.succ) ∂μ 0 := by
  calc
    _ = ∫ z : X 0 × (∀ i : Fin n, X i.succ), f (Fin.cons z.1 z.2)
          ∂(μ 0).prod (Measure.pi (fun i : Fin n => μ i.succ)) := by
      rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).integral_comp']
      simp only [Fin.zero_succAbove]
      congr 1
      funext z
      congr 1
      change Fin.insertNth 0 z.1 z.2 = Fin.cons z.1 z.2
      exact Fin.insertNth_zero z.1 z.2
    _ = _ := integral_prod _ Integrable.of_finite

private theorem single_coordinate {B : Type*} [Fintype B] [MeasurableSpace B]
    [MeasurableSingletonClass B] (μ : Measure B) [IsProbabilityMeasure μ]
    (M : B → ℝ) {c : ℝ} (hc : 0 ≤ c) (osc : ∀ b b', M b - M b' ≤ c) (t : ℝ) :
    (∫ b, Real.exp (t * (M b - ∫ b', M b' ∂μ)) ∂μ) ≤ Real.exp (t^2*c^2/8) := by
  have := nonempty_of_isProbabilityMeasure μ
  obtain ⟨b₀, _, hmin⟩ := Finset.univ.exists_min_image M Finset.univ_nonempty
  have hI : ∀ᵐ b ∂μ, M b ∈ Set.Icc (M b₀) (M b₀ + c) :=
    Filter.Eventually.of_forall fun b => ⟨hmin b (mem_univ _), by linarith [osc b b₀]⟩
  have h := (hasSubgaussianMGF_of_mem_Icc (measurable_of_finite M).aemeasurable hI).mgf_le t
  apply h.trans
  apply Real.exp_le_exp.mpr
  simp only [add_sub_cancel_left, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
    coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hc]
  exact le_of_eq (by ring)

/-- Tensorization of Hoeffding's lemma. Each coordinate has its own arbitrary law. -/
theorem product_mgf {n : ℕ} {X : Fin n → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (∀ i, X i) → ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (change : BoundedChanges f c) (t : ℝ) :
    (∫ x, Real.exp (t * (f x - ∫ y, f y ∂Measure.pi μ)) ∂Measure.pi μ) ≤
      Real.exp (t^2*(∑ i, c i ^ 2)/8) := by
  induction n with
  | zero =>
    let z : ∀ i, X i := fun i => i.elim0
    have eq (x : ∀ i, X i) : f x = f z := congrArg f (Subsingleton.elim _ _)
    simp [eq]
  | succ n ih =>
    let ν := Measure.pi (fun i : Fin n => μ i.succ)
    let F (b : X 0) (y : ∀ i : Fin n, X i.succ) := f (Fin.cons b y)
    let M (b : X 0) := ∫ y, F b y ∂ν
    let m := ∫ b, M b ∂μ 0
    let K := t^2*(∑ i : Fin n, c i.succ ^ 2)/8
    have hm : (∫ x, f x ∂Measure.pi μ) = m := integral_split μ f
    have ch (b : X 0) : BoundedChanges (F b) (fun i => c i.succ) := by
      intro i x y off
      apply change i.succ
      intro j
      refine Fin.cases (by simp) (fun j hj => ?_) j
      simpa only [Fin.cons_succ] using off j (fun e => hj (congrArg Fin.succ e))
    have osc (b b' : X 0) : M b - M b' ≤ c 0 := by
      change (∫ y, F b y ∂ν) - (∫ y, F b' y ∂ν) ≤ c 0
      rw [← integral_sub Integrable.of_finite Integrable.of_finite]
      calc
        _ ≤ ∫ _ : ∀ i : Fin n, X i.succ, c 0 ∂ν := by
          apply integral_mono Integrable.of_finite (integrable_const _)
          intro y
          apply (le_abs_self _).trans (change 0 _ _ ?_)
          intro j
          exact Fin.cases (by simp) (fun _ _ => by simp) j
        _ = _ := by simp
    have fibers (b : X 0) :
        (∫ y, Real.exp (t*(F b y-m)) ∂ν) ≤ Real.exp (t*(M b-m))*Real.exp K := by
      have eq (y) : Real.exp (t*(F b y-m)) =
          Real.exp (t*(M b-m))*Real.exp (t*(F b y-M b)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      simp_rw [eq]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (ih (fun i => μ i.succ) (F b) _ (fun i => hc i.succ) (ch b)) (Real.exp_pos _).le
    rw [hm, integral_split]
    calc
      _ ≤ ∫ b, Real.exp (t*(M b-m))*Real.exp K ∂μ 0 :=
        integral_mono Integrable.of_finite Integrable.of_finite fibers
      _ = (∫ b, Real.exp (t*(M b-m)) ∂μ 0) * Real.exp K := integral_mul_const _ _
      _ ≤ Real.exp (t^2*c 0^2/8)*Real.exp K := mul_le_mul_of_nonneg_right
        (single_coordinate (μ 0) M (hc 0) osc t) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, Fin.sum_univ_succ]; dsimp [K]; congr 1; ring

end Overfull.V69.BoundedDifferences
