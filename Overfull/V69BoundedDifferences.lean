import Overfull.V69BoundedDifferencesProduct
import Mathlib.Probability.Independence.Basic

/-! The two one-sided bounds of v69 Lemma 2.3 for independent finite-range random variables. -/

namespace Overfull.V69.BoundedDifferences

open MeasureTheory ProbabilityTheory

/-- McDiarmid's inequality for arbitrary independent laws on finite coordinate types, on
an arbitrary probability space. -/
theorem finite_alphabet_tails {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Fin n → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (Z : ∀ i, Ω → X i) (hZ : ∀ i, Measurable (Z i)) (ind : iIndepFun Z μ)
    (f : (∀ i, X i) → ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (change : BoundedChanges f c)
    (spos : 0 < ∑ i, c i ^ 2) {a : ℝ} (apos : 0 < a) :
    let Y := fun ω => f (fun i => Z i ω)
    μ.real {ω | a ≤ Y ω - ∫ w, Y w ∂μ} ≤ Real.exp (-2*a^2/(∑ i, c i ^ 2)) ∧
    μ.real {ω | Y ω - (∫ w, Y w ∂μ) ≤ -a} ≤ Real.exp (-2*a^2/(∑ i, c i ^ 2)) := by
  let z (ω : Ω) := fun i => Z i ω
  let ν := Measure.pi (fun i => μ.map (Z i))
  have hz : Measurable z := measurable_pi_iff.mpr hZ
  have law : μ.map z = ν := ind.map_fun_eq_pi_map fun i => (hZ i).aemeasurable
  let S := ∑ i, c i ^ 2
  let v : NNReal := ⟨S/4, by dsimp [S]; positivity⟩
  have p : HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂ν) v ν := by
    refine ⟨fun _ => Integrable.of_finite, fun t => ?_⟩
    apply (product_mgf (fun i => μ.map (Z i)) f c hc change t).trans
    apply Real.exp_le_exp.mpr
    change t^2*S/8 ≤ S/4*t^2/2
    exact le_of_eq (by ring)
  have mean : (∫ x, f x ∂ν) = ∫ w, f (z w) ∂μ := by
    rw [← law]
    exact integral_map hz.aemeasurable (measurable_of_finite f).aestronglyMeasurable
  rw [← law] at p
  have on_Ω := p.of_map hz.aemeasurable
  change HasSubgaussianMGF (fun w => f (z w) - ∫ x, f x ∂μ.map z) v μ at on_Ω
  rw [law, mean] at on_Ω
  have rate : -a^2 / (2*(v : ℝ)) = -2*a^2/S := by
    change -a^2/(2*(S/4)) = -2*a^2/S
    have hs : S ≠ 0 := spos.ne'
    field_simp
    ring
  have upper := on_Ω.measure_ge_le apos.le
  have lower := on_Ω.neg.measure_ge_le apos.le
  rw [rate] at upper lower
  refine ⟨upper, ?_⟩
  simpa only [Pi.neg_apply, le_neg] using lower

/-- Lemma 2.3 with finite ranges in arbitrary ambient coordinate spaces. The function and
the oscillation condition are needed only on the Cartesian product of the actual ranges. -/
theorem bounded_differences {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (Z : ∀ i, Ω → X i) (hZ : ∀ i, Measurable (Z i)) (ind : iIndepFun Z μ)
    (finiteRange : ∀ i, (Set.range (Z i)).Finite)
    (f : (∀ i, Set.range (Z i)) → ℝ) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (change : BoundedChanges f c) (spos : 0 < ∑ i, c i ^ 2) {a : ℝ} (apos : 0 < a) :
    let Y := fun ω => f (fun i => Set.rangeFactorization (Z i) ω)
    μ.real {ω | a ≤ Y ω - ∫ w, Y w ∂μ} ≤ Real.exp (-2*a^2/(∑ i, c i ^ 2)) ∧
    μ.real {ω | Y ω - (∫ w, Y w ∂μ) ≤ -a} ≤ Real.exp (-2*a^2/(∑ i, c i ^ 2)) := by
  classical
  let (i : Fin n) : Fintype (Set.range (Z i)) := (finiteRange i).fintype
  let R (i : Fin n) := Set.rangeFactorization (Z i)
  have independent : iIndepFun R μ := by
    unfold iIndepFun Kernel.iIndepFun
    change Kernel.iIndep (fun i => ((inferInstance : MeasurableSpace (X i)).comap
      (Subtype.val : Set.range (Z i) → X i)).comap (R i)) _ _
    simp only [MeasurableSpace.comap_comp]
    exact ind
  exact finite_alphabet_tails μ R (fun i => (hZ i).rangeFactorization) independent f c hc
    change spos apos

end Overfull.V69.BoundedDifferences
