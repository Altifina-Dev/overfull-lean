import Overfull.V64AfterTransfers
import Overfull.V64BisectionOrder
import Overfull.V64BisectionWalkLengths
import Overfull.V64DegreeRepair
import Overfull.V64SimultaneousMarking

/-! The two good-walk requirements and the four alternating-walk
requirements, for every admissible ordered pair, hold for a single marking. -/

namespace Overfull.V64.Marking

open Finset
open scoped Classical BigOperators

abbrev WalkTest := Bool ⊕ (Bool × Bool)

def testOdd : WalkTest → Bool
  | .inl _ => true
  | .inr (odd, _) => odd

def testK (ℓ : ℕ) (t : WalkTest) := if testOdd t then 2*ℓ+1 else 2*ℓ+2

variable {V : Type} [Fintype V] [DecidableEq V]
noncomputable local instance (priority := 2000) : DecidableEq (Sym2 V) := Classical.decEq _

noncomputable def testPattern (q : Sym2 V → ℕ) (s : ℕ) : WalkTest → ℕ → Sym2 V → Finset Bool
  | .inl child => goodPattern child s q
  | .inr (_, start) => fun i _ => {alternatingMark start i}

def testDensity (a : ℝ) (t : WalkTest) : ℝ := if testOdd t then a else a^2

noncomputable def markingTolerance (a : ℝ) (ℓ : ℕ) : ℝ :=
  min a (a^2) * (1/2:ℝ)^(2*ℓ+4)/16

theorem markingTolerance_pos {a : ℝ} (pos : 0 < a) (ℓ : ℕ) :
    0 < markingTolerance a ℓ := by unfold markingTolerance; positivity

theorem marking_all_tests (H D : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel D.Adj]
    (shape : CoreShape V) (fitH : shape.fits H) (fitD : shape.fits D) (shores : properShores shape)
    {a : ℝ} (apos : 0 < a) (ℓ s : ℕ) (q : Sym2 V → ℕ)
    (correctible : ∀ e ∈ D.edgeSet, 0 < q e ∧ q e < 2*s)
    (many : ∀ x y, shape.admissible x y →
      a*(shape.size:ℝ)^(2*ℓ+2) ≤ (D.finsetWalkLength (2*ℓ+3) x y).card)
    (positive : 0 < shape.size)
    (repetition : ((2*ℓ+5).choose 2 : ℝ) / shape.size < markingTolerance a ℓ)
    (probBudget : 4*shape.size*Real.exp (-2*(degreeTolerance shape.size)^2/shape.size) +
      24*(shape.size:ℝ)^2*Real.exp (-2*(markingTolerance a ℓ)^2*shape.size/(2*ℓ+4:ℕ)^2) < 1) :
    ∃ σ : Sym2 V → Bool,
      (∀ x, |initialDegree (H.incidenceFinset x) q σ -
        (∑ e ∈ H.incidenceFinset x, (q e:ℝ))/2| < degreeTolerance shape.size) ∧
      ∀ (t : WalkTest) (x y : V), correctionEndpoints shape (testOdd t) x y →
        ((1/2:ℝ)^(testK ℓ t+2)*testDensity a t - 2*markingTolerance a ℓ)*(shape.size:ℝ)^(testK ℓ t+1) <
          markedWalkCount D (testK ℓ t+2) x y (testPattern q s t) σ := by
  let m := shape.size
  let η := markingTolerance a ℓ
  have ηpos : 0 < η := markingTolerance_pos apos ℓ
  let R := {r : WalkTest × V × V // correctionEndpoints shape (testOdd r.1) r.2.1 r.2.2}
  have size : Fintype.card R ≤ 24*m^2 := by
    have n := (Overfull.PaletteShape.shore_orders H shape fitH).2
    have base := Fintype.card_subtype_le (fun r : WalkTest × V × V =>
      correctionEndpoints shape (testOdd r.1) r.2.1 r.2.2)
    simp only [WalkTest, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool] at base
    apply base.trans
    change (2+2*2)*(Fintype.card V*Fintype.card V) ≤ 24*m^2
    calc
      _ ≤ (2+2*2)*((2*m)*(2*m)) := by gcongr
      _ = _ := by ring
  have kbound (t : WalkTest) : testK ℓ t+2 ≤ 2*ℓ+4 := by unfold testK; split_ifs <;> omega
  have expBound (r : R) : Real.exp (-2*η^2*m/(testK ℓ r.val.1+2:ℕ)^2) ≤
      Real.exp (-2*η^2*m/(2*ℓ+4:ℕ)^2) := by
    apply Real.exp_le_exp.mpr
    have b : ((testK ℓ r.val.1+2:ℕ):ℝ) ≤ (2*ℓ+4:ℕ) := by exact_mod_cast kbound _
    rw [show -2*η^2*m = -(2*η^2*m) by ring, neg_div, neg_div, neg_le_neg_iff]
    gcongr
  have finiteBudget : Fintype.card V*(2*Real.exp (-2*(degreeTolerance m)^2/m)) +
      (∑ r : R, Real.exp (-2*η^2*m/(testK ℓ r.val.1+2:ℕ)^2)) < 1 := by
    apply lt_of_le_of_lt _ probBudget
    apply add_le_add
    · have h : (Fintype.card V:ℝ) ≤ 2*m := by exact_mod_cast (Overfull.PaletteShape.shore_orders H shape fitH).2
      calc
        _ ≤ (2*m)*(2*Real.exp (-2*(degreeTolerance m)^2/m)) := by gcongr
        _ = _ := by dsimp [m]; ring
    · apply (sum_le_sum (s := univ) (fun r _ => expBound r)).trans
      simp only [sum_const, card_univ, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact_mod_cast size
  obtain ⟨σ, degrees, survivesAll⟩ := choose_marks H D q positive
    (Overfull.PaletteShape.max_degree H shape fitH) (Overfull.PaletteShape.max_degree D shape fitD)
    (fun r : R => testK ℓ r.val.1) (fun r => r.val.2.1) (fun r => r.val.2.2)
    (fun r => testPattern q s r.val.1) (δ := degreeTolerance m) (by unfold degreeTolerance; positivity)
    (fun _ => η) (fun _ => ηpos) finiteBudget
  have lengths := both_walk_lengths D shape fitD shores (2*ℓ+1) a apos positive many
  refine ⟨σ, degrees, fun t x y ok => ?_⟩
  let k := testK ℓ t
  have count : testDensity a t*(m:ℝ)^(k+1) ≤ (D.finsetWalkLength (k+2) x y).card := by
    by_cases h : testOdd t = true
    · simpa [k, testK, testDensity, h] using lengths.1 x y (h ▸ ok)
    · have hf : testOdd t = false := Bool.eq_false_iff.mpr h
      simpa [k, testK, testDensity, hf] using lengths.2 x y (hf ▸ ok)
  have allowed (i : ℕ) (e : Sym2 V) (he : e ∈ D.edgeSet) : (testPattern q s t i e).Nonempty := by
    cases t with
    | inl child => exact goodPattern_nonempty child q i e (correctible e he).1 (correctible e he).2
    | inr signs => rcases signs with ⟨b, f⟩; simp [testPattern]
  have mean := marked_walk_expectation_on_edges D k m positive
    (Overfull.PaletteShape.max_degree D shape fitD) x y (testDensity a t) count _ allowed
  have err : ((k+3).choose 2:ℝ)/m ≤ η := by
    apply le_trans _ repetition.le
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
    exact_mod_cast Nat.choose_le_choose 2 (show k+3 ≤ 2*ℓ+5 by have := kbound t; omega)
  have one : (1/2:ℝ)^(k+2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have loss : (1/2:ℝ)^(k+2)*(((k+3).choose 2:ℝ)/m) ≤ η :=
    (mul_le_mul_of_nonneg_left err (by positivity)).trans (by simpa using mul_le_mul_of_nonneg_right one ηpos.le)
  have good := survivesAll (⟨⟨t,x,y⟩,ok⟩ : R)
  change (𝔼 w, markedWalkCount D (k+2) x y (testPattern q s t) w) - η*(m:ℝ)^(k+1) <
    markedWalkCount D (k+2) x y (testPattern q s t) σ at good
  apply lt_of_le_of_lt _ good
  nlinarith only [mean, mul_le_mul_of_nonneg_right loss (show 0 ≤ (m:ℝ)^(k+1) by positivity)]

end Overfull.V64.Marking
