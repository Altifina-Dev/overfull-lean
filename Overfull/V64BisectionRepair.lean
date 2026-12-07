import Overfull.V64BisectionMarks
import Overfull.V64BisectionRequests

/-! Applying the simultaneous marking to the actual paired requests,
and preserving enough good walks in both children after degree repair. -/

namespace Overfull.V64.Marking

open Finset
open scoped Classical

theorem test_density_budget {a : ℝ} (pos : 0 < a) (ℓ : ℕ) (t : WalkTest) :
    16*markingTolerance a ℓ ≤ (1/2:ℝ)^(testK ℓ t+2)*testDensity a t := by
  have p : (1/2:ℝ)^(2*ℓ+4) ≤ (1/2:ℝ)^(testK ℓ t+2) := by
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    unfold testK
    split_ifs <;> omega
  have d : min a (a^2) ≤ testDensity a t := by
    unfold testDensity
    split_ifs <;> first | exact min_le_left .. | exact min_le_right ..
  calc
    _ = (1/2:ℝ)^(2*ℓ+4)*min a (a^2) := by unfold markingTolerance; ring
    _ ≤ _ := mul_le_mul p d (le_min pos.le (sq_nonneg _)) (by positivity)

variable {V : Type} [Fintype V] [DecidableEq V]

theorem repair_and_retain (D : SimpleGraph V) [DecidableRel D.Adj] (S : CoreShape V)
    (fits : S.fits D) (ℓ s : ℕ) (q : Sym2 V → ℕ) (qpos : ∀ e ∈ D.edgeSet, 0 < q e)
    (σ : Sym2 V → Bool) (g : V → ℤ) (n : ℕ) (E : (Fin n ⊕ Fin n) ≃ Ticket g)
    (compat : ∀ i, let u := (E (.inl i)).1
                   let v := (E (.inr i)).1
                   correctionEndpoints S (decide (requestMark g u = requestMark g v)) u v)
    (h τ : ℕ) (hm : 0 < S.size) (τpos : 0 < τ) (req : ∀ x, (g x).natAbs ≤ h)
    {a : ℝ} (apos : 0 < a)
    (cost : ∀ n ≤ S.size*h, ((2*ℓ+4)*((τ+h)*(2*ℓ+4)) +
      (2*ℓ+4)*(n*(2*ℓ+5)/τ):ℕ) < markingTolerance a ℓ*(S.size:ℝ))
    (marked : ∀ t x y, correctionEndpoints S (testOdd t) x y →
      ((1/2:ℝ)^(testK ℓ t+2)*testDensity a t - 2*markingTolerance a ℓ)*(S.size:ℝ)^(testK ℓ t+1) <
        markedWalkCount D (testK ℓ t+2) x y (testPattern q s t) σ) :
    ∃ U : Finset (Sym2 V), (U : Set (Sym2 V)) ⊆ D.edgeSet ∧
      (∀ x, ∑ e ∈ U, transferAt q σ x e = g x) ∧
      ∀ child x y, correctionEndpoints S true x y →
        a*(1/2:ℝ)^(2*ℓ+4)*(S.size:ℝ)^(2*ℓ+2) ≤ ((goodWalks D (fun e =>
          goodCount s (groupCount child (q e) (σ e) (decide (e ∈ U)))) (2*ℓ+3) x y).card : ℝ) := by
  let m := S.size
  let η := markingTolerance a ℓ
  let J := 2*ℓ+4
  have ηpos : 0 < η := markingTolerance_pos apos ℓ
  have order := (Overfull.PaletteShape.shore_orders D S fits).2
  have ncap : n ≤ m*h := pair_count_bound E order req
  have many (i : Fin n) :
      let u := (E (.inl i)).1
      let v := (E (.inr i)).1
      let k := correctionK ℓ (requestMark g u) (requestMark g v)
      (k+2)*((τ+h)*J)*m^k + (k+1)*(n*(2*ℓ+5)/τ)*m^k <
        (alternatingPool D σ (k+2) u v (requestMark g u)).card := by
    let u := (E (.inl i)).1
    let v := (E (.inr i)).1
    let b := requestMark g u
    let o := decide (b = requestMark g v)
    let t : WalkTest := .inr (o,b)
    let k := correctionK ℓ b (requestMark g v)
    have eq : testK ℓ t = k := by simp [k, t, testK, testOdd, correctionK, o]
    have len : 3 ≤ k+2 ∧ k+2 ≤ J := by unfold k correctionK J; split_ifs <;> omega
    have found := marked t u v (compat i)
    have slack := test_density_budget apos ℓ t
    rw [eq] at found slack
    change _ < markedWalkCount D (k+2) u v (fun j _ => {alternatingMark b j}) σ at found
    rw [← alternatingPool_count D σ (k+2) len.1] at found
    have low : η ≤ (1/2:ℝ)^(k+2)*testDensity a t - 2*η := by dsimp [η] at *; linarith
    have lower : η*(m:ℝ)^(k+1) < (alternatingPool D σ (k+2) u v b).card :=
      (mul_le_mul_of_nonneg_right low (by positivity)).trans_lt found
    have compare : (k+2)*((τ+h)*J) + (k+1)*(n*(2*ℓ+5)/τ) ≤ J*((τ+h)*J) + J*(n*(2*ℓ+5)/τ) := by
      gcongr <;> omega
    have small : (((k+2)*((τ+h)*J)+(k+1)*(n*(2*ℓ+5)/τ):ℕ):ℝ) < η*m :=
      (show (_:ℝ) ≤ _ by exact_mod_cast compare).trans_lt (cost n ncap)
    have room := mul_lt_mul_of_pos_right small (show 0 < (m:ℝ)^k by positivity)
    rw [pow_succ] at lower
    push_cast at room
    change (k+2)*((τ+h)*J)*m^k + (k+1)*(n*(2*ℓ+5)/τ)*m^k < _
    exact_mod_cast (show (((k+2)*((τ+h)*J)*m^k + (k+1)*(n*(2*ℓ+5)/τ)*m^k:ℕ):ℝ) <
      ((alternatingPool D σ (k+2) u v b).card:ℝ) by
      push_cast
      nlinarith only [room,lower])
  obtain ⟨U, inside, degree, delta⟩ := repair_paired_degrees D g n E q qpos σ m ℓ h τ
    (Overfull.PaletteShape.max_degree D S fits) τpos req many
  refine ⟨U, inside, delta, fun child x y eligible => ?_⟩
  let k := 2*ℓ+1
  let Q (e : Sym2 V) := goodCount s (groupCount child (q e) (σ e) (decide (e ∈ U)))
  let P (e : Sym2 V) := goodCount s (groupCount child (q e) (σ e) false)
  let t : WalkTest := .inl child
  have before := marked t x y eligible
  change ((1/2:ℝ)^(k+2)*a - 2*η)*(m:ℝ)^(k+1) <
    markedWalkCount D (k+2) x y (goodPattern child s q) σ at before
  rw [← initial_good_walks D child s q σ (k+2) (by dsimp [k]; omega)] at before
  have cap := (cost 0 (Nat.zero_le _))
  simp only [Nat.zero_mul, Nat.zero_div, Nat.mul_zero, Nat.add_zero] at cap
  have damage : (((k+2)*((τ+h)*J):ℕ):ℝ) < η*m :=
    (show (((k+2)*((τ+h)*J):ℕ):ℝ) ≤ (J*((τ+h)*J):ℕ) by
      exact_mod_cast Nat.mul_le_mul_right _ (show k+2 ≤ J by dsimp [k,J]; omega)).trans_lt cap
  have loss : ((goodWalks D P (k+2) x y).card:ℝ) ≤
      (goodWalks D Q (k+2) x y).card + (((k+2)*((τ+h)*J):ℕ):ℝ)*(m:ℝ)^k := by
    exact_mod_cast retained_good_walks D m (Overfull.PaletteShape.max_degree D S fits)
      child s q σ U ((τ+h)*J) degree k x y
  change _ < ((goodWalks D P (k+2) x y).card:ℝ) at before
  have slack := test_density_budget apos ℓ t
  change 16*η ≤ (1/2:ℝ)^(k+2)*a at slack
  have half : (1/2:ℝ)^(2*ℓ+4) = (1/2:ℝ)^(k+2)/2 := by rw [show 2*ℓ+4=(k+2)+1 by rfl, pow_succ]; ring
  rw [half]
  change _ ≤ ((goodWalks D Q (k+2) x y).card:ℝ)
  have dloss := mul_le_mul_of_nonneg_right damage.le (show 0 ≤ (m:ℝ)^k by positivity)
  have gain := mul_le_mul_of_nonneg_right slack (show 0 ≤ (m:ℝ)^(k+1) by positivity)
  change a*((1/2:ℝ)^(k+2)/2)*(m:ℝ)^(k+1) ≤ _
  rw [pow_succ (m:ℝ) k] at gain before ⊢
  nlinarith only [dloss, gain, before, loss, mul_nonneg ηpos.le (show 0 ≤ (m:ℝ)^(k+1) by positivity)]

end Overfull.V64.Marking
