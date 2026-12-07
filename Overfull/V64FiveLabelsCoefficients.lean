import Overfull.V64FiveLabelsBasis

/-! The step "The simple remainder" in the proof of Lemma 4.3 (lines 1972–1996
of the TeX), for the ten class multiplicities in pentagon order. The
multiplicities are written as `∑ a_i 1_{C_i}` by the basis property of
`Overfull.V64FiveLabelsBasis`. The slack of the edge cut at `A_i` for the red part
at `i` is `4 a_i`, the multiplicities are the pair sums `a_i + a_j`, and the
coefficients are all integers or all half-integers. The coefficients are
written here as `a_i = n_i + ε/2` with natural numbers `n_i` and `ε ≤ 1`. -/

namespace Overfull.V64.FiveLabels

open Finset
open RepairFive
open CircuitReduction (removed)
open private linear_slack linear_mass coeff bit from Overfull.CircuitReduction

/-- The slack of the edge cut at the red neighbor pair `A_i` for the red part
at `i` (lines 1973–1974). -/
def cycleSlack (w : Edge → ℕ) (i : Label) : ℤ := cutSlack w (neighbors i true) i true

/-- Lines 1975–1978. All four edges of `C_i` cross the edge cut at `A_i` and
none is incident with `i`, so its slack is four. For `j ≠ i` the cycle `C_j`
crosses twice, with one crossing edge in the tested part, so its slack is
zero. -/
theorem cycleSlack_removed : ∀ i j : Label,
    cycleSlack (removed j) i = if j = i then 4 else 0 := by decide

private theorem sign_bit : ∀ (i : Label) (e : Edge),
    degreeSign i e = bit (part i true e) - bit (part i false e) := by decide

/-- Multiplicities with equal red and blue degrees satisfy the five degree
equations. -/
theorem balanced_cast (w : Edge → ℕ)
    (balanced : ∀ i, mass w (part i true) = mass w (part i false)) (i : Label) :
    ∑ e, (degreeSign i e : ℚ) * (w e : ℚ) = 0 := by
  have h : (mass w (part i true) : ℤ) = mass w (part i false) := by
    exact_mod_cast balanced i
  rw [linear_mass, linear_mass] at h
  have z : ∑ e, degreeSign i e * (w e : ℤ) = 0 := by
    have term : ∀ e : Edge, degreeSign i e * (w e : ℤ) =
        (w e : ℤ) * bit (part i true e) - (w e : ℤ) * bit (part i false e) := by
      intro e
      rw [sign_bit]
      ring
    simp only [term, sum_sub_distrib]
    exact sub_eq_zero.mpr h
  exact_mod_cast z

/-- Lines 1975–1980. "Since slack is linear in the edge weights, the slack of
this edge cut for the red part at `i` is `4 a_i`." -/
theorem cycleSlack_combination (w : Edge → ℕ) (a : Label → ℚ)
    (rep : ∀ e, (w e : ℚ) = ∑ j, a j * cycleVec j e) (i : Label) :
    (cycleSlack w i : ℚ) = 4 * a i := by
  have unit (j : Label) :
      ∑ e, cycleVec j e * ((coeff (neighbors i true) i true e : ℤ) : ℚ) =
        if j = i then 4 else 0 := by
    have t := cycleSlack_removed i j
    unfold cycleSlack at t
    rw [linear_slack] at t
    have cast : ∀ e : Edge, cycleVec j e = ((removed j e : ℕ) : ℚ) := by
      intro e
      unfold cycleVec removed
      split_ifs <;> simp
    simp only [cast]
    exact_mod_cast t
  unfold cycleSlack
  rw [linear_slack]
  push_cast
  calc ∑ e, (w e : ℚ) * ((coeff (neighbors i true) i true e : ℤ) : ℚ)
      = ∑ e, ∑ j, a j * (cycleVec j e * ((coeff (neighbors i true) i true e : ℤ) : ℚ)) := by
        apply sum_congr rfl
        intro e _
        rw [rep, sum_mul]
        apply sum_congr rfl
        intro j _
        ring
    _ = ∑ j, a j * ∑ e, cycleVec j e * ((coeff (neighbors i true) i true e : ℤ) : ℚ) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [mul_sum]
    _ = 4 * a i := by
        rw [sum_eq_single i (fun j _ ne => by rw [unit, ite_eq_right ne, mul_zero])
          (fun h => (h (mem_univ i)).elim), unit, ite_eq_left rfl]
        ring

/-- Lines 1972–1982. For multiplicities with equal red and blue degrees,
four times the multiplicity of a class is the sum of the slacks `4 a_i` and
`4 a_j` of the two four-cycles through it: the multiplicities are the pair
sums `a_i + a_j`. -/
theorem four_mul_weight (w : Edge → ℕ)
    (balanced : ∀ i, mass w (part i true) = mass w (part i false)) (e0 : Edge) :
    4 * (w e0 : ℤ) = cycleSlack w (cycA e0) + cycleSlack w (cycB e0) := by
  obtain ⟨a, ha⟩ := cycle_basis (fun e => (w e : ℚ)) (balanced_cast w balanced)
  have rep : ∀ e, (w e : ℚ) = ∑ j, a j * cycleVec j e := ha
  have sA := cycleSlack_combination w a rep (cycA e0)
  have sB := cycleSlack_combination w a rep (cycB e0)
  have val := rep e0
  rw [sum_cycleVec] at val
  have q : ((4 * (w e0 : ℤ) : ℤ) : ℚ) =
      ((cycleSlack w (cycA e0) + cycleSlack w (cycB e0) : ℤ) : ℚ) := by
    push_cast
    rw [sA, sB, val]
    ring
  exact_mod_cast q

/-- Lines 1981–1996. If the multiplicities have equal red and blue degrees
and the slacks `4 a_i` are nonnegative, the coefficients are
`a_i = n_i + ε/2` with natural numbers `n_i = ⌊a_i⌋` and a common
`ε ∈ {0,1}`: every multiplicity is `n_i + n_j + ε` for the two four-cycles
`C_i`, `C_j` through the class. The pair sums are integers, so all `a_i`
have the same fractional part, which is zero or one half. -/
theorem pair_sums (w : Edge → ℕ)
    (balanced : ∀ i, mass w (part i true) = mass w (part i false))
    (nonneg : ∀ i, 0 ≤ cycleSlack w i) :
    ∃ (n : Label → ℕ) (ε : ℕ), ε ≤ 1 ∧ ∀ e, w e = n (cycA e) + n (cycB e) + ε := by
  obtain ⟨b, hb⟩ : ∃ b : Label → ℤ, b = cycleSlack w := ⟨_, rfl⟩
  have rep : ∀ e, 4 * (w e : ℤ) = b (cycA e) + b (cycB e) := by
    intro e; rw [hb]; exact four_mul_weight w balanced e
  have pos : ∀ i, 0 ≤ b i := by intro i; rw [hb]; exact nonneg i
  have pair : ∀ i j, i ≠ j → (b i + b j) % 4 = 0 := by
    intro i j ne
    obtain ⟨e, h | h⟩ := shared_edge i j ne
    · have := rep e; rw [h.1, h.2] at this; omega
    · have := rep e; rw [h.1, h.2] at this; omega
  have h01 := pair 0 1 (by decide)
  have h02 := pair 0 2 (by decide)
  have h12 := pair 1 2 (by decide)
  have all : ∀ i, b i % 4 = b 0 % 4 := by
    intro i
    by_cases h : i = 0
    · rw [h]
    · have := pair 0 i (Ne.symm h); omega
  refine ⟨fun i => (b i / 4).toNat, (b 0 % 4 / 2).toNat, by omega, ?_⟩
  intro e
  show w e = (b (cycA e) / 4).toNat + (b (cycB e) / 4).toNat + (b 0 % 4 / 2).toNat
  have he := rep e
  have ha := all (cycA e)
  have hc := all (cycB e)
  have na := pos (cycA e)
  have nb := pos (cycB e)
  omega

end Overfull.V64.FiveLabels
