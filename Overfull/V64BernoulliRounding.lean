import Overfull.V64ColorRounding
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Independent rounding of the remaining fractional color columns. A
finite product distribution gives an exponential-moment bound for every
row, and its sum over the rows yields one simultaneous choice. -/

namespace Overfull.V64.ColorRounding

open Finset
open scoped Classical

variable {I J : Type*} [Fintype I] [Fintype J]

private def bit (b : Bool) : ℝ := if b then 1 else 0

private def atom (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

private noncomputable def mass (p : I → ℝ) (ω : I → Bool) : ℝ := ∏ i, atom (p i) (ω i)

private theorem mass_nonneg (p : I → ℝ) (box : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (ω : I → Bool) :
    0 ≤ mass p ω := by
  apply prod_nonneg
  intro i _
  cases h : ω i <;> simp [atom, (box i).1, (box i).2]

private theorem total_mass (p : I → ℝ) : ∑ ω, mass p ω = 1 := by
  unfold mass
  rw [← Fintype.prod_sum]
  simp [atom]

private theorem one_moment {t p : ℝ} (tSmall : |t| ≤ 1) (lo : 0 ≤ p) (hi : p ≤ 1) :
    p * Real.exp (t*(1-p)) + (1-p) * Real.exp (t*(-p)) ≤ Real.exp (t^2) := by
  have qt : 0 ≤ 1-p := by linarith
  have abs1 : |t*(1-p)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg qt]
    exact (mul_le_mul_of_nonneg_right tSmall qt).trans (by linarith)
  have abs0 : |t*(-p)| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg lo]
    exact (mul_le_mul_of_nonneg_right tSmall lo).trans (by linarith)
  have up1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le abs1)).2
  have up0 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le abs0)).2
  have variance : p*(1-p) ≤ 1 := by nlinarith only [hi, sq_nonneg p]
  nlinarith only [mul_le_mul_of_nonneg_left up1 lo, mul_le_mul_of_nonneg_left up0 qt,
    mul_le_mul_of_nonneg_left variance (sq_nonneg t), Real.add_one_le_exp (t^2)]

private noncomputable def error (p : I → ℝ) (row : I → Bool) (ω : I → Bool) : ℝ :=
  ∑ i, if row i then bit (ω i) - p i else 0

private theorem row_moment (p : I → ℝ) (box : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (row : I → Bool)
    {t : ℝ} (small : |t| ≤ 1) :
    (∑ ω, mass p ω * Real.exp (t * error p row ω)) ≤ Real.exp ((Fintype.card I : ℝ) * t^2) := by
  let localMoment (i : I) (b : Bool) := atom (p i) b *
    Real.exp (t * (if row i then bit b - p i else 0))
  have prodEq (ω : I → Bool) : mass p ω * Real.exp (t * error p row ω) =
      ∏ i, localMoment i (ω i) := by
    simp only [mass, error, mul_sum, Real.exp_sum, localMoment, prod_mul_distrib]
  simp_rw [prodEq]
  rw [← Fintype.prod_sum]
  have bound (i : I) : (∑ b, localMoment i b) ≤ Real.exp (t^2) := by
    cases h : row i
    · simpa [localMoment, atom, h] using Real.one_le_exp (sq_nonneg t)
    · simpa [localMoment, bit, atom, h, add_comm] using one_moment small (box i).1 (box i).2
  calc
    _ ≤ ∏ _i : I, Real.exp (t^2) := by
      apply prod_le_prod₀ _ (fun i _ => bound i)
      intro i _
      apply sum_nonneg
      intro b _
      apply mul_nonneg _ (Real.exp_pos _).le
      cases b <;> simp [atom, (box i).1, (box i).2]
    _ = _ := by simp [← Real.exp_nat_mul]

/-- Simultaneous rounding of arbitrary Boolean incidence rows. Only the
number of trials `I`, the number of rows `J`, and the numerical budget occur
in the concentration condition. -/
theorem simultaneous_rounding (p : I → ℝ) (box : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (row : J → I → Bool) {t D : ℝ} (tp : 0 < t) (ts : t ≤ 1)
    (budget : 2 * Fintype.card J * Real.exp ((Fintype.card I : ℝ) * t^2) < Real.exp (t*D)) :
    ∃ ω : I → Bool, ∀ j, |∑ i, if row j i then (if ω i then (1:ℝ) else 0) - p i else 0| < D := by
  let cost (ω : I → Bool) (j : J) :=
    Real.exp (t * error p (row j) ω) + Real.exp (-t * error p (row j) ω)
  let loss (ω : I → Bool) := ∑ j, cost ω j
  have bound (j : J) : (∑ ω, mass p ω * cost ω j) ≤ 2 * Real.exp ((Fintype.card I : ℝ)*t^2) := by
    have a := row_moment p box (row j) (show |t| ≤ 1 by simpa [abs_of_pos tp] using ts)
    have b := row_moment p box (row j) (show |-t| ≤ 1 by simpa [abs_of_pos tp] using ts)
    simp only [cost, mul_add, sum_add_distrib]
    rw [neg_sq] at b
    linarith
  have avg : (∑ ω, mass p ω * loss ω) < Real.exp (t*D) := by
    simp only [loss, mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _j : J, 2 * Real.exp ((Fintype.card I : ℝ)*t^2) := sum_le_sum fun j _ => bound j
      _ = 2 * Fintype.card J * Real.exp ((Fintype.card I : ℝ)*t^2) := by simp; ring
      _ < _ := budget
  have good : ∃ ω, loss ω < Real.exp (t*D) := by
    by_contra! h
    have ge := sum_le_sum (s := univ) (fun ω _ => mul_le_mul_of_nonneg_left (h ω) (mass_nonneg p box ω))
    rw [← sum_mul, total_mass, one_mul] at ge
    exact avg.not_ge ge
  obtain ⟨ω, hω⟩ := good
  refine ⟨ω, fun j => ?_⟩
  have one := (single_le_sum (s := univ) (f := cost ω)
    (fun j _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (mem_univ j)).trans_lt hω
  have up := Real.exp_lt_exp.mp ((le_add_of_nonneg_right (Real.exp_pos _).le).trans_lt one)
  have lo := Real.exp_lt_exp.mp ((le_add_of_nonneg_left (Real.exp_pos _).le).trans_lt one)
  change |error p (row j) ω| < D
  rw [abs_lt]
  constructor
  · have l : t * (-error p (row j) ω) < t * D := by linarith
    linarith [(lt_of_mul_lt_mul_left l tp.le)]
  · exact lt_of_mul_lt_mul_left up tp.le

private theorem numeric_budget {m k j : ℕ} (hm : 10^21 < m) (hk : k ≤ 2*m+1) (hj : j ≤ 2*m+1) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      2 * j * Real.exp ((k : ℝ)*t^2) < Real.exp (t*(m : ℝ)^(2/3:ℝ)) := by
  let u := (m : ℝ) ^ (1 / 3 : ℝ)
  have up : 0 < u := by dsimp [u]; positivity
  have cube : u ^ 3 = m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    norm_num
  have square : u ^ 2 = (m : ℝ) ^ (2/3:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    norm_num
  have huge : 10^7 < u := by
    by_contra! h
    have cmp := pow_le_pow_left₀ up.le h 3
    rw [cube] at cmp
    have lower : (10:ℝ)^21 < m := by exact_mod_cast hm
    norm_num at cmp lower
    linarith
  have mpos : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have kcap : (k : ℝ) ≤ 3*u^3 := by
    rw [cube]
    have c : (k : ℝ) ≤ 2*m+1 := by exact_mod_cast hk
    linarith
  have jcap : (j : ℝ) ≤ 3*u^3 := by
    rw [cube]
    have c : (j : ℝ) ≤ 2*m+1 := by exact_mod_cast hj
    linarith
  let t := 1/(8*u)
  have tp : 0 < t := by dsimp [t]; positivity
  have ts : t ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 8*u)).mpr
    linarith
  refine ⟨t, tp, ts, ?_⟩
  have exponent : (k : ℝ)*t^2 + u/16 ≤ t*u^2 := by
    calc
      _ ≤ 3*u^3*t^2 + u/16 := by gcongr
      _ ≤ t*u^2 := by dsimp [t]; field_simp; nlinarith
  have polynomial : 2*j < Real.exp (u/16) := by
    have series := Real.pow_div_factorial_le_exp (u/16) (show 0 ≤ u/16 by positivity) 4
    norm_num at series
    have strict := mul_lt_mul_of_pos_right huge (show 0 < u^3 by positivity)
    nlinarith only [jcap, series, strict, pow_pos up 3]
  rw [← square]
  calc
    _ < Real.exp (u/16) * Real.exp ((k : ℝ)*t^2) :=
      mul_lt_mul_of_pos_right polynomial (Real.exp_pos _)
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

/-- Every Boolean incidence matrix with at most `2*m+1` rows admits a split
of its columns that approximates half of *each row* to within `m^(2/3)`,
with no bound on the number of columns. -/
theorem split_incidence_rows (row : J → I → Bool) {m : ℕ} (hm : 10^21 < m)
    (rows : Fintype.card J ≤ 2*m+1) :
    ∃ ω : I → Bool, ∀ j,
      |∑ i, if row j i then (if ω i then (1:ℝ) else 0) - 1/2 else 0| < (m:ℝ)^(2/3:ℝ) := by
  let v (i : I) (j : J) : ℝ := if row j i then 1 else 0
  obtain ⟨y, box, total, few⟩ := sparsify v (fun _ => 1/2) (fun _ => by norm_num)
  let F := fractional y
  have kcap : Fintype.card F ≤ 2*m+1 := by
    rw [Fintype.card_coe]
    exact few.trans rows
  obtain ⟨t, tp, ts, ok⟩ := numeric_budget hm kcap rows
  obtain ⟨pick, discrepancy⟩ := simultaneous_rounding (fun i : F => y i.val) (fun i => box i.val)
    (fun j i => row j i.val) tp ts ok
  let ω (i : I) := if hi : i ∈ F then pick ⟨i,hi⟩ else decide (y i = 1)
  have fixed (i : I) (hi : i ∉ F) : bit (ω i) = y i := by
    have integral : y i = 0 ∨ y i = 1 := by
      have h : ¬(0 < y i ∧ y i < 1) := by simpa [F, fractional] using hi
      rcases box i with ⟨lo,up⟩
      by_cases zero : y i = 0
      · exact Or.inl zero
      · exact Or.inr (by by_contra x; exact h ⟨lt_of_le_of_ne lo (Ne.symm zero), lt_of_le_of_ne up x⟩)
    rcases integral with eq | eq <;> simp [bit, ω, hi, eq]
  have split (j : J) (p q : I → ℝ) :
      (∑ i, if row j i then p i - q i else 0) =
        (∑ i, if row j i then p i else 0) - ∑ i, if row j i then q i else 0 := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    cases row j i <;> simp
  refine ⟨ω, fun j => ?_⟩
  have halves : (∑ i, if row j i then y i else 0) = ∑ i, if row j i then (1/2:ℝ) else 0 := by
    have eq := congrFun total j
    simpa [Finset.sum_apply, Pi.smul_apply, v, mul_ite] using eq
  have reduce : (∑ i, if row j i then bit (ω i) - y i else 0) =
      ∑ i : F, if row j i.val then bit (pick i) - y i.val else 0 := by
    calc
      _ = ∑ i ∈ F, (if row j i then bit (ω i) - y i else 0) :=
        (sum_subset (subset_univ F) fun i _ hi => by rw [fixed i hi]; simp).symm
      _ = _ := by rw [← sum_coe_sort F]; simp [ω]
  change |∑ i, if row j i then bit (ω i) - (1/2:ℝ) else 0| < _
  rw [split, ← halves, ← split, reduce]
  exact discrepancy j

/-- In both children, the color count and each palette size are within
`m^(2/3)` of half their old values. Their difference gives the
`2*m^(2/3)` error in each omission count in Lemma 6.5(3). -/
theorem split_palettes (P : J → Finset I) {m : ℕ} (hm : 10^21 < m)
    (order : Fintype.card J ≤ 2*m) :
    ∃ C : Finset I, ∀ B ∈ ({C, Cᶜ} : Finset (Finset I)),
      |(B.card : ℝ) - Fintype.card I / 2| < (m:ℝ)^(2/3:ℝ) ∧
      ∀ v, |((B ∩ P v).card : ℝ) - (P v).card / 2| < (m:ℝ)^(2/3:ℝ) ∧
        |((B \ P v).card : ℝ) - (Fintype.card I - (P v).card : ℕ) / 2| < 2*(m:ℝ)^(2/3:ℝ) := by
  let R : Option J → Finset I
    | none => univ
    | some j => P j
  obtain ⟨pick, good⟩ := split_incidence_rows
    (fun j i => decide (i ∈ R j)) hm (by simp; omega)
  let C := univ.filter fun i => pick i = true
  have size (j : Option J) :
      |((C ∩ R j).card : ℝ) - (R j).card / 2| < (m:ℝ)^(2/3:ℝ) := by
    have estimate := good j
    simp only [decide_eq_true_eq] at estimate
    rw [← sum_filter] at estimate
    have filterR : univ.filter (fun i => i ∈ R j) = R j := by ext; simp
    have interR : (R j).filter (fun i => pick i = true) = C ∩ R j := by ext; simp [C, and_comm]
    rw [filterR, sum_sub_distrib, ← natCast_card_filter, interR] at estimate
    simpa [div_eq_mul_inv] using estimate
  have both (B : Finset I) (hB : B ∈ ({C, Cᶜ} : Finset (Finset I))) (j : Option J) :
      |((B ∩ R j).card : ℝ) - (R j).card / 2| < (m:ℝ)^(2/3:ℝ) := by
    rcases mem_insert.mp hB with rfl | other
    · exact size j
    · obtain rfl := mem_singleton.mp other
      have complement : Cᶜ ∩ R j = R j \ C := by ext; simp [and_comm]
      have balance := card_sdiff_add_card_inter (R j) C
      rw [inter_comm (R j) C] at balance
      have balance' : ((R j \ C).card : ℝ) + (C ∩ R j).card = (R j).card := by exact_mod_cast balance
      rw [complement, show ((R j \ C).card : ℝ) - (R j).card / 2 =
        -(((C ∩ R j).card : ℝ) - (R j).card / 2) by linarith, abs_neg]
      exact size j
  refine ⟨C, fun B hB => ?_⟩
  have cols : |(B.card : ℝ) - Fintype.card I / 2| < (m:ℝ)^(2/3:ℝ) := by
    simpa [R] using both B hB none
  refine ⟨cols, fun v => ⟨both B hB (some v), ?_⟩⟩
  have rows := abs_lt.mp (both B hB (some v))
  change -((m:ℝ)^(2/3:ℝ)) < ((B ∩ P v).card : ℝ) - (P v).card / 2 ∧
    ((B ∩ P v).card : ℝ) - (P v).card / 2 < (m:ℝ)^(2/3:ℝ) at rows
  have all := abs_lt.mp cols
  have part : ((B \ P v).card : ℝ) + (B ∩ P v).card = B.card := by
    exact_mod_cast card_sdiff_add_card_inter B (P v)
  rw [Nat.cast_sub (card_le_univ (P v)), abs_lt]
  constructor <;> linarith

end Overfull.V64.ColorRounding
