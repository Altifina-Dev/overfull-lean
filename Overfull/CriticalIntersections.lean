import Overfull.CriticalDegreeInputs

/-! A double-counting argument for the large-intersection step in the first
Cao–Chen paper. Iterating over individual colours gives a threshold without
binomial coefficients. -/
namespace Overfull.CriticalDischarging
open Finset

variable {I C : Type*} [Fintype C] [DecidableEq C]

/-- If each row of a family contains at least m+t entries out of at most
B*m columns, more than h*B^t rows force t common entries in more than h rows. -/
theorem common_colours (B m h t : ℕ) (size : Fintype.card C ≤ B*m)
    (mp : 0<m) (s : Finset I) (A : I → Finset C)
    (many : h*B^t < s.card) (dense : ∀ i∈s, m+t ≤ (A i).card) :
    ∃ z : Finset I, z ⊆ s ∧ h < z.card ∧
      ∃ u : Finset C, u.card = t ∧ ∀ i∈z, u ⊆ A i := by
  classical
  induction t generalizing s A with
  | zero =>
    exact ⟨s,Subset.rfl,by simpa using many,∅,rfl,fun _ _ => empty_subset _⟩
  | succ t ih =>
    let rows (c:C) := s.filter fun i => c∈A i
    have dbl : ∑ c, (rows c).card = ∑ i∈s, (A i).card := by
      simp only [rows, card_filter]
      rw [sum_comm]
      simp
    obtain ⟨c,hc⟩ : ∃ c, h*B^t < (rows c).card := by
      by_contra! contra
      have upper : ∑ c, (rows c).card ≤ (h*B^t)*(B*m) := calc
        _ ≤ ∑ _ : C, h*B^t := sum_le_sum (fun c _ => contra c)
        _ = (h*B^t)*Fintype.card C := by simp [mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ size
      have lower : s.card*m ≤ ∑ i∈s, (A i).card := calc
        _ = ∑ _i∈s,m := by simp
        _ ≤ _ := sum_le_sum (fun i hi => (Nat.le_add_right _ _).trans (dense i hi))
      have lt := Nat.mul_lt_mul_of_pos_right many mp
      rw [pow_succ] at lt
      rw [dbl] at upper
      nlinarith only [lt,lower,upper]
    obtain ⟨z,zr,hz,u,hu,hsub⟩ := ih (rows c) (fun i => (A i).erase c) hc (by
      intro i hi
      have mem := mem_filter.mp hi
      rw [card_erase_of_mem mem.2]
      have large := dense i mem.1
      omega)
    have ne : z.Nonempty := card_pos.mp (Nat.zero_lt_of_lt hz)
    obtain ⟨i,hi⟩ := ne
    have fresh : c∉u := fun hc => (notMem_erase c (A i)) (hsub i hi hc)
    refine ⟨z,zr.trans (filter_subset ..),hz,insert c u,by simp [fresh,hu],?_⟩
    intro j hj
    exact insert_subset (mem_filter.mp (zr hj)).2 ((hsub j hj).trans (erase_subset ..))

/-- For fixed density, number of rows, and number of shared colours, both
thresholds can be chosen before the palette or its family of rows. -/
theorem common_colours_at_density {r : ℝ} (rp : 0<r) (h t : ℕ) :
    ∃ N K : ℕ, ∀ {J E : Type} [Fintype E] [DecidableEq E]
      (s : Finset J) (A : J → Finset E), N≤Fintype.card E → K<s.card →
      (∀ i∈s, r*Fintype.card E ≤ (A i).card) →
      ∃ z : Finset J, z⊆s ∧ h<z.card ∧ ∃ u : Finset E, u.card=t ∧ ∀ i∈z, u⊆A i := by
  obtain ⟨B,big⟩ := exists_nat_gt (2/r)
  obtain ⟨N,large⟩ := exists_nat_gt ((2*(t+2:ℕ):ℝ)/r)
  refine ⟨N,h*B^t,?_⟩
  intro J E _ _ s A n rows full
  let d : ℝ := Fintype.card E
  have br := (div_lt_iff₀ rp).mp big
  have bpos : (0:ℝ)<B := lt_trans (by positivity) big
  have nr : (N:ℝ) ≤ d := by dsimp [d]; exact_mod_cast n
  have cut := (div_lt_iff₀ rp).mp (large.trans_le nr)
  push_cast at cut
  have dp : 0<d := by by_contra! no; nlinarith [mul_nonpos_of_nonpos_of_nonneg no rp.le, Nat.cast_nonneg (α:=ℝ) t]
  let m := ⌈d/B⌉₊
  have up : d/B ≤ m := Nat.le_ceil _
  have lo : (m:ℝ) < d/B+1 := Nat.ceil_lt_add_one (by positivity)
  have md : (0:ℝ)<m := (div_pos dp bpos).trans_le up
  have fits : Fintype.card E ≤ B*m := by
    have sm := (div_le_iff₀ bpos).mp up
    dsimp [d] at sm
    exact_mod_cast (sm.trans_eq (mul_comm ..))
  apply common_colours B m h t fits (by exact_mod_cast md) s A rows
  intro i hi
  have half : d/B ≤ r*d/2 := by
    apply (div_le_iff₀ bpos).mpr
    nlinarith [mul_le_mul_of_nonneg_right br.le dp.le]
  have est : (m:ℝ)+t ≤ (A i).card := by linarith [full i hi]
  exact_mod_cast est

end Overfull.CriticalDischarging
