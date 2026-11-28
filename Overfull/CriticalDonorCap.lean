import Overfull.CriticalDegreeInputs

/-! For an asymptotic estimate, the bound on the number of low-degree
vertices near a donor can be any fixed function of the degree cutoff. -/
namespace Overfull.CriticalDischarging
open SimpleGraph Finset

def BoundedLowDegrees : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ cap N : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ G.maxDegree → Critical G → ∀ x, G.degree x < k →
      G.maxDegree-k ≤ (donors G k cap x).card

theorem bounded_of_quadratic (low : LowDegrees) : BoundedLowDegrees := by
  intro k hk
  obtain ⟨N,hN⟩ := low k hk
  exact ⟨2*k^2,N,hN⟩

theorem caoChen_of_bounded_donors (middle : MiddleDegrees) (low : BoundedLowDegrees) :
    GeneralAssembly.CaoChen := by
  intro ε ep e1
  obtain ⟨k,N,kh,mh⟩ := middle (ε/2) (by positivity) (by linarith)
  obtain ⟨c,M,lh⟩ := low k kh
  obtain ⟨T,hT⟩ := exists_nat_gt ((2*((c+k:ℕ):ℝ)+2)/ε)
  refine ⟨max (max (max N M) T) 1,by omega,?_⟩
  intro V _ G _ large index minimal
  classical
  have num : 2*((c+k:ℕ):ℝ)+2 < (G.maxDegree:ℝ)*ε :=
    (div_lt_iff₀ ep).mp (hT.trans_le (by exact_mod_cast (show T≤G.maxDegree by omega)))
  push_cast at num
  have kr : (k:ℝ)≤G.maxDegree := by
    nlinarith [mul_le_mul_of_nonneg_left e1.le (Nat.cast_nonneg G.maxDegree),Nat.cast_nonneg (α:=ℝ) c]
  have crit : Critical G := ⟨index,minimal⟩
  let q := (1-ε/2)*G.maxDegree
  have high (v) (hv : k≤G.degree v) : q≤firstCharge G q v := by
    rcases lt_or_ge (G.degree v:ℝ) q with h | h
    · exact mh V G (by omega) crit v hv h
    · simpa [min_eq_right h] using charge_ge_min G q v
  have avg := average_from_donors G k c (q:=q) (target:=(1-ε)*G.maxDegree)
    (mul_nonneg (by linarith) (Nat.cast_nonneg _))
    (by dsimp [q]; linarith [Nat.cast_nonneg (α:=ℝ) k]) high (by
      intro x hx
      have z := lh V G (by omega) crit x hx
      have zz : ((G.maxDegree-k:ℕ):ℝ)≤(donors G k c x).card := by exact_mod_cast z
      rw [Nat.cast_sub (by exact_mod_cast kr)] at zz
      linarith [Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) k,mul_comm (G.maxDegree:ℝ) ε])
  convert avg using 1; ring

end Overfull.CriticalDischarging
