import Overfull.CriticalDischarging

/-! The last step of Cao and Chen's proof. The two local estimates have
different quantifiers: the cutoff in the first one depends on the requested
accuracy, whereas the neighbourhood estimate holds at every fixed cutoff. -/
namespace Overfull.CriticalDischarging
open SimpleGraph Finset

def Critical {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.lineGraph.chromaticNumber = (G.maxDegree : ℕ∞) + 1 ∧
    ∀ J : G.Subgraph, J < ⊤ → J.coe.lineGraph.Colorable G.maxDegree

theorem charge_ge_min {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℝ) (v : V) :
    min (G.degree v : ℝ) q ≤ firstCharge G q v := by
  classical
  have bound : (∑ u, firstPayment G q v u) ≤ max ((G.degree v:ℝ)-q) 0 := by
    rw [show (∑ u, firstPayment G q v u) =
        ∑ _ ∈ lowerNeighbors G q v, max ((G.degree v:ℝ)-q) 0/(lowerNeighbors G q v).card by
      simp [firstPayment], sum_const, nsmul_eq_mul]
    by_cases hz : (lowerNeighbors G q v).card=0
    · simp [hz]
    · exact le_of_eq (by field_simp [show ((lowerNeighbors G q v).card:ℝ)≠0 by exact_mod_cast hz])
  have pos (u : V) : 0 ≤ firstPayment G q u v := by unfold firstPayment; split <;> positivity
  have sum := sum_nonneg (s:=univ) (fun u _ => pos u)
  unfold firstCharge nextCharge
  rcases le_total (G.degree v : ℝ) q with h | h
  · rw [min_eq_left h]
    rw [max_eq_right (sub_nonpos.mpr h)] at bound
    linarith
  · rw [min_eq_right h]
    rw [max_eq_left (sub_nonneg.mpr h)] at bound
    linarith

/-- The first discharging estimate, restricted to the vertices which
actually need to receive charge. Compare Theorem 5 in the second paper. -/
def MiddleDegrees : Prop :=
  ∀ e : ℝ, 0 < e → e < 1 → ∃ k N : ℕ, 2 ≤ k ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ G.maxDegree → Critical G → ∀ x, k ≤ G.degree x →
      (G.degree x:ℝ) < (1-e)*G.maxDegree →
      (1-e)*(G.maxDegree:ℝ) ≤ firstCharge G ((1-e)*G.maxDegree) x

/-- The low-degree consequence of the second paper's Theorem 2. This
only counts donors and does not assume an average-degree estimate. -/
def LowDegrees : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ N : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ G.maxDegree → Critical G → ∀ x, G.degree x < k →
      G.maxDegree - k ≤ (donors G k (2*k^2) x).card

/-- Theorem 3 follows from the quantitative estimates at the two degree
ranges by choosing all cutoffs before the critical graph. -/
theorem caoChen_of_local_estimates (middle : MiddleDegrees) (low : LowDegrees) :
    GeneralAssembly.CaoChen := by
  intro ε ep e1
  obtain ⟨k,N,kh,mh⟩ := middle (ε/2) (by positivity) (by linarith)
  obtain ⟨M,lh⟩ := low k kh
  obtain ⟨T,hT⟩ := exists_nat_gt ((2*((2*k^2+k:ℕ):ℝ)+2)/ε)
  refine ⟨max (max (max N M) T) 1, by omega, ?_⟩
  intro V _ G _ large index minimal
  classical
  have hnum : 2*((2*k^2+k:ℕ):ℝ)+2 < (G.maxDegree:ℝ)*ε :=
    (div_lt_iff₀ ep).mp (hT.trans_le (by exact_mod_cast (show T ≤ G.maxDegree by omega)))
  push_cast at hnum
  have kR : (k:ℝ) ≤ G.maxDegree := by
    nlinarith [mul_le_mul_of_nonneg_left e1.le (Nat.cast_nonneg G.maxDegree),sq_nonneg (k:ℝ)]
  have crit : Critical G := ⟨index,minimal⟩
  have avg := average_from_donors G k (2*k^2)
    (q := (1-ε/2)*G.maxDegree) (target := (1-ε)*G.maxDegree)
    (mul_nonneg (by linarith) (Nat.cast_nonneg _))
    (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k])
    (by
      intro v hv
      by_cases h : (G.degree v:ℝ) < (1-ε/2)*G.maxDegree
      · exact mh V G (by omega) crit v hv h
      · simpa [min_eq_right (le_of_not_gt h)] using charge_ge_min G ((1-ε/2)*G.maxDegree) v)
    (by
      intro x hx
      have hn := lh V G (by omega) crit x hx
      have cast : ((G.maxDegree-k:ℕ):ℝ) ≤ (donors G k (2*k^2) x).card := by exact_mod_cast hn
      rw [Nat.cast_sub (by exact_mod_cast kR)] at cast
      nlinarith [sq_nonneg (k:ℝ),Nat.cast_nonneg (α:=ℝ) k])
  convert avg using 1; ring

end Overfull.CriticalDischarging
