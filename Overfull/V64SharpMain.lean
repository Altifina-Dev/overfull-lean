import Overfull.V64SharpGeneralFamily

/-! The exact integer degree bounds in Theorem 1.3. -/

namespace Overfull.V64.SharpExpansion

private theorem product_three {r m : ℕ} (hr : 0 < r) (hm : 2 ≤ m) : 3 ≤ r*(2*m-1) := by
  have room : 3 ≤ 2*m-1 := by omega
  exact room.trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2*m-1) hr)

/-- The two parts of Theorem 1.3, with the explicit common threshold 20. -/
theorem main_sharpness :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ r : ℕ, 0 < r →
      (∀ n : ℕ, n₀ ≤ n →
        let D := r*(2*((n-1)/8)-1)
        ∃ T : FiniteGraph, T.graph.order = n ∧ T.graph.Connected ∧ T.graph.maxDegree = D ∧
          T.graph.MultiplicityLE r ∧ T.graph.NoOverfull D ∧ T.graph.chromaticIndex = D+1) ∧
      (∀ n : ℕ, n₀ ≤ n → Even n →
        let D := r*(2*(n/10)-1)
        ∃ T : FiniteGraph, T.graph.order = n ∧ T.graph.Connected ∧ T.graph.Regular D ∧
          T.graph.MultiplicityLE r ∧ T.graph.NoOverfull D ∧ T.graph.chromaticIndex = D+1) := by
  refine ⟨20, by decide, ?_⟩
  intro r hr
  constructor
  · intro n hn D
    have hD : 3 ≤ D := product_three hr (by omega)
    have cutoff := general_threshold_iff (n := n) (D := D) (by omega) hr
    have large : 4*evenOrder D r hr+1 ≤ n := by dsimp only [D] at cutoff ⊢; omega
    obtain ⟨T,order,conn,feasible,maximum,cap,chi,_⟩ := general_every_order hD hr large
    exact ⟨T,order,conn,maximum,cap,feasible.2,chi⟩
  · intro n hn even D
    have hD : 3 ≤ D := product_three hr (by omega)
    have cutoff := regular_threshold_iff (n := n) (D := D) (by omega) hr
    have large : 5*evenOrder D r hr ≤ n := by dsimp only [D] at cutoff ⊢; omega
    obtain ⟨T,order,conn,reg,feasible,_,cap,chi,_⟩ := regular_even hD hr even large
    exact ⟨T,order,conn,reg,cap,feasible.2,chi⟩

end Overfull.V64.SharpExpansion
