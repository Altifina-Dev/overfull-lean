import Overfull.V64CriticalEquality
import Overfull.V64CriticalEqualityCriterion
import Overfull.V64BoundaryAlternative

/-! The equality examples of Corollary 12.1(3) for every odd order above
the threshold, and the vertex-splitting Corollary 12.2. -/

namespace Overfull.V64

open Finset
open scoped Classical

/-- Use the prescribed-degree theorem on the actual finite edge and vertex labels. -/
theorem PrescribedDegreeColoring.for_finite_types (coloring : PrescribedDegreeColoring) :
    ∃ N : ℕ, 0 < N ∧ ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (r d : ℕ),
      0 < r → N ≤ G.order → G.MultiplicityLE r → G.Feasible d →
      r*(2*((G.order-1)/8)-1) < d → G.Colorable d := by
  obtain ⟨N,pos,h⟩ := coloring
  refine ⟨N,pos,?_⟩
  intro V E _ _ G r d rp large cap feasible degree
  let i := Fintype.equivFin V
  let j := Fintype.equivFin E
  exact (G.reindex_colorable i j).mp (h r G.order (Fintype.card E) d rp large _
    (G.reindex_cap i j cap) (G.reindex_feasible i j feasible) degree)

/-- The examples have degree exactly `r(n-1)`, and attain the bound at every
prescribed odd order in range. -/
theorem critical_equality_examples (edmonds : EdmondsMatchingPolytopeTheorem)
    (ten : PlantholtTipnisTen) (c : ℝ) (c1 : c < 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ r n : ℕ, 0 < r → N ≤ n → Odd n →
      ∃ (k : ℕ) (s : Fin k),
        let G := CriticalEquality.graph s r
        let d := r*(n-1)
        G.order = n ∧ G.MultiplicityLE r ∧ G.Critical d ∧
        (r:ℝ)*n ≤ (5-c)*d ∧ G.averageDegree = (d:ℝ)-r+(r+2)/n := by
  obtain ⟨N,_,color⟩ := (prescribedDegree_of_edmonds edmonds ten).for_finite_types
  refine ⟨max N 5,by omega,?_⟩
  intro r n rp large parity
  obtain ⟨k,hk⟩ := parity
  let s : Fin k := ⟨0,by omega⟩
  let G := CriticalEquality.graph s r
  let d := r*(n-1)
  have size : G.order = n := by rw [CriticalEquality.order]; omega
  have shift : n-1 = 2*k := by omega
  have maximum : G.maxDegree = d := by rw [CriticalEquality.maximum s rp]; simp [d,shift]
  have edges : 2*Fintype.card (Option ((CriticalEquality.support k).edgeSet × Fin r)) = d*(G.order-1)+2 := by
    rw [size]
    simpa only [d,shift] using CriticalEquality.full_edge_count (r := r) s
  have saturated : d = r*(G.order-1) := by rw [size]
  have cap := CriticalEquality.cap s rp
  have threshold : r*(2*((G.order-1)/8)-1) < d := by
    rw [saturated]
    apply Nat.mul_lt_mul_of_pos_left _ rp
    omega
  refine ⟨k,s,size,cap,⟨CriticalEquality.connected s rp,maximum,
    G.not_colorable_of_just_overfull (size ▸ ⟨k,hk⟩) edges,?_⟩,?_,?_⟩
  · intro e
    let J := G.onEdges (univ.erase e)
    exact color _ _ J r d rp (show N ≤ G.order by omega) (G.cap_onEdges cap _)
      (G.deletion_feasible_of_full_degree maximum cap saturated edges e) threshold
  · have dn : (d:ℝ) = r*(n-1:ℝ) := by
      dsimp only [d]
      rw [Nat.cast_mul,Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
    have ge : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have h := mul_le_mul_of_nonneg_left ge (Nat.cast_nonneg r)
    nlinarith only [dn,h,mul_nonneg (show 0 ≤ 1-c by linarith) (Nat.cast_nonneg d)]
  · have eq := G.averageDegree_of_just_overfull_saturated (by omega) saturated edges
    change G.averageDegree = (d:ℝ)-r+(r+2)/n
    simpa only [size] using eq

/-- **Corollary 12.2**, using the cited Edmonds and Plantholt–Tipnis theorems. -/
theorem vertex_splitting_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem)
    (ten : PlantholtTipnisTen) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (V E : Type) [Fintype V] [Fintype E] (D : Multigraph V E)
      (z : V) (side : E → Bool) (r d : ℕ), 0 < r → n₀ ≤ D.order + 1 →
        D.Connected → D.Regular d → D.MultiplicityLE r → D.OneFactorization d →
        r * (2 * (D.order/8) - 1) < d → D.UsesBothSides z side → (D.binarySplit z side).Critical d :=
  vertex_splitting_of_prescribedDegree (prescribedDegree_of_edmonds edmonds ten)

end Overfull.V64
