import Overfull.V64MatchingDistribution
import Overfull.V64BoundaryCompletionLinkStep
import Mathlib.Tactic.Linarith

/-! Sampled perfect matchings and edge cuts, as used in the tight-set
alternative of Theorem 4.1 (TeX lines 2533–2536): at a label `j` with
`p_j = 1` "the nonauxiliary crossing degree is at least `Δ`: divided by `Δ`,
that degree is the expected number of crossing incidences there in a sampled
matching. Every such count is odd and hence at least one." -/

namespace Overfull.V64

open Finset
open scoped Classical

namespace Multigraph

variable {V E : Type*} [Fintype E] (G : Multigraph V E)

/-- A copy that joins `a` and `b` crosses a set exactly when one of `a`, `b`
lies in the set and the other does not. -/
theorem crosses_of_joins {a b : V} {e : E} (h : G.Joins a b e) (T : Finset V) :
    G.Crosses T e ↔ (a ∈ T ∨ b ∈ T) ∧ ¬ (a ∈ T ∧ b ∈ T) := by
  rw [G.crosses_iff_ends]
  rcases h with h | h
  · rw [h]
  · rw [h]
    exact ⟨fun x => ⟨x.1.symm,fun y => x.2 y.symm⟩,fun x => ⟨x.1.symm,fun y => x.2 y.symm⟩⟩

/-- A perfect matching meets the edge cut of a set `S` in a number of copies
that has the parity of `|S|`: it covers every vertex of `S`, and a copy inside
`S` covers two of them (TeX lines 2278–2282). -/
theorem perfectMatching_cut_parity {M : Finset E} (perfect : G.IsPerfectMatching M)
    (S : Finset V) : ((G.boundaryEdges S).filter fun e => e ∈ M).card % 2 = S.card % 2 := by
  have degreeOne (v : V) : (G.onEdges M).degree v = 1 := by
    obtain ⟨e,he,inc⟩ := perfect.2 v
    unfold degree
    rw [card_eq_one]
    refine ⟨⟨e,he⟩,?_⟩
    ext x
    rw [mem_incidentEdges,mem_singleton]
    constructor
    · intro hx
      exact Subtype.ext (perfect.1 x.property he hx inc)
    · intro eq
      rw [eq]
      exact inc
  have shore := (G.onEdges M).sum_degree_shore S
  rw [sum_congr rfl (fun v _ => degreeOne v),sum_const,smul_eq_mul,Nat.mul_one] at shore
  have same : ((G.onEdges M).boundaryEdges S).card =
      ((G.boundaryEdges S).filter fun e => e ∈ M).card := by
    apply card_bij (fun (e : M) _ => e.val)
    · intro e he
      have cross := ((G.onEdges M).crosses_iff_ends S e).mp (mem_filter.mp he).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(G.crosses_iff_ends S e.val).mpr cross⟩,
        e.property⟩
    · intro e _ e' _ h
      exact Subtype.ext h
    · intro e he
      obtain ⟨cross,eM⟩ := mem_filter.mp he
      have crossG := (G.crosses_iff_ends S e).mp (mem_filter.mp cross).2
      exact ⟨⟨e,eM⟩,mem_filter.mpr ⟨mem_univ _,
        ((G.onEdges M).crosses_iff_ends S ⟨e,eM⟩).mpr crossG⟩,rfl⟩
  omega

/-- The edge cut of an odd set has at least `Δ` copies, by the distribution
on perfect matchings (TeX lines 2533–2536). Every edge has probability `1/Δ`,
so the size of the cut divided by `Δ` is the expected number of copies of a
sampled matching in the cut, and every such number is odd, hence at least
one. -/
theorem cut_ge_of_matching_distribution {D : ℕ} (hD : 0 < D) {ι : Type*} [Fintype ι]
    (M : ι → Finset E) (pr : ι → ℝ) (perfect : ∀ i, G.IsPerfectMatching (M i))
    (nonneg : ∀ i, 0 ≤ pr i) (total : ∑ i, pr i = 1)
    (uniform : ∀ e, ∑ i, (if e ∈ M i then pr i else 0) = 1 / (D : ℝ))
    (S : Finset V) (odd : Odd S.card) : D ≤ (G.boundaryEdges S).card := by
  have Dpos : (0 : ℝ) < D := by exact_mod_cast hD
  have atLeastOne (i : ι) :
      (1 : ℝ) ≤ (((G.boundaryEdges S).filter fun e => e ∈ M i).card : ℝ) := by
    have par := G.perfectMatching_cut_parity (perfect i) S
    have one : S.card % 2 = 1 := Nat.odd_iff.mp odd
    have pos : 1 ≤ ((G.boundaryEdges S).filter fun e => e ∈ M i).card := by omega
    exact_mod_cast pos
  have expect : ((G.boundaryEdges S).card : ℝ) * (1 / D) =
      ∑ i, pr i * (((G.boundaryEdges S).filter fun e => e ∈ M i).card : ℝ) := by
    calc ((G.boundaryEdges S).card : ℝ) * (1 / D)
        = ∑ _e ∈ G.boundaryEdges S, (1 / (D : ℝ)) := by rw [sum_const,nsmul_eq_mul]
      _ = ∑ e ∈ G.boundaryEdges S, ∑ i, (if e ∈ M i then pr i else 0) :=
          sum_congr rfl fun e _ => (uniform e).symm
      _ = ∑ i, ∑ e ∈ G.boundaryEdges S, (if e ∈ M i then pr i else 0) := sum_comm
      _ = ∑ i, pr i * (((G.boundaryEdges S).filter fun e => e ∈ M i).card : ℝ) := by
          apply sum_congr rfl
          intro i _
          rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have lower : (1 : ℝ) ≤ ((G.boundaryEdges S).card : ℝ) * (1 / D) := by
    rw [expect,← total]
    apply sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left (atLeastOne i) (nonneg i)
    linarith
  have real : (D : ℝ) ≤ (G.boundaryEdges S).card := by
    rw [mul_one_div,le_div_iff₀ Dpos,one_mul] at lower
    exact lower
  exact_mod_cast real

end Multigraph

end Overfull.V64
