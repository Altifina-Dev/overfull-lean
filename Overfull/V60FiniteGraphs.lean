import Overfull.V60Main
import Overfull.Corollaries

/-! The main characterizations on an arbitrary finite vertex type. -/

namespace Overfull

open SimpleGraph

/-- Theorem 1.1 with one order bound uniform over all finite vertex types. -/
theorem v60_general_finite :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
      2 * ((Fintype.card V - 1) / 8) ≤ G.maxDegree →
      (G.lineGraph.chromaticNumber = G.maxDegree ↔ NoOverfull G G.maxDegree) := by
  classical
  obtain ⟨n₀, positive, main⟩ := v60_general
  refine ⟨n₀, positive, ?_⟩
  intro V _ G _ large threshold
  let H := G.comap (Fintype.equivFin V).symm
  let e : H ≃g G := Iso.comap (Fintype.equivFin V).symm G
  have degree : H.maxDegree = G.maxDegree := e.maxDegree_eq
  refine ⟨noOverfull_of_chromaticIndex_eq_maxDegree G, fun no => ?_⟩
  have noH : NoOverfull H H.maxDegree := degree.symm ▸ noOverfull_of_copy e.toCopy no
  have index := (main _ large H (threshold.trans_eq degree.symm)).mpr noH
  have colour := (chromaticIndex_eq_maxDegree_iff H).mp index
  exact (chromaticIndex_eq_maxDegree_iff G).mpr
    (degree ▸ colour.of_hom e.symm.toCopy.toLineGraphEmbedding.toHom)

/-- The usual strict one-third bound, with an odd vertex set as the certificate
that a graph is of class two. -/
theorem v60_overfull_conjecture :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
      Fintype.card V < 3 * G.maxDegree →
      (G.lineGraph.chromaticNumber = (G.maxDegree + 1 : ℕ) ↔
        ∃ X : Finset V, Odd X.card ∧ G.maxDegree * (X.card / 2) < inducedEdgeCount G X) := by
  classical
  obtain ⟨n₀, pos, main⟩ := v60_general_finite
  refine ⟨n₀, pos, ?_⟩
  intro V _ G _ large third
  have bound : 2 * ((Fintype.card V - 1) / 8) ≤ G.maxDegree := by omega
  have eq := (main G large bound).trans (noOverfull_iff_noOddOverfull G _ le_rfl)
  constructor
  · intro two
    by_contra! clean
    have one := eq.mpr clean
    rw [one] at two
    have different : (G.maxDegree : ℕ∞) ≠ (G.maxDegree + 1 : ℕ) := by
      exact_mod_cast (Nat.ne_of_lt (Nat.lt_succ_self G.maxDegree))
    exact different two
  · rintro ⟨X, odd, many⟩
    rw [Nat.cast_add, Nat.cast_one]
    apply chromaticNumber_eq_iff_colorable_not_colorable.mpr
    refine ⟨LeanPool.Vizing.lineGraph_colorable G, fun colour => ?_⟩
    exact (many.not_ge (eq.mp ((chromaticIndex_eq_maxDegree_iff G).mpr colour) X odd))

/-- Theorem 1.3 on an arbitrary finite vertex type. -/
theorem v60_regular_finite :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ {V : Type*} [Fintype V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), n₀ ≤ Fintype.card V →
      G.IsRegularOfDegree d → 2 * (Fintype.card V / 10) ≤ d →
      (OneFactorization G d ↔ NoOddOverfull G d) := by
  classical
  obtain ⟨n₀, positive, main⟩ := v60_regular
  refine ⟨n₀, positive, ?_⟩
  intro V _ G _ d large reg threshold
  let H := G.comap (Fintype.equivFin V).symm
  let e : H ≃g G := Iso.comap (Fintype.equivFin V).symm G
  have regular : H.IsRegularOfDegree d := fun v => (e.degree_eq v).symm.trans (reg.degree_eq _)
  refine ⟨noOddOverfull_of_oneFactorization G, fun no => ?_⟩
  have factors := (main _ large H d regular threshold).mpr (noOddOverfull_of_copy e.toCopy no)
  have colour := (oneFactorization_iff_colorable_of_regular H regular).mp factors
  exact (oneFactorization_iff_colorable_of_regular G reg).mpr
    (colour.of_hom e.symm.toCopy.toLineGraphEmbedding.toHom)

/-- The boundary colouring asserted in Theorem 2.2. -/
theorem v60_boundary : BoundaryColoringTheorem :=
  BoundaryApplication.general_boundary_of_parity BoundaryApplication.corrected_boundary

end Overfull
