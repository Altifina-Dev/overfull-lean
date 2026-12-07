import Overfull.V64BoundaryColoringCircuits
import Overfull.V64BoundaryTightBranch
import Overfull.V64FiveTight
import Overfull.V64FourOld

/-! Theorem 4.1 of the multigraph manuscript (boundary coloring or tight odd
sets), and with it Theorem 6.1, Theorem 1.2 and Theorem 1.1.

The proof of Theorem 4.1 follows the manuscript (TeX lines 1558–2709). The
choices of its first part are recorded in `BoundaryData`: the matching
distribution on the detached graph `J*`, the assignment of `U`, the set `W`
with the move of the named vertices, and the partial coloring of the
crossing edges. The paths of the forest record `T₀` give the pairing `ℳ`,
the augmented quotient `Q` and its uncolored remainder `H`. If `H` has no
compatible circuit decomposition, Lemma 4.3 gives the five tight sets
(`Valid.five_shore`). Otherwise the circuits are colored with the selected
colors, the edges set aside are returned, the parities are corrected, the
color classes are balanced and the large links are restored
(`Valid.boundaryColoring_of_decomposition`).

The only hypothesis is the theorem of Edmonds on the perfect matching
polytope, which the manuscript cites; Theorem 1.1 uses in addition the cited
theorem of Plantholt and Tipnis on ten vertices. -/

namespace Overfull.V64

open Finset ContractCircuit
open scoped Classical

/-- **Theorem 4.1** (boundary coloring or tight odd sets). -/
theorem boundary_alternative (edmonds : EdmondsMatchingPolytopeTheorem) :
    BoundaryAlternativeTheorem := by
  obtain ⟨a,ha⟩ : ∃ a : ℝ, a = min Crossings.aMax (1 / 4) := ⟨_,rfl⟩
  have apos : 0 < a := by
    rw [ha]
    exact lt_min Crossings.aMax_pos (by norm_num)
  have amax : a ≤ Crossings.aMax := by
    rw [ha]
    exact min_le_left _ _
  have quarter : a ≤ 1 / 4 := by
    rw [ha]
    exact min_le_right _ _
  refine ⟨a,apos,Crossings.ratioMin + ⌈6 / a⌉₊,Nat.add_pos_left Crossings.ratioMin_pos _,?_⟩
  intro D r V E _ _ G k part rpos large reg _ mult cuts k1 k5 _ smallU lowJ fewEdges
  have ratio : Crossings.ratioMin * r ≤ D :=
    (Nat.mul_le_mul_right r (Nat.le_add_right _ _)).trans large
  have Dpos : 0 < D := (Nat.mul_pos Crossings.ratioMin_pos rpos).trans_le ratio
  have rOne : (1 : ℝ) ≤ r := by exact_mod_cast rpos
  have six : 6 * (r : ℝ) ≤ a * D := by
    have ceil : 6 / a ≤ (⌈6 / a⌉₊ : ℝ) := Nat.le_ceil _
    have sixA : 6 ≤ a * (⌈6 / a⌉₊ : ℝ) := by
      have le := mul_le_mul_of_nonneg_left ceil apos.le
      have eq : a * (6 / a) = 6 := by
        field_simp
      linarith
    have part₂ : ⌈6 / a⌉₊ * r ≤ D :=
      (Nat.mul_le_mul_right r (Nat.le_add_left _ _)).trans large
    have ge : (⌈6 / a⌉₊ : ℝ) * r ≤ D := by exact_mod_cast part₂
    calc 6 * (r : ℝ) ≤ a * (⌈6 / a⌉₊ : ℝ) * r :=
          mul_le_mul_of_nonneg_right sixA (le_trans zero_le_one rOne)
      _ = a * ((⌈6 / a⌉₊ : ℝ) * r) := mul_assoc _ _ _
      _ ≤ a * D := mul_le_mul_of_nonneg_left ge apos.le
  have one : 1 ≤ a * D := by linarith
  have ratio5 : 5 * (r : ℝ) < a * D := by linarith
  have small : 2 * a * D < D := by
    have DposR : (0 : ℝ) < D := by exact_mod_cast Dpos
    nlinarith
  obtain ⟨S,h⟩ := exists_boundaryData edmonds G part rpos ratio reg mult cuts k1 k5 apos amax
    (by linarith) one smallU lowJ
  obtain ⟨paths,isPath,onePath,oddEnd,ends⟩ := h.coloring.exists_pairing
  by_cases dec : HasDecomposition
      (S.crossingGraph.augmentedQuotient S.final (BoundaryData.pairOf paths) D)
      (S.remainder paths).val
  · exact Or.inl (h.boundaryColoring_of_decomposition Dpos k5 reg mult one smallU lowJ fewEdges
      ratio5 small isPath onePath oddEnd ends dec)
  · exact Or.inr (h.five_shore Dpos reg cuts k5 (fun P hP => (isPath P hP).2) oddEnd ends dec)

/-- **Theorem 6.1** (five tight odd sets). -/
theorem fiveTight_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem) : FiveTightTheorem :=
  fiveTight_of_boundary (boundary_alternative edmonds)

/-- **Theorem 1.2** (the Overfull Conjecture for regular multigraphs of
degree greater than `r(2⌊n/10⌋ - 1)`). -/
theorem regular_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem) :
    RegularCharacterization :=
  regular_of_boundary (boundary_alternative edmonds)

/-- **Theorem 1.1** (the Overfull Conjecture for multigraphs of maximum
degree greater than `r(2⌊(n-1)/8⌋ - 1)`), with the theorem of Plantholt and
Tipnis on ten vertices. -/
theorem general_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem)
    (ten : PlantholtTipnisTen) : GeneralCharacterization :=
  general_of_boundary (boundary_alternative edmonds) ten

/-- The prescribed-degree form of Theorem 1.1. -/
theorem prescribedDegree_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem)
    (ten : PlantholtTipnisTen) : PrescribedDegreeColoring :=
  prescribedDegree_of_fiveTight (fiveTight_of_edmonds edmonds) ten

/-- **Lemma 8.2(1)**. The tight odd sets are the fibers of `π`, and the
vertices outside them are its singleton fibers. The contraction is feasible
with the same total deficiency, and colorings descend. For `q ≥ q₀` and
fibers of at most `4q-1` vertices, the interiors are colorable, every
coloring of the contraction extends, and in the regular case perfect
matchings have a fixed lift. -/
theorem contraction_of_tight_sets_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ (D r : ℕ) (hr : 0 < r), 0 < D →
      ∀ (V W E : Type) [Fintype V] [Fintype W] [Fintype E] (G : Multigraph V E) (π : V → W),
        G.Feasible D → G.MultiplicityLE r → (∀ w, G.Tight D (Multigraph.vertexFiber π w)) →
        ((G.contract π).Feasible D ∧ (G.contract π).deficiency D = G.deficiency D ∧
          ∀ c : E → Fin D, G.Proper c → (G.contract π).Proper fun e => c e.val) ∧
        (q₀ ≤ evenOrder D r hr →
          (∀ w, (Multigraph.vertexFiber π w).card ≤ 4 * evenOrder D r hr - 1) →
          (∀ w, (G.inducedOn (Multigraph.vertexFiber π w)).Colorable D) ∧
          (∀ c : G.SurvivingEdge π → Fin D, (G.contract π).Proper c →
            ∃ C : E → Fin D, G.Proper C ∧ ∀ e : G.SurvivingEdge π, C e.val = c e) ∧
          (G.Regular D → Nonempty (G.MatchingLift π))) :=
  contraction_of_tight_sets (fiveTight_of_edmonds edmonds)

/-- **Theorem 1.4(1)**. A feasible `Δ`-regular multigraph of large order `n`
with `rn ≤ (6-c)Δ` and no edge `Δ`-coloring has five disjoint nontrivial
tight odd sets omitting exactly five vertices, whose contraction belongs to
`ℛ_Δ`; at `n = 5q` each set has `q-1` vertices. -/
theorem regular_structure_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem)
    (ten : PlantholtTipnisTen) :
    ∀ c : ℝ, 0 < c → c < 1 → ∃ n₀ : ℕ, 0 < n₀ ∧
      ∀ (D r : ℕ) (hr : 0 < r) (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E),
        n₀ ≤ Fintype.card V → 0 < D → G.Feasible D → G.MultiplicityLE r → ¬ G.Colorable D →
        G.Regular D → (r:ℝ) * Fintype.card V ≤ (6-c)*D →
        G.RegularStructure D (evenOrder D r hr) :=
  regular_structure (fiveTight_of_edmonds edmonds) ten

/-- Theorem 1.4(1) for multigraphs on initial segments, in the form of the
first clause of `StructureTheorem`. -/
theorem regular_structure_fin_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem)
    (ten : PlantholtTipnisTen) :
    ∀ c : ℝ, 0 < c → c < 1 → ∃ n₀ : ℕ, 0 < n₀ ∧
      ∀ (n m D r : ℕ) (hr : 0 < r) (G : Multigraph (Fin n) (Fin m)),
        n₀ ≤ n → 0 < D → G.Feasible D → G.MultiplicityLE r → D < G.chromaticIndex →
        G.Regular D → (r:ℝ)*n ≤ (6-c)*D → G.RegularStructure D (evenOrder D r hr) :=
  regular_structure_fin (fiveTight_of_edmonds edmonds) ten

/-- **Claim 11.2**. A feasible multigraph `H` of multiplicity at most `r` and
order `m ≤ (5-c)Δ/r` without an edge `Δ`-coloring has four disjoint
nontrivial tight odd sets which, with five further vertices, form a tight
odd set `U`; contracting the four sets in `H[U]` gives `R₀ - z` for some
`R₀ ∈ ℛ_Δ`. Moreover `m ≥ 4q+1` and `df(H) ≤ (m-4q)Δ`. -/
theorem four_old_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem)
    (ten : PlantholtTipnisTen) :
    ∀ c : ℝ, 0 < c → c < 1 → ∃ lam₁ : ℕ, ∀ (D r : ℕ) (hr : 0 < r), 0 < D → lam₁ * r ≤ D →
      ∀ (V E : Type) [Fintype V] [Fintype E] (H : Multigraph V E), H.Feasible D →
        H.MultiplicityLE r → ¬ H.Colorable D → (r:ℝ) * Fintype.card V ≤ (5-c)*D →
        (∃ (X : Fin 4 → Finset V) (U : Finset V), H.TightFamily D X ∧
          H.DescribedObstruction D X (U,H.inducedEdges U)) ∧
        4 * evenOrder D r hr + 1 ≤ Fintype.card V ∧
        H.deficiency D + 4 * evenOrder D r hr * D ≤ Fintype.card V * D :=
  four_old (fiveTight_of_edmonds edmonds) ten

end Overfull.V64
