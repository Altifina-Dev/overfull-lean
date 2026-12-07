import Overfull.V64Endpoint

/-! The two sharp degree characterizations deduced from Theorem 1.4.
All thresholds are uniform in the multiplicity bound. -/

namespace Overfull.V64

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Multigraph V E}

private theorem count_tight_family {D r k : ℕ} (hr : 0 < r) (cap : G.MultiplicityLE r)
    {X : Fin k → Finset V} (family : G.TightFamily D X)
    (outside : Finset V) (five : outside.card = 5)
    (away : ∀ i, Disjoint (X i) outside) :
    k * (evenOrder D r hr - 1) + 5 ≤ G.order := by
  rw [← five]
  apply packing_card_bound X outside family.2 away
  exact Multigraph.size_of_tight_family hr cap family

omit [Fintype V] in
private theorem away_from_difference {k : ℕ} (X : Fin k → Finset V) (U : Finset V) (i : Fin k) :
    Disjoint (X i) (U \ univ.biUnion X) := by
  classical
  exact disjoint_left.mpr fun v hv h => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨i, mem_univ _, hv⟩)

theorem order_bound_of_generalStructure {D r : ℕ} (hr : 0 < r) (cap : G.MultiplicityLE r)
    (bad : ¬ G.Colorable D) (structureG : G.GeneralStructure D) :
    4 * (evenOrder D r hr - 1) + 5 ≤ G.order := by
  obtain ⟨⟨X, family⟩, classify⟩ := structureG
  obtain ⟨S, minimal⟩ := G.exists_minimalObstruction bad
  have description := (classify X family S).mp minimal
  exact count_tight_family hr cap family _ description.2.2.2.1 (away_from_difference X S.1)

theorem order_bound_of_regularStructure {D r : ℕ} (hr : 0 < r) (cap : G.MultiplicityLE r)
    (structureG : G.RegularStructure D (evenOrder D r hr)) :
    5 * (evenOrder D r hr - 1) + 5 ≤ G.order := by
  obtain ⟨X, family, outside, _⟩ := structureG
  exact count_tight_family hr cap family _ outside (away_from_difference X univ)

/-- Theorem 1.1. All parallel copies count separately in the chromatic index
and in the induced edges of each odd vertex set. -/
def GeneralCharacterization : Prop :=
  ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (r n m : ℕ), 0 < r → n₀ ≤ n →
    ∀ G : Multigraph (Fin n) (Fin m), G.MultiplicityLE r →
      r * (2 * ((n-1)/8) - 1) < G.maxDegree →
      (G.chromaticIndex = G.maxDegree ↔ G.NoOverfull G.maxDegree)

/-- Theorem 1.2. Both order parities are allowed. -/
def RegularCharacterization : Prop :=
  ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (r n m D : ℕ), 0 < r → n₀ ≤ n →
    ∀ G : Multigraph (Fin n) (Fin m), G.MultiplicityLE r → G.Regular D →
      r * (2 * (n/10) - 1) < D → (G.OneFactorization D ↔ G.NoOverfull D)

/-- The prescribed-degree version proved in the same paragraph as Theorem 1.1. -/
def PrescribedDegreeColoring : Prop :=
  ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (r n m D : ℕ), 0 < r → n₀ ≤ n →
    ∀ G : Multigraph (Fin n) (Fin m), G.MultiplicityLE r → G.Feasible D →
      r * (2 * ((n-1)/8) - 1) < D → G.Colorable D

theorem prescribedDegree_of_structure (structureThm : StructureTheorem) :
    PrescribedDegreeColoring := by
  obtain ⟨N, _, structural, _⟩ := structureThm (1/2) (by norm_num) (by norm_num)
  refine ⟨max N 165, by omega, ?_⟩
  intro r n m D hr hn G cap feasible threshold
  have hD : 0 < D := Nat.zero_lt_of_lt threshold
  by_contra bad
  have above : D < G.chromaticIndex := lt_of_not_ge (fun h => bad (G.colorable_of_chromaticIndex_le h))
  have density := general_density hD hr (by omega : 165 ≤ n) threshold
  have dense : (r:ℝ)*n ≤ (5-(1/2:ℝ))*D := by
    have realDensity : (2:ℝ)*n*r < 9*D := by exact_mod_cast density
    linarith
  have description := (structural n m D r hr G (by omega) hD feasible cap above).2.1 dense
  have lower := order_bound_of_generalStructure hr cap bad description
  rw [Multigraph.order, Fintype.card_fin] at lower
  exact general_count_impossible hD hr threshold lower

/-- Derivation of Theorem 1.1 from Theorem 1.4. -/
theorem general_of_structure (structureThm : StructureTheorem) : GeneralCharacterization := by
  obtain ⟨N, pos, color⟩ := prescribedDegree_of_structure structureThm
  refine ⟨N, pos, ?_⟩
  intro r n m hr hn G cap threshold
  rw [G.chromaticIndex_eq_maxDegree_iff]
  exact ⟨fun h => G.noOverfull_of_colorable h,
    fun no => color r n m G.maxDegree hr hn G cap ⟨G.degree_le_maxDegree, no⟩ threshold⟩

/-- The counting argument of Section 1.1 uses part (1) of Theorem 1.4
at the single value `c = 1/2`. -/
theorem regular_of_structure_part_one {N : ℕ} (structural :
    ∀ (n m D r : ℕ) (hr : 0 < r) (G : Multigraph (Fin n) (Fin m)),
      N ≤ n → 0 < D → G.Feasible D → G.MultiplicityLE r → D < G.chromaticIndex →
      G.Regular D → (r:ℝ)*n ≤ (6-(1/2:ℝ))*D → G.RegularStructure D (evenOrder D r hr)) :
    RegularCharacterization := by
  refine ⟨max N 165, by omega, ?_⟩
  intro r n m D hr hn G cap reg threshold
  rw [← G.colorable_iff_oneFactorization_of_regular reg]
  refine ⟨fun h => G.noOverfull_of_colorable h, ?_⟩
  intro no
  have feasible : G.Feasible D := ⟨fun v => (reg v).le, no⟩
  have hD : 0 < D := Nat.zero_lt_of_lt threshold
  by_contra bad
  have above : D < G.chromaticIndex := lt_of_not_ge (fun h => bad (G.colorable_of_chromaticIndex_le h))
  have density := regular_density hD hr (by omega : 165 ≤ n) threshold
  have dense : (r:ℝ)*n ≤ (6-(1/2:ℝ))*D := by
    have realDensity : (2:ℝ)*n*r < 11*D := by exact_mod_cast density
    linarith
  have description := structural n m D r hr G (by omega) hD feasible cap above reg dense
  have lower := order_bound_of_regularStructure hr cap description
  rw [Multigraph.order, Fintype.card_fin] at lower
  exact regular_count_impossible hD hr threshold lower

/-- Derivation of Theorem 1.2 from Theorem 1.4. -/
theorem regular_of_structure (structureThm : StructureTheorem) : RegularCharacterization := by
  obtain ⟨N, _, structural, _⟩ := structureThm (1/2) (by norm_num) (by norm_num)
  exact regular_of_structure_part_one (N := N) (fun n m D r hr G hn hD hf cap above =>
    (structural n m D r hr G hn hD hf cap above).1)

end Overfull.V64
