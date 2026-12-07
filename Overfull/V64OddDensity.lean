import Overfull.V64ApplicationsScaling
import Overfull.V64TightContraction
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity

/-! Odd-set density and the Goldberg–Seymour upper bound used in §12.3. -/

namespace Overfull.V64
namespace Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E)

noncomputable def shoreDensity (X : Finset V) : ℝ :=
  if Odd X.card ∧ 3 ≤ X.card then
    2 * (G.inducedEdgeCount X : ℝ) / ((X.card-1 : ℕ) : ℝ) else 0

/-- The maximum of the densities of the nontrivial odd shores, with value
zero when there is no such shore. -/
noncomputable def oddDensity : ℝ := univ.sup' univ_nonempty G.shoreDensity

theorem oddDensity_le_iff {d : ℕ} : G.oddDensity ≤ d ↔ G.NoOverfull d := by
  rw [oddDensity, Finset.sup'_le_iff]
  constructor
  · intro h X odd
    by_cases large : 3 ≤ X.card
    · have hX := h X (mem_univ X)
      simp only [shoreDensity, odd, large, and_self, ite_true] at hX
      have positive : (0 : ℝ) < ((X.card-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < X.card-1 by omega)
      exact_mod_cast (div_le_iff₀ positive).mp hX
    · obtain ⟨a,ha⟩ := odd
      obtain ⟨v,rfl⟩ := card_eq_one.mp (show X.card = 1 by omega)
      exact (G.tight_singleton d v).2.le
  · intro h X _
    unfold shoreDensity
    split_ifs with good
    · apply (div_le_iff₀ (by exact_mod_cast (show 0 < X.card-1 from by omega) : (0 : ℝ) < ((X.card-1 : ℕ) : ℝ))).mpr
      exact_mod_cast h X good.1
    · exact Nat.cast_nonneg d

theorem ceil_oddDensity_le_chromaticIndex : ⌈G.oddDensity⌉₊ ≤ G.chromaticIndex :=
  Nat.ceil_le.mpr (G.oddDensity_le_iff.mpr (G.noOverfull_of_colorable G.colorable_chromaticIndex))

theorem oddDensity_parallelCopies (t : ℕ) : (G.parallelCopies t).oddDensity = t * G.oddDensity := by
  have shore (X : Finset V) : (G.parallelCopies t).shoreDensity X = t * G.shoreDensity X := by
    unfold shoreDensity
    split_ifs <;> simp [mul_div_assoc, mul_left_comm]
  apply le_antisymm
  · rw [oddDensity, Finset.sup'_le_iff]
    intro X _
    rw [shore]
    exact mul_le_mul_of_nonneg_left (le_sup' G.shoreDensity (mem_univ X)) (Nat.cast_nonneg _)
  · obtain ⟨X,hX,equal⟩ := exists_mem_eq_sup' (s := (univ : Finset (Finset V))) univ_nonempty G.shoreDensity
    rw [oddDensity, equal, ← shore]
    exact le_sup' _ hX

end Multigraph

/-- The upper bound from the Goldberg–Seymour theorem cited in v69. -/
def GoldbergSeymourTheorem : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E),
    G.chromaticIndex ≤ max (G.maxDegree+1) ⌈G.oddDensity⌉₊

end Overfull.V64
