import Overfull.PartitionScales
import Overfull.V64SheetDegrees

/-! Twenty choices of the odd walk length and heavy-pair cutoff suffice
simultaneously for all graph orders, degrees and multiplicity bounds. -/

namespace Overfull.V64.WeightedPartition

open Finset Overfull.Partition Overfull.V64.WeightedRefinement Overfull.Refinement
open scoped Classical

structure WalkScale where
  height : ℕ
  height_pos : 0 < height

namespace WalkScale

noncomputable def ρ (s : WalkScale) : ℝ := 1 / s.height
def length (s : WalkScale) : ℕ := 2*s.height+1
noncomputable def b (s : WalkScale) : ℝ := s.ρ^(2*s.height)

theorem rho_pos (s : WalkScale) : 0 < s.ρ := by
  have := s.height_pos
  exact one_div_pos.mpr (by exact_mod_cast this)

theorem height_rho (s : WalkScale) : (s.height : ℝ)*s.ρ = 1 := by
  have pos : 0 < (s.height : ℝ) := by exact_mod_cast s.height_pos
  simp [ρ, pos.ne']

theorem acceptable (s : WalkScale) :
    0 < s.b ∧ s.b ≤ 1 ∧ 0 < s.ρ ∧ s.ρ ≤ 1 ∧ 3 ≤ s.length ∧ Odd s.length := by
  have one : (1:ℝ) ≤ s.height := by exact_mod_cast s.height_pos
  have bound : s.ρ ≤ 1 := (div_le_one (by linarith : 0 < (s.height : ℝ))).mpr one
  have hp := s.height_pos
  exact ⟨pow_pos s.rho_pos _, pow_le_one₀ s.rho_pos.le bound, s.rho_pos, bound,
    by dsimp [length]; omega, ⟨s.height,by simp [length, two_mul]⟩⟩

end WalkScale

/-- A stopping stage uses `δ = 8*t(j+1)` and removes at most `a(j)*N/2`
vertices. The next cut scale determines the walk length and its coefficient. -/
theorem twenty_walk_scales (ξ : ℝ → ℝ → ℕ → ℝ) {c : ℝ} (cp : 0 < c)
    (pos : ∀ b ρ L, 0 < b → b ≤ 1 → 0 < ρ → ρ ≤ 1 → 3 ≤ L → Odd L → 0 < ξ b ρ L) :
    ∃ (t a : ℕ → ℝ) (s : Fin 20 → WalkScale),
      (∀ j, 0 < t j ∧ t j < 1/1000000) ∧ Monotone t ∧
      ∀ j : Fin 20, let p := s j
        0 < a j ∧ 324*t j = a j ^ 2 ∧ 8*a j < t (j.val+1) ∧
        a j < ξ p.b p.ρ p.length ∧ a j < c/100 ∧ a j < p.ρ ∧
        a j < 1/100 ∧ 128/(8*t (j.val+1)) < (p.height : ℝ) := by
  let p (L : ℕ) : WalkScale := ⟨128*(L+1),by omega⟩
  let tol (_ : ℝ) (L : ℕ) := min (ξ (p L).b (p L).ρ (p L).length) (min (c/100) (p L).ρ)
  have tolPos (b L) (_hb : 0 < b) (_hb' : b ≤ 1) (_hL : 3 ≤ L) (_odd : Odd L) :
      0 < tol b L := by
    obtain ⟨b₁,b₂,r₁,r₂,l,o⟩ := (p L).acceptable
    exact lt_min (pos _ _ _ b₁ b₂ r₁ r₂ l o) (lt_min (by positivity) r₁)
  obtain ⟨t,a,valid,mono,stages⟩ := twenty_scales tol tolPos
  refine ⟨t,a,fun j => p (scaleLength (t (j.val+1))),valid,mono,?_⟩
  intro j
  let z := t (j.val+1)
  let L := scaleLength z
  have zp : 0 < z := (valid _).1
  obtain ⟨_,ap,sq,gap,eps,small⟩ := stages j j.isLt
  have parts : a j < ξ (p L).b (p L).ρ (p L).length ∧ a j < c/100 ∧ a j < (p L).ρ := by
    simpa [tol, lt_min_iff, z, L] using eps
  refine ⟨ap,sq,gap,parts.1,parts.2.1,parts.2.2,small,?_⟩
  have low : 4/z + 5 ≤ (L : ℝ) := (scaleLength_spec z).2.2
  have ratio : 128/(8*z) = 4*(4/z) := by ring
  change 128/(8*z) < ((128*(L+1):ℕ):ℝ)
  rw [ratio]
  push_cast
  linarith [Nat.cast_nonneg L (α := ℝ)]

end Overfull.V64.WeightedPartition
