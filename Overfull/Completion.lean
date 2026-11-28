import Overfull.Palettes
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Basic.Real.Basic

/-! Theorem 2.3 as a uniform proposition in its two settings. The equivalence
below verifies the reduction at the beginning of Section 5. Constructing the
triangle decompositions under the walk hypotheses remains a separate result. -/

namespace Overfull

inductive CoreShape (V : Type*)
  | ordinary
  | bipartite (A B : Finset V)

namespace CoreShape

variable {V : Type*} [Fintype V] [DecidableEq V]

def size : CoreShape V → ℕ
  | .ordinary => Fintype.card V
  | .bipartite A B => max A.card B.card

def admissible : CoreShape V → V → V → Prop
  | .ordinary, _, _ => True
  | .bipartite A B, u, v => u ∈ A ∧ v ∈ B

def fits (G : SimpleGraph V) : CoreShape V → Prop
  | .ordinary => True
  | .bipartite A B => Disjoint A B ∧ A ∪ B = Finset.univ ∧
      ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

def requests {d : ℕ} (P : V → Finset (Fin d)) (S : Finset V) (c : Fin d) : ℕ :=
  (S.filter fun v => c ∈ P v).card

def columnConditions {d : ℕ} (P : V → Finset (Fin d)) (η : ℝ) (s : CoreShape V) : Prop :=
  match s with
  | .ordinary => ∀ c, Even (requests P Finset.univ c) ∧
      (Fintype.card V - requests P Finset.univ c : ℕ) ≤ η * s.size
  | .bipartite A B => ∀ c, requests P A c = requests P B c ∧
      (A.card - requests P A c : ℕ) ≤ η * s.size ∧ (B.card - requests P B c : ℕ) ≤ η * s.size

end CoreShape

/-- All the graph and palette hypotheses on p. 7, for fixed constants. -/
structure CompletionHypotheses {V : Type*} [Fintype V] [DecidableEq V]
    (b η : ℝ) (L m₀ d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : CoreShape V) (P : V → Finset (Fin d)) : Prop where
  positive : 0 < d
  shape : s.fits G
  large : m₀ ≤ s.size
  walks : ∀ u v, s.admissible u v →
    b * (s.size : ℝ) ^ (L - 1) ≤ ((G.finsetWalkLength L u v).card : ℝ)
  rowSize : ∀ v, (P v).card = G.degree v
  rowMissing : ∀ v, (d - (P v).card : ℕ) ≤ η * s.size
  columns : s.columnConditions P η

def UniformCompletionWith
    (finish : ∀ {n d : ℕ}, (G : SimpleGraph (Fin n)) → (Fin n → Set (Fin d)) → Prop) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ L : ℕ, Odd L → 3 ≤ L → ∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ, 0 < m₀ ∧
    ∀ (n d : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (s : CoreShape (Fin n)) (P : Fin n → Finset (Fin d)),
      CompletionHypotheses b η L m₀ d G s P → finish G (fun v => (P v : Set (Fin d)))

/-- The coloring conclusion of Theorem 2.3. -/
def PrescribedPaletteTheorem : Prop :=
  UniformCompletionWith (fun G P => ∃ f : G.lineGraph.Coloring _, Realizes G P f)

/-- The equivalent allowed-triangle formulation used in §5. -/
def UniformPaletteDecomposition : Prop :=
  UniformCompletionWith (fun G P => Nonempty (PaletteDecomposition G P))

theorem prescribedPalette_iff_triangleDecomposition :
    PrescribedPaletteTheorem ↔ UniformPaletteDecomposition := by
  unfold PrescribedPaletteTheorem UniformPaletteDecomposition UniformCompletionWith
  simp_rw [palette_decomposition_iff]

end Overfull
