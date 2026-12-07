import Overfull.V64CutCounts

/-! Theorem 4.1 of the multigraph manuscript (boundary coloring or tight odd
sets), as a proposition. The partition `U, V_1, …, V_k` is given by its class
function: `none` marks the exceptional set `U` and `some i` marks `V_i`. -/

namespace Overfull.V64

open Finset
open scoped Classical

namespace Multigraph

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E)

/-- The copies of the boundary graph: those not internal to one core. -/
noncomputable def boundaryCopies {k : ℕ} (part : V → Option (Fin k)) : Finset E :=
  univ.filter fun e => ¬ ∃ i, part (G.ends e).1 = some i ∧ part (G.ends e).2 = some i

/-- The boundary graph `J`, on all vertices of `G`. -/
noncomputable abbrev boundaryGraph {k : ℕ} (part : V → Option (Fin k)) :=
  G.onEdges (G.boundaryCopies part)

/-- The first alternative of Theorem 4.1: the boundary graph has a proper
coloring with `D` colors in which every color covers `U` and misses an even
number of vertices of each `V_i`. -/
def BoundaryColoring (D : ℕ) {k : ℕ} (part : V → Option (Fin k)) : Prop :=
  ∃ c : G.boundaryCopies part → Fin D, (G.boundaryGraph part).Proper c ∧
    (∀ u, part u = none → ∀ a, ∃ e, (G.boundaryGraph part).Incident u e ∧ c e = a) ∧
    ∀ i a, Even (univ.filter fun v => part v = some i ∧
      ¬ ∃ e, (G.boundaryGraph part).Incident v e ∧ c e = a).card

/-- The second alternative of Theorem 4.1: the vertices are partitioned into
even sets `T i` with `T i \ U = V_i`, and in each of them a vertex `w i` meets
half of the cut of `T i`, which has at most `2D` copies. Deleting `w i` leaves
a tight odd set. -/
def FiveShoreStructure (D : ℕ) {k : ℕ} (part : V → Option (Fin k)) : Prop :=
  k = 5 ∧ ∃ (T : Fin k → Finset V) (w : Fin k → V),
    (∀ v, ∃! i, v ∈ T i) ∧ (∀ i, Even (T i).card) ∧
    (∀ i v, (v ∈ T i ∧ part v ≠ none) ↔ part v = some i) ∧ (∀ i, w i ∈ T i) ∧
    (∀ i, 2 * G.inducedEdgeCount ((T i).erase (w i)) = D * ((T i).card - 2)) ∧
    (∀ i, (G.boundaryEdges (T i)).card =
      2 * ((G.boundaryEdges (T i)).filter (G.Incident (w i))).card) ∧
    ∀ i, (G.boundaryEdges (T i)).card ≤ 2 * D

end Multigraph

/-- Theorem 4.1 (boundary coloring or tight odd sets). -/
def BoundaryAlternativeTheorem : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ D₀ : ℕ, 0 < D₀ ∧
    ∀ (D r : ℕ) (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (k : ℕ)
      (part : V → Option (Fin k)),
      0 < r → D₀ * r ≤ D → G.Regular D → Even (Fintype.card V) → G.MultiplicityLE r →
      (∀ S : Finset V, Odd S.card → D ≤ (G.boundaryEdges S).card) →
      1 ≤ k → k ≤ 5 → (∀ i, 3 ≤ (univ.filter fun v => part v = some i).card) →
      (r : ℝ) * (univ.filter fun v => part v = none).card ≤ a * D →
      (∀ v, part v ≠ none → ((G.boundaryGraph part).degree v : ℝ) ≤ a * D) →
      (r : ℝ) * (G.boundaryCopies part).card ≤ a * (D : ℝ)^2 →
      G.BoundaryColoring D part ∨ G.FiveShoreStructure D part

end Overfull.V64
