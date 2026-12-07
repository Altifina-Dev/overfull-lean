import Overfull.V64CompletionCapacity
import Overfull.V64Reindex
import Overfull.V64CutCounts

/-! Lemma 7.2 of the multigraph manuscript (a regular completion). The
necessity of the deficiency bound is proved. The construction of the
completion, with its two additional properties, is stated as a proposition. -/

namespace Overfull.V64

open Finset
open scoped Classical

namespace Multigraph

/-- `L` is the subgraph of `H` induced on the vertex set `X`, up to the
names of the vertices and of the edge copies. -/
def InducedAt {V E V' E' : Type*} [Fintype E'] (L : Multigraph V E) (H : Multigraph V' E')
    (X : Finset V') : Prop :=
  ∃ (i : V ≃ X) (j : E ≃ H.inducedEdges X), L.reindex i j = H.inducedOn X

/-- Necessity in Lemma 7.2. In a regular graph that induces `L` on `X`, all
missing incidences of `L` end at the remaining vertices, whose total degree
is their number times the degree. -/
theorem InducedAt.deficiency_le {V E V' E' : Type*} [Fintype V] [Fintype E] [Fintype V']
    [Fintype E'] {L : Multigraph V E} {H : Multigraph V' E'} {X : Finset V'}
    (induced : L.InducedAt H X) {D : ℕ} (reg : H.Regular D) :
    L.deficiency D ≤ Xᶜ.card * D := by
  obtain ⟨i,j,eq⟩ := induced
  have h := (H.completion_necessary reg X).2
  rw [← eq,reindex_deficiency] at h
  rw [card_compl]
  exact h

end Multigraph

/-- The number `t` of new vertices in Lemma 7.2: the least positive even
integer `q` with `Δ ≤ r(q-1)` for a graph of even order `n`, and `q-1` for
a graph of odd order. -/
noncomputable def completionOrder (D r : ℕ) (hr : 0 < r) (n : ℕ) : ℕ :=
  if Even n then evenOrder D r hr else evenOrder D r hr - 1

/-- Lemma 7.2, sufficiency. A `Δ`-feasible multigraph `L` of multiplicity at
most `r` with `df(L) ≤ tΔ` is induced on a set `X` of a feasible `Δ`-regular
multigraph `H` of multiplicity at most `r` with `t` further vertices.
The completion has the two properties of the lemma: every edge cut with at
least two new vertices on each side has more than `Δ` edges; and if
`n < 5Δ/r` and `Δ/r ≥ λ₀`, an even set `S` of old vertices and a new vertex
`w` with `|∂(S ∪ {w})| = Δ` are joined by at most one edge. -/
def RegularCompletionTheorem : Prop :=
  ∃ lam₀ : ℕ, ∀ (D r : ℕ) (hr : 0 < r), 0 < D → 100 ≤ evenOrder D r hr →
    ∀ (V E : Type) [Fintype V] [Fintype E] (L : Multigraph V E),
      L.Feasible D → L.MultiplicityLE r →
      L.deficiency D ≤ completionOrder D r hr (Fintype.card V) * D →
      ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (H : Multigraph V' E') (X : Finset V'),
        L.InducedAt H X ∧ Xᶜ.card = completionOrder D r hr (Fintype.card V) ∧
        H.Regular D ∧ H.Feasible D ∧ H.MultiplicityLE r ∧
        (∀ S : Finset V', 2 ≤ (S \ X).card → 2 ≤ (Sᶜ \ X).card →
          D < (H.boundaryEdges S).card) ∧
        (r * Fintype.card V < 5 * D → lam₀ * r ≤ D →
          ∀ (S : Finset V') (w : V'), S ⊆ X → Even S.card → w ∉ X →
            (H.boundaryEdges (insert w S)).card = D → (H.edgesBetween {w} S).card ≤ 1)

end Overfull.V64
