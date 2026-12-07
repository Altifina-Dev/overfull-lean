import Overfull.V64BoundaryColoringEnd
import Overfull.V64BoundaryCompletionParityTree
import Overfull.V64SwitchParitySwitchDetached

/-! The correction of the parities at the original labels in the proof of
Theorem 4.1 (TeX lines 2644–2660), for the detached graph `J*`. A proper
edge `Δ`-coloring of `J*` in which every color has the correct coverage
parity on every component of `Q₀` is corrected by parity switches along
spanning trees of the components. Every color covers `U` in every proper
coloring, because the vertices of `U` have degree `Δ` in `J*`. With the end
of the proof this gives the boundary coloring. -/

namespace Overfull.V64

open Finset
open scoped Classical

namespace Multigraph

variable {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E) {k : ℕ}
  (part : V → Option (Fin k)) {a : ℝ} {D : ℕ}

/-- At a vertex of degree `Δ`, a proper coloring with `Δ` colors uses every
color. -/
theorem covers_of_degree {W F : Type*} [Fintype F] (H : Multigraph W F) {D : ℕ}
    {c : F → Fin D} (proper : H.Proper c) {w : W} (deg : H.degree w = D) (x : Fin D) :
    ∃ e, H.Incident w e ∧ c e = x := by
  have inj : Function.Injective (fun e : H.incidentEdges w => c e.val) := by
    intro e f same
    exact Subtype.ext (proper (H.mem_incidentEdges.mp e.property)
      (H.mem_incidentEdges.mp f.property) same)
  have bij : Function.Bijective (fun e : H.incidentEdges w => c e.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by
      rw [Fintype.card_coe,Fintype.card_fin]
      exact deg⟩
  obtain ⟨e,he⟩ := bij.surjective x
  exact ⟨e.val,H.mem_incidentEdges.mp e.property,he⟩

/-- From a proper coloring of `J*` with the correct coverage parities on
the components of `Q₀` to the boundary coloring of `J`. -/
theorem boundaryColoring_of_components {r : ℕ} (hD : 0 < D) (k5 : k ≤ 5)
    (reg : G.Regular D) (mult : G.MultiplicityLE r) (one : 1 ≤ a * D)
    (smallU : (r : ℝ) * (univ.filter fun v => part v = none).card ≤ a * D)
    (lowJ : ∀ v, part v ≠ none → ((G.boundaryGraph part).degree v : ℝ) ≤ a * D)
    (fewEdges : (r : ℝ) * (G.boundaryCopies part).card ≤ a * (D : ℝ) ^ 2)
    (ratio : 5 * (r : ℝ) < a * D)
    (c : ↥(G.boundaryCopies part) → Fin D) (proper : (G.detachedBoundary part a D).Proper c)
    (components : ∀ j x,
      (∑ i ∈ univ.filter (fun i => (G.boundarySwitchGraph part a D).Reachable j i),
        (G.detachedBoundary part a D).coverCount c x
          (fun w => G.detachedBoundaryLabel part a D w = some i)) % 2 =
      (∑ i ∈ univ.filter (fun i => (G.boundarySwitchGraph part a D).Reachable j i),
        (univ.filter fun v => part v = some i).card) % 2) :
    G.BoundaryColoring D part := by
  obtain ⟨c',proper',parity⟩ := correct_original_parities (G.detachedBoundary part a D)
    (G.detachedBoundaryLabel part a D) (G.boundarySwitchGraph part a D)
    (G.detachedBoundary_parityCorrection part reg mult k5 one smallU lowJ).label_first
    (fun i => (univ.filter fun v => part v = some i).card)
    (fun i => G.detachedBoundary_sum_degree_mod_two part a reg i) c proper components
  exact G.boundaryColoring_of_detached part hD k5 mult lowJ fewEdges ratio c' proper'
    (fun w hw x => covers_of_degree _ proper'
      (G.detachedBoundary_degree_exceptional part a reg hw) x)
    (fun x j => parity j x)

end Multigraph

end Overfull.V64
