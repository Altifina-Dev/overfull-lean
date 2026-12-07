import Overfull.V64BoundaryAlternative
import Overfull.V64GeneralClassSubgraph

/-! Claim 11.2 at the original degree and multiplicity, applied to each
minimal noncolorable pair, forces every such pair to be induced and tight. -/

namespace Overfull.V64

open Finset
open scoped Classical

theorem minimal_tight_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem) (ten : PlantholtTipnisTen)
    {c : ℝ} (cp : 0 < c) (c1 : c < 1) :
    ∃ lam : ℕ, ∀ {D r : ℕ} (hr : 0 < r), 0 < D → lam*r ≤ D →
      ∀ {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E}, G.Feasible D →
      G.MultiplicityLE r → (r:ℝ)*Fintype.card V ≤ (5-c)*D →
      ∀ S, G.MinimalObstruction D S →
        S.2 = G.inducedEdges S.1 ∧ G.Tight D S.1 ∧ 4 * evenOrder D r hr + 1 ≤ S.1.card := by
  classical
  obtain ⟨lam,claim⟩ := four_old_of_edmonds edmonds ten c cp c1
  refine ⟨lam,?_⟩
  intro D r hr hD large V E _ _ G feasible cap dense S minimal
  have original := minimal.prop
  let K := G.supportedGraph S.1 S.2 original.1
  have bad : ¬ K.Colorable D := fun h =>
    original.2 ((G.colorable_supportedGraph_iff S.1 S.2 original.1 D).mp h)
  have size : (r:ℝ)*Fintype.card S.1 ≤ (5-c)*D := by
    apply le_trans _ dense
    rw [Fintype.card_coe]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast S.1.card_le_univ) (by positivity)
  obtain ⟨⟨X,U,family,desc⟩,lower,_⟩ := claim D r hr hD large S.1 S.2 K
    (G.feasible_supportedGraph _ _ _ feasible) (G.cap_supportedGraph _ _ _ cap) bad size
  have lifted := G.lift_noncolorable_supportedGraph _ _ _ (desc.noncolorable family)
  have sub : (Multigraph.originalVertices S.1 U,Multigraph.originalVertices S.2 (K.inducedEdges U)) ≤ S :=
    ⟨Multigraph.originalVertices_subset ..,Multigraph.originalVertices_subset ..⟩
  have eq := minimal.eq_of_ge lifted sub
  have vertices := congrArg (fun T : Finset V × Finset E => T.1.card) eq
  have edges := congrArg (fun T : Finset V × Finset E => T.2.card) eq
  change S.1.card = (Multigraph.originalVertices S.1 U).card at vertices
  change S.2.card = (Multigraph.originalVertices S.2 (K.inducedEdges U)).card at edges
  rw [Multigraph.originalVertices_card] at vertices edges
  change S.2.card = K.inducedEdgeCount U at edges
  have odd : Odd S.1.card := vertices ▸ desc.2.1.1
  have full : 2*S.2.card = D*(S.1.card-1) := by rw [edges,vertices]; exact desc.2.1.2
  have bound := feasible.2 S.1 odd
  change 2*(G.inducedEdges S.1).card ≤ _ at bound
  have all : S.2 = G.inducedEdges S.1 := eq_of_subset_of_card_le original.1 (by omega)
  rw [Fintype.card_coe] at lower
  exact ⟨all,⟨odd,by rw [all] at full; exact full⟩,lower⟩

end Overfull.V64
