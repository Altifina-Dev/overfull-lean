import Overfull.V64RegularCompletion
import Overfull.V64FiveTightStatement
import Overfull.V64ContractionMatchings
import Overfull.V64ApplicationsPetersen
import Overfull.V64SharpDeletionCounts

/-! Lemma 8.2(1): the coloring of the interiors of tight odd sets, from
Lemma 7.2 and Theorem 6.1, and the resulting statement on contractions. -/

namespace Overfull.V64

open Finset
open scoped Classical

namespace Multigraph

variable {V E : Type*} [Fintype E] (G : Multigraph V E)

/-- An induced subgraph of a feasible multigraph is feasible. -/
theorem feasible_inducedOn {D : ℕ} (feasible : G.Feasible D) (X : Finset V) :
    (G.inducedOn X).Feasible D := by
  refine ⟨fun x => (G.degree_inducedOn_le X x).trans (feasible.1 x.val),fun Y odd => ?_⟩
  rw [G.inducedEdgeCount_inducedOn X Y,← originalVertices_card X Y]
  exact feasible.2 _ (by rw [originalVertices_card]; exact odd)

/-- An induced subgraph inherits the multiplicity bound. -/
theorem cap_inducedOn {r : ℕ} (cap : G.MultiplicityLE r) (X : Finset V) :
    (G.inducedOn X).MultiplicityLE r := fun a b =>
  (G.multiplicity_inducedOn X a b).le.trans (cap a.val b.val)

/-- The subgraph induced by a tight odd set has total deficiency `Δ`. -/
theorem deficiency_inducedOn_of_tight {D : ℕ} (feasible : G.Feasible D) {X : Finset V}
    (tight : G.Tight D X) : (G.inducedOn X).deficiency D = D := by
  have total := deficiency_add_twice_edges (G.feasible_inducedOn feasible X)
  have edges : Fintype.card (G.inducedEdges X) = G.inducedEdgeCount X := Fintype.card_coe _
  have order : (G.inducedOn X).order = X.card := Fintype.card_coe X
  rw [edges,order,tight.2] at total
  obtain ⟨m,hm⟩ : ∃ m, X.card = m+1 := ⟨X.card-1,by have := tight.1.pos; omega⟩
  rw [hm,Nat.add_sub_cancel,add_mul,one_mul,Nat.mul_comm D m] at total
  omega

/-- A set with at most one vertex induces no edge copies. -/
theorem colorable_inducedOn_of_card_le_one {D : ℕ} (hD : 0 < D) {X : Finset V}
    (one : X.card ≤ 1) : (G.inducedOn X).Colorable D := by
  refine ⟨fun _ => ⟨0,hD⟩,fun v e f _ _ _ => ?_⟩
  have ends := G.mem_inducedEdges.mp e.property
  exact absurd (card_le_one.mp one _ ends.1 _ ends.2) (G.loopless e.val)

end Multigraph

/-- The interior coloring in Lemma 8.2(1). For `q ≥ q₀`, the subgraph
induced by a nontrivial tight odd set of at most `4q-1` vertices has an edge
`Δ`-coloring. Lemma 7.2 completes it with `q-1` new vertices. Theorem 6.1
gives a 1-factorization of the completion, because five tight odd sets and
five further vertices need at least `5q` vertices. -/
theorem interior_colorable (fiveTight : FiveTightTheorem) :
    ∃ q₀ : ℕ, 100 ≤ q₀ ∧ ∀ (D r : ℕ) (hr : 0 < r), 0 < D → q₀ ≤ evenOrder D r hr →
      ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E), G.Feasible D →
        G.MultiplicityLE r → ∀ X : Finset V, 3 ≤ X.card → G.Tight D X →
          X.card ≤ 4 * evenOrder D r hr - 1 → (G.inducedOn X).Colorable D := by
  obtain ⟨N₀,_,structural⟩ := fiveTight (1/2) (by norm_num) (by norm_num)
  obtain ⟨lam₀,complete⟩ := regular_completion
  refine ⟨max 100 N₀,le_max_left _ _,?_⟩
  intro D r hr hD large V E _ _ G feasible cap X three tight small
  have q100 : 100 ≤ evenOrder D r hr := (le_max_left _ _).trans large
  have qN : N₀ ≤ evenOrder D r hr := (le_max_right _ _).trans large
  obtain ⟨b,hb⟩ := evenOrder_even D hr
  obtain ⟨a,ha⟩ := tight.1
  have lower : evenOrder D r hr - 1 ≤ X.card :=
    tight_card_lower hr (by omega) tight.1 tight.2.symm (G.twice_inducedEdgeCount_le cap X)
  have oddX : ¬ Even (Fintype.card X) := by
    rw [Fintype.card_coe,Nat.not_even_iff_odd]
    exact tight.1
  have new : completionOrder D r hr (Fintype.card X) = evenOrder D r hr - 1 := by
    unfold completionOrder
    rw [ite_eq_right oddX]
  have deficit : (G.inducedOn X).deficiency D ≤
      completionOrder D r hr (Fintype.card X) * D := by
    rw [new,G.deficiency_inducedOn_of_tight feasible tight]
    exact Nat.le_mul_of_pos_left D (by omega)
  obtain ⟨V',E',instV,instE,H,Y,induced,count,reg,Hfeasible,Hcap,_,_⟩ :=
    complete D r hr hD q100 X (G.inducedEdges X) (G.inducedOn X)
      (G.feasible_inducedOn feasible X) (G.cap_inducedOn cap X) deficit
  rw [new] at count
  obtain ⟨i,j,eq⟩ := induced
  have old : Y.card = X.card := by
    rw [← Fintype.card_coe Y,← Fintype.card_coe X]
    exact (Fintype.card_congr i).symm
  have order : Fintype.card V' = X.card + (evenOrder D r hr - 1) := by
    rw [← card_add_card_compl Y,old,count]
  have even : Even (Fintype.card V') := ⟨a+b,by omega⟩
  have upper : Fintype.card V' + 2 ≤ 5 * evenOrder D r hr := by omega
  have factor : H.OneFactorization D := by
    by_contra bad
    have pred := evenOrder_predecessor D hr
    have scaled := Nat.mul_le_mul_right r q100
    have wide := Nat.mul_le_mul_left r upper
    have twice : 2 * (r * Fintype.card V') ≤ 11 * D := by nlinarith only [pred,scaled,wide]
    have dense : (r:ℝ) * Fintype.card V' ≤ (6 - (1/2:ℝ)) * D := by
      have real : (2:ℝ) * (r * Fintype.card V') ≤ 11 * D := by exact_mod_cast twice
      linarith
    obtain ⟨Z,family,five⟩ := structural D r V' E' H hr hD (by omega) even reg Hfeasible Hcap
      dense bad
    have fit := five_tight_order hr Hcap family five
    omega
  have colored := H.colorable_inducedOn
    ((H.colorable_iff_oneFactorization_of_regular reg).mpr factor) Y
  rw [← eq] at colored
  exact ((G.inducedOn X).reindex_colorable i j).mp colored

/-- Lemma 8.2(1), given Theorem 6.1. The tight odd sets are
the fibers of `π`, and the vertices outside them are its singleton fibers.
The contraction is feasible with the same total deficiency, and colorings
descend. For `q ≥ q₀` and fibers of at most `4q-1` vertices, the interiors
are colorable, every coloring of the contraction extends, and in the regular
case perfect matchings have a fixed lift. -/
theorem contraction_of_tight_sets (fiveTight : FiveTightTheorem) :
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
          (G.Regular D → Nonempty (G.MatchingLift π))) := by
  obtain ⟨q₀,big,interior⟩ := interior_colorable fiveTight
  refine ⟨q₀,by omega,?_⟩
  intro D r hr hD V W E _ _ _ G π feasible cap tight
  refine ⟨⟨G.feasible_contract π feasible tight,G.deficiency_contract π feasible tight,
    fun c hc => G.proper_contract hc π (fun w _ => tight w)⟩,?_⟩
  intro large small
  have interiors : ∀ w, (G.inducedOn (Multigraph.vertexFiber π w)).Colorable D := by
    intro w
    by_cases one : (Multigraph.vertexFiber π w).card ≤ 1
    · exact G.colorable_inducedOn_of_card_le_one hD one
    · obtain ⟨a,ha⟩ := (tight w).1
      exact interior D r hr hD large V E G feasible cap _ (by omega) (tight w) (small w)
  exact ⟨interiors,fun c hc => G.extends_contractColoring π feasible tight interiors hc,
    fun reg => G.exists_matchingLift π feasible reg tight interiors⟩

end Overfull.V64
