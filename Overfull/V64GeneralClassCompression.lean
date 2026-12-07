import Overfull.V64GeneralClassFibers
import Overfull.V64InteriorColoring

/-! Contract any prescribed four tight sets in a noncolorable induced
shore. The quotient has four block vertices and one for each other vertex. -/

namespace Overfull.V64

open Finset
open scoped Classical

/-- The order-eight coloring theorem of Plantholt cited in Section 11. -/
def PlantholtEight : Prop := ∀ (d : ℕ) (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E),
  Fintype.card V ≤ 8 → G.Feasible d → G.Colorable d

/-- The order-nine theorem of Plantholt and Tipnis as used in Section 11.
The bijection names all nine vertices and preserves every edge multiplicity. -/
def PlantholtTipnisNine : Prop := ∀ (d : ℕ) (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E),
  Fintype.card V = 9 → G.Feasible d → ¬ G.Colorable d →
  ∃ (b : ℕ) (R : Multigraph PetersenVertex (Fin b)) (z : PetersenVertex) (ι : V ≃ {v // v ≠ z}),
    PetersenObstruction R d ∧ ∀ u v, G.multiplicity u v = R.multiplicity (ι u).val (ι v).val

namespace Multigraph

theorem NoncolorableSubgraph.inducedOn {V E : Type*} [Fintype E] {G : Overfull.V64.Multigraph V E}
    {d : ℕ} {S : Finset V × Finset E} (bad : G.NoncolorableSubgraph d S) {T : Finset V} (sub : S.1 ⊆ T) :
    ¬ (G.inducedOn T).Colorable d := by
  rintro ⟨c,proper⟩
  apply bad.2
  have inside (e : S.2) : e.val ∈ G.inducedEdges T := by
    obtain ⟨a,b⟩ := G.mem_inducedEdges.mp (bad.1 e.property)
    exact G.mem_inducedEdges.mpr ⟨sub a,sub b⟩
  let j (e : S.2) : G.inducedEdges T := ⟨e.val,inside e⟩
  refine ⟨fun e => c (j e),?_⟩
  intro v e f he hf same
  have vT : v ∈ T := by
    obtain ⟨a,b⟩ := G.mem_inducedEdges.mp (inside e)
    rcases he with h | h <;> exact h ▸ (by assumption)
  have eq := @proper ⟨v,vT⟩ (j e) (j f) ((G.incident_inducedOn_iff _ _).mpr he)
    ((G.incident_inducedOn_iff _ _).mpr hf) same
  exact Subtype.ext (congrArg (fun x : G.inducedEdges T => x.val) eq)

end Multigraph

theorem prescribed_contraction (fiveTight : FiveTightTheorem) :
    ∃ q₀ : ℕ, ∀ {D r : ℕ} (hr : 0 < r), 0 < D → q₀ ≤ evenOrder D r hr →
    ∀ {V E : Type} [Fintype E] {G : Multigraph V E} (T : Finset V) (X : Fin 4 → Finset V),
    G.Feasible D → G.MultiplicityLE r → G.TightFamily D X → univ.biUnion X ⊆ T →
    (∀ i, (X i).card ≤ 4*evenOrder D r hr-1) → ¬ (G.inducedOn T).Colorable D →
    ∃ π : T → Fin 4 ⊕ ↥(T \ univ.biUnion X : Finset V),
      (∀ i, Multigraph.originalVertices T (Multigraph.vertexFiber π (.inl i)) = X i) ∧
      (∀ w : ↥(T \ univ.biUnion X : Finset V), Multigraph.vertexFiber π (.inr w) = {⟨w.val,(mem_sdiff.mp w.property).1⟩}) ∧
      ((G.inducedOn T).contract π).Feasible D ∧ ¬ ((G.inducedOn T).contract π).Colorable D := by
  classical
  obtain ⟨q₀,_,glue⟩ := contraction_of_tight_sets fiveTight
  refine ⟨q₀,?_⟩
  intro D r hr hd large V E _ G T X feasible cap family sub size bad
  obtain ⟨π,blocks,single⟩ := Multigraph.four_family_projection T X family.2 sub
  let H := G.inducedOn T
  have tight (w) : H.Tight D (Multigraph.vertexFiber π w) := by
    rcases w with i | v
    · apply G.tight_inducedOn
      rw [blocks]
      exact (family.1 i).2
    · rw [single]
      exact H.tight_singleton D _
  obtain ⟨first,second⟩ := glue D r hr hd T _ _ H π (G.feasible_inducedOn feasible T) (G.cap_inducedOn cap T) tight
  have bounded (w) : (Multigraph.vertexFiber π w).card ≤ 4*evenOrder D r hr-1 := by
    rcases w with i | v
    · rw [← Multigraph.originalVertices_card T _,blocks]
      exact size i
    · rw [single,card_singleton]
      have := evenOrder_two_le D hr
      omega
  refine ⟨π,blocks,single,?_,?_⟩
  · convert first.1 using 1
  rintro ⟨c,hc⟩
  obtain ⟨C,proper,_⟩ := (second large bounded).2.1 c hc
  exact bad ⟨C,proper⟩

end Overfull.V64
