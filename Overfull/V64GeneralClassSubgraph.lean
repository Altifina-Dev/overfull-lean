import Overfull.V64GeneralClassConverse

/-! Restrict a multigraph simultaneously to prescribed vertices and
individual edge labels. Minimality is among such pairs under inclusion. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype E] (G : Overfull.V64.Multigraph V E)
variable (U : Finset V) (F : Finset E) (support : F ⊆ G.inducedEdges U)

def supportedGraph : Overfull.V64.Multigraph U F where
  ends e := (⟨(G.ends e.val).1,(G.mem_inducedEdges.mp (support e.property)).1⟩,
      ⟨(G.ends e.val).2,(G.mem_inducedEdges.mp (support e.property)).2⟩)
  loopless e eq := G.loopless e.val (congrArg Subtype.val eq)

local notation "H" => G.supportedGraph U F support

@[simp] theorem incident_supportedGraph (v : U) (e : F) :
    (H).Incident v e ↔ G.Incident v.val e.val := by simp [Incident,supportedGraph,Subtype.ext_iff]

theorem colorable_supportedGraph_iff (d : ℕ) :
    (H).Colorable d ↔ (G.onEdges F).Colorable d := by
  constructor
  · rintro ⟨c,proper⟩
    refine ⟨c,?_⟩
    intro v e f he hf same
    have inside : v ∈ U := by
      obtain ⟨a,b⟩ := G.mem_inducedEdges.mp (support e.property)
      rcases he with h | h <;> exact h ▸ (by assumption)
    exact @proper ⟨v,inside⟩ e f ((G.incident_supportedGraph U F support _ _).mpr he)
      ((G.incident_supportedGraph U F support _ _).mpr hf) same
  · rintro ⟨c,proper⟩
    exact ⟨c,fun {v e f} he hf same => @proper v.val e f
      ((G.incident_supportedGraph U F support _ _).mp he)
      ((G.incident_supportedGraph U F support _ _).mp hf) same⟩

theorem feasible_supportedGraph {d : ℕ} (feasible : G.Feasible d) : (H).Feasible d := by
  constructor
  · intro v
    apply le_trans _ (feasible.1 v.val)
    apply card_le_card_of_injOn (fun e : F => e.val)
    · intro e he
      exact G.mem_incidentEdges.mpr ((G.incident_supportedGraph U F support _ _).mp ((H).mem_incidentEdges.mp he))
    · exact Subtype.val_injective.injOn
  · intro X odd
    have source := feasible.2 (originalVertices U X) (by rwa [originalVertices_card])
    rw [originalVertices_card] at source
    apply le_trans (Nat.mul_le_mul_left 2 _) source
    apply card_le_card_of_injOn (fun e : F => e.val)
    · intro e he
      obtain ⟨a,b⟩ := (H).mem_inducedEdges.mp he
      exact G.mem_inducedEdges.mpr ⟨(mem_originalVertices (u := ((H).ends e).1)).mpr a,
        (mem_originalVertices (u := ((H).ends e).2)).mpr b⟩
    · exact Subtype.val_injective.injOn

theorem cap_supportedGraph {r : ℕ} (cap : G.MultiplicityLE r) : (H).MultiplicityLE r := by
  intro u v
  apply le_trans _ (cap u.val v.val)
  apply card_le_card_of_injOn (fun e : F => e.val)
  · intro e he
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have pair : (H).Joins u v e := (mem_filter.mp he).2
    simpa [Joins,supportedGraph,Prod.ext_iff,Subtype.ext_iff] using pair
  · exact Subtype.val_injective.injOn

/-- A noncolorable pair in the restricted graph is a noncolorable pair of
the original graph, contained in the initially specified subgraph. -/
theorem lift_noncolorable_supportedGraph {d : ℕ} {S : Finset U × Finset F}
    (bad : (H).NoncolorableSubgraph d S) :
    G.NoncolorableSubgraph d (originalVertices U S.1,originalVertices F S.2) := by
  constructor
  · intro e he
    obtain ⟨f,hf,rfl⟩ := mem_map.mp he
    obtain ⟨a,b⟩ := (H).mem_inducedEdges.mp (bad.1 hf)
    exact G.mem_inducedEdges.mpr ⟨(mem_originalVertices (u := ((H).ends f).1)).mpr a,
      (mem_originalVertices (u := ((H).ends f).2)).mpr b⟩
  · rintro ⟨c,proper⟩
    apply bad.2
    let j (e : S.2) : originalVertices F S.2 := ⟨e.val.val,mem_originalVertices.mpr e.property⟩
    refine ⟨fun e => c (j e),?_⟩
    intro v e f he hf same
    have eq := @proper v.val (j e) (j f) ((G.incident_supportedGraph U F support v e.val).mp he)
      ((G.incident_supportedGraph U F support v f.val).mp hf) same
    have sameLabel : e.val.val = f.val.val := congrArg (fun x : originalVertices F S.2 => x.val) eq
    exact Subtype.ext (Subtype.ext sameLabel)

end Overfull.V64.Multigraph
