import Overfull.V64VertexReplacement
import Overfull.V64ApplicationsCritical

/-! Connectivity under vertex replacement, via predicates constant along edges. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype E] (G : Overfull.V64.Multigraph V E)

theorem not_crosses_iff_ends (X : Finset V) (e : E) :
    ¬ G.Crosses X e ↔ ((G.ends e).1 ∈ X ↔ (G.ends e).2 ∈ X) := by
  have hit : (∃ x ∈ X, G.Incident x e) ↔ (G.ends e).1 ∈ X ∨ (G.ends e).2 ∈ X := by
    constructor
    · rintro ⟨x,hx,h | h⟩
      · exact Or.inl (h ▸ hx)
      · exact Or.inr (h ▸ hx)
    · rintro (a | b)
      · exact ⟨_, a, Or.inl rfl⟩
      · exact ⟨_, b, Or.inr rfl⟩
  rw [Crosses, hit, G.mem_inducedEdges]
  tauto

variable [Fintype V]

theorem connected_iff_edgePredicates :
    G.Connected ↔ Nonempty V ∧ ∀ P : V → Prop,
      (∀ e, P (G.ends e).1 ↔ P (G.ends e).2) → ∀ u v, P u ↔ P v := by
  classical
  constructor
  · rintro ⟨inh, connected⟩
    refine ⟨inh, ?_⟩
    intro P closed
    let X := univ.filter P
    have mem (x : V) : x ∈ X ↔ P x := by simp [X]
    have transmit (u v : V) (hu : P u) : P v := by
      by_contra hv
      have proper : X ≠ univ := fun eq => hv ((mem v).mp (eq ▸ mem_univ v))
      obtain ⟨e, crossing⟩ := connected X ⟨u,(mem u).mpr hu⟩ proper
      exact (G.not_crosses_iff_ends X e).mpr ((mem _).trans ((closed e).trans (mem _).symm)) crossing
    exact fun u v => ⟨transmit u v,transmit v u⟩
  · rintro ⟨inh, transmit⟩
    refine ⟨inh, ?_⟩
    intro X live proper
    by_contra no
    have closed := transmit (· ∈ X) (fun e => (G.not_crosses_iff_ends X e).mp (fun h => no ⟨e,h⟩))
    obtain ⟨u,hu⟩ := live
    exact proper (eq_univ_of_forall (fun v => (closed u v).mp hu))

variable {W F : Type*} [Fintype W] [Fintype F]
variable (L : Overfull.V64.Multigraph W F) (v : V) (z : W)
variable (pairing : G.incidentEdges v ≃ L.incidentEdges z)

/-- Inserting a connected punctured block at a vertex of a connected graph
preserves connectivity, for every bijection of boundary edge copies. -/
theorem connected_replaceVertex (base : G.Connected) (block : (L.vertexDeletion z).Connected) :
    (G.replaceVertex L v z pairing).Connected := by
  classical
  let S := G.replaceVertex L v z pairing
  let put (y : ↥((univ : Finset W).erase z)) : ReplacementVertex v z :=
    .inr ⟨y.val,(mem_erase.mp y.property).1⟩
  obtain ⟨⟨root⟩, onBlock⟩ := (connected_iff_edgePredicates _).mp block
  apply (connected_iff_edgePredicates S).mpr
  refine ⟨⟨put root⟩, ?_⟩
  intro P stable
  have right := onBlock (fun y => P (put y)) (fun e => stable (.inr e))
  let Q (x : V) : Prop := if h : x = v then P (put root) else P (.inl ⟨x,h⟩)
  have compare (x : ReplacementVertex v z) : P x ↔ Q (replacementProjection v z x) := by
    cases x with
    | inl a => simp [Q, replacementProjection, a.property]
    | inr a =>
      have hx : a.val ∈ (univ : Finset W).erase z := mem_erase.mpr ⟨a.property,mem_univ _⟩
      simpa only [Q, replacementProjection, dite_eq_left rfl] using right ⟨a.val,hx⟩ root
  have old (e : E) : Q (G.ends e).1 ↔ Q (G.ends e).2 := by
    have eq := G.project_old_ends L v z pairing e
    have p := ((compare (S.ends (.inl e)).1).symm.trans (stable (.inl e))).trans
      (compare (S.ends (.inl e)).2)
    exact (congrArg Prod.fst eq) ▸ (congrArg Prod.snd eq) ▸ p
  have all := ((connected_iff_edgePredicates G).mp base).2 Q old
  exact fun a b => (compare a).trans ((all _ _).trans (compare b).symm)

end Overfull.V64.Multigraph
