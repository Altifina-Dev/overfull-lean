import Overfull.V64SharpReplacementConnectivity

/-! Connectivity of a replacement after deleting a different old vertex. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E W F : Type*} [Fintype V] [Fintype E] (G : Overfull.V64.Multigraph V E)

/-- Connectivity after deleting z expressed on the original labels. -/
theorem deletion_connected_iff (z : V) :
    (G.vertexDeletion z).Connected ↔ (∃ a : V, a ≠ z) ∧
      ∀ P : V → Prop, (∀ e, (G.ends e).1 ≠ z → (G.ends e).2 ≠ z →
        (P (G.ends e).1 ↔ P (G.ends e).2)) → ∀ u v, u ≠ z → v ≠ z → (P u ↔ P v) := by
  classical
  let X := @Finset.erase V (fun _ _ => Classical.propDecidable _) univ z
  have alive (x : V) : x ∈ X ↔ x ≠ z := by simp [X]
  rw [connected_iff_edgePredicates]
  constructor
  · rintro ⟨⟨a⟩,transfer⟩
    refine ⟨⟨a.val,(alive a.val).mp a.property⟩, ?_⟩
    intro P along u v hu hv
    have closed (e : G.inducedEdges X) : P (G.ends e.val).1 ↔ P (G.ends e.val).2 :=
      along _ ((alive _).mp (G.mem_inducedEdges.mp e.property).1)
        ((alive _).mp (G.mem_inducedEdges.mp e.property).2)
    exact transfer (fun y => P y.val) closed ⟨u,(alive u).mpr hu⟩ ⟨v,(alive v).mpr hv⟩
  · rintro ⟨⟨a,ha⟩,transfer⟩
    refine ⟨⟨⟨a,(alive a).mpr ha⟩⟩, ?_⟩
    intro P along u v
    let Q (x : V) := ∀ h : x ∈ X, P ⟨x,h⟩
    have value (a : X) : Q a.val ↔ P a := ⟨fun h => h a.property,fun h _ => h⟩
    have stable (e : E) (ha : (G.ends e).1 ≠ z) (hb : (G.ends e).2 ≠ z) :
        Q (G.ends e).1 ↔ Q (G.ends e).2 := by
      let f : G.inducedEdges X := ⟨e,G.mem_inducedEdges.mpr ⟨(alive _).mpr ha,(alive _).mpr hb⟩⟩
      exact (value _).trans ((along f).trans (value _).symm)
    exact (value u).symm.trans ((transfer Q stable u.val v.val ((alive _).mp u.property)
      ((alive _).mp v.property)).trans (value v))

variable [Fintype W] [Fintype F] (L : Overfull.V64.Multigraph W F)
variable (v : V) (z : W) (pairing : G.incidentEdges v ≃ L.incidentEdges z)

theorem connected_delete_old_replaceVertex (y : {a : V // a ≠ v})
    (base : (G.vertexDeletion y.val).Connected) (block : (L.vertexDeletion z).Connected) :
    ((G.replaceVertex L v z pairing).vertexDeletion (.inl y)).Connected := by
  classical
  let S := G.replaceVertex L v z pairing
  obtain ⟨⟨a,ha⟩,onBlock⟩ := (L.deletion_connected_iff z).mp block
  let w : {u : W // u ≠ z} := ⟨a,ha⟩
  apply (S.deletion_connected_iff (.inl y)).mpr
  refine ⟨⟨.inr w,Sum.inr_ne_inl⟩, ?_⟩
  intro P stable
  let B (b : W) := ∀ hb : b ≠ z, P (.inr ⟨b,hb⟩)
  have value (b : {u : W // u ≠ z}) : B b.val ↔ P (.inr b) :=
    ⟨fun h => h b.property,fun h _ => h⟩
  have internal (f : F) (hp : (L.ends f).1 ≠ z) (hq : (L.ends f).2 ≠ z) :
      B (L.ends f).1 ↔ B (L.ends f).2 := by
    let i : L.inducedEdges (univ.erase z) := ⟨f,L.mem_inducedEdges.mpr ⟨by simp [hp],by simp [hq]⟩⟩
    exact (value _).trans ((stable (.inr i) Sum.inr_ne_inl Sum.inr_ne_inl).trans (value _).symm)
  let Q (a : V) := if h : a = v then P (.inr w) else P (.inl ⟨a,h⟩)
  have compare (a : ReplacementVertex v z) : P a ↔ Q (replacementProjection v z a) := by
    cases a with
    | inl a => simp [Q,replacementProjection,a.property]
    | inr b =>
      have all := onBlock B internal b.val w.val b.property w.property
      exact (value b).symm.trans (by simpa only [Q,replacementProjection,dite_eq_left rfl] using all.trans (value w))
  have survives (a : ReplacementVertex v z) : a ≠ .inl y ↔ replacementProjection v z a ≠ y.val := by
    cases a with
    | inl b => simp [replacementProjection,Subtype.ext_iff]
    | inr _ => simp [replacementProjection,y.property.symm]
  have old (e : E) (a : (G.ends e).1 ≠ y.val) (b : (G.ends e).2 ≠ y.val) :
      Q (G.ends e).1 ↔ Q (G.ends e).2 := by
    have eq := G.project_old_ends L v z pairing e
    have first : replacementProjection v z (S.ends (.inl e)).1 = (G.ends e).1 := congrArg Prod.fst eq
    have second : replacementProjection v z (S.ends (.inl e)).2 = (G.ends e).2 := congrArg Prod.snd eq
    have link := stable (.inl e) ((survives _).mpr (first ▸ a)) ((survives _).mpr (second ▸ b))
    have result := ((compare _).symm.trans link).trans (compare _)
    rwa [first,second] at result
  intro u b hu hb
  have all := ((G.deletion_connected_iff y.val).mp base).2 Q old
  exact (compare u).trans ((all _ _ ((survives _).mp hu) ((survives _).mp hb)).trans (compare b).symm)

end Overfull.V64.Multigraph
