import Overfull.V69CoverFan

/-! The critical neighbor degree constraint in Lemma 13.4, counting
physical copies at the center even when several have the same neighbor. -/

namespace Overfull.V69.Cover

open Finset Overfull.V64 Overfull.V64.Kempe
open scoped Classical

variable {V E : Type*} [Fintype E] {G : Multigraph V E} {D : ℕ}

noncomputable def used (f : Coloring G (Fin D)) (y : V) := (G.incidentEdges y).image f.toFun

theorem mem_used (f : Coloring G (Fin D)) (y : V) (a : Fin D) :
    a ∈ used f y ↔ hit f y a := by
  simp [used,hit]

theorem card_used (f : Coloring G (Fin D)) (y : V) : (used f y).card = G.degree y := by
  apply card_image_of_injOn
  intro i hi j hj eq
  exact f.proper (G.mem_incidentEdges.mp hi) (G.mem_incidentEdges.mp hj) eq

private theorem degree_without (e : E) (y : V) :
    (G.onEdges (univ.erase e)).degree y = ((G.incidentEdges y).erase e).card := by
  rw [G.degree_onEdges]
  congr 1
  ext i
  simp [and_comm]

variable [Fintype V]

theorem critical_degree {x v : V} (e : E) (hx : G.Incident x e) (hv : G.Incident v e) (ne : x ≠ v)
    (bound : ∀ y, G.degree y ≤ D) (bad : ¬G.Colorable D)
    (without : (G.onEdges (univ.erase e)).Colorable D) :
    D-G.degree v+1 ≤ ((G.incidentEdges x).filter (fun k => D-G.degree v+1 ≤
      G.degree (G.otherEnd x k))).card := by
  let J := G.onEdges (univ.erase e)
  obtain ⟨col,proper⟩ := without
  let f : Coloring J (Fin D) := ⟨col,proper⟩
  let missing (y : V) := (univ : Finset (Fin D)) \ used f y
  have count (y : V) (hy : G.Incident y e) : (missing y).card = D-G.degree y+1 := by
    have positive : 0 < G.degree y := card_pos.mpr ⟨e,G.mem_incidentEdges.mpr hy⟩
    have limit := bound y
    have deg := degree_without (G := G) e y
    rw [card_erase_of_mem (G.mem_incidentEdges.mpr hy)] at deg
    simp only [missing,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_used]
    change D-(G.onEdges (univ.erase e)).degree y = _
    change (G.onEdges (univ.erase e)).degree y = G.degree y-1 at deg
    omega
  have notHit {y : V} {a : Fin D} (h : a ∈ missing y) : ¬hit f y a :=
    fun ha => (mem_sdiff.mp h).2 ((mem_used f y a).mpr ha)
  have nonempty : (missing x).Nonempty := card_pos.mp (by rw [count x hx]; omega)
  obtain ⟨b,hb⟩ := nonempty
  have choose (a : missing v) : ∃ q, J.Incident x q ∧ f q = a.val := by
    by_contra absent
    exact bad (fill_from_ends e hx hv ne f absent (notHit a.property))
  choose edge atX value using choose
  rw [←count v hv]
  let good := (G.incidentEdges x).filter (fun k => D-G.degree v+1 ≤ G.degree (G.otherEnd x k))
  have maps (a : missing v) : (edge a).val ∈ good := by
    refine mem_filter.mpr ⟨G.mem_incidentEdges.mpr (atX a),?_⟩
    let w := J.otherEnd x (edge a)
    have hits := fan_missing_hits e hx hv ne bad f (edge a) (atX a) (value a)
      (notHit a.property) (notHit hb)
    have sub : missing v ⊆ used f w := fun c hc => (mem_used f w c).mpr (hits c (notHit hc))
    have pack := card_le_card sub
    rw [count v hv,card_used] at pack
    have deg := degree_without (G := G) e w
    have le : J.degree w ≤ G.degree w := deg.le.trans (card_le_card (erase_subset ..))
    exact pack.trans le
  let code (a : missing v) : good := ⟨(edge a).val,maps a⟩
  have inj : Function.Injective code := by
    intro a c h
    have eq : edge a = edge c := Subtype.ext (congrArg (fun z : good => z.val) h)
    exact Subtype.ext ((value a).symm.trans ((congrArg f.toFun eq).trans (value c)))
  have h := Fintype.card_le_of_injective code inj
  simpa only [Fintype.card_coe,good,count v hv] using h

end Overfull.V69.Cover
