import Overfull.V64ReplacementColoring

/-! Restrict a replacement coloring to the labels of the old graph.
The punctured factor graph forces distinct colors at the contracted vertex. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V W E F : Type*} (R : Overfull.V64.Multigraph V E) (L : Overfull.V64.Multigraph W F)
variable [Fintype W] [Fintype E] [Fintype F] (v : V) (z : W)
variable (pairing : R.incidentEdges v ≃ L.incidentEdges z)
local notation "S" => R.replaceVertex L v z pairing

omit [Fintype W] in
theorem regular_of_oneFactorization {d : ℕ} (hL : L.OneFactorization d) : L.Regular d := by
  obtain ⟨a,ha,hit⟩ := hL
  intro w
  simpa only [degree, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_congr (L.factorBoundaryEquiv w a ha hit)

theorem proper_replacement_descent {d : ℕ} (hd : 0 < d) (hL : L.OneFactorization d)
    {c : E ⊕ L.inducedEdges (univ.erase z) → Fin d} (hc : (S).Proper c) :
    R.Proper (c ∘ Sum.inl) := by
  let g := R.insertedLabel L v z pairing
  let a := c ∘ g
  have size (w : W) : Fintype.card (L.incidentEdges w) = Fintype.card (Fin d) := by
    simpa only [degree, Fintype.card_coe, Fintype.card_fin] using L.regular_of_oneFactorization hL w
  have bij (w : W) (hw : w ≠ z) :
      Function.Bijective (fun e : L.incidentEdges w => a e.val) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,size w⟩
    intro e f same
    have inc (e : L.incidentEdges w) : (S).Incident (.inr ⟨w,hw⟩) (g e.val) :=
      (R.right_incident_inserted_iff L v z pairing _ _).mpr (L.mem_incidentEdges.mp e.property)
    exact Subtype.ext (R.insertedLabel_injective L v z pairing (hc (inc e) (inc f) same))
  have even := L.even_order_of_regular_noOverfull hd (L.regular_of_oneFactorization hL)
    (L.noOverfull_of_colorable ⟨hL.choose,hL.choose_spec.1⟩)
  have atz := ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨L.colors_at_last_vertex z even a bij, size z⟩).injective
  have partnered (e : R.incidentEdges v) : g (pairing e).val = .inl e.val := by
    have meets := L.mem_incidentEdges.mp (pairing e).property
    simp only [g, insertedLabel, dite_eq_left meets]
    exact congrArg Sum.inl (congrArg Subtype.val (pairing.symm_apply_apply e))
  intro x e f he hf same
  by_cases xv : x = v
  · subst x
    let i : R.incidentEdges v := ⟨e,R.mem_incidentEdges.mpr he⟩
    let j : R.incidentEdges v := ⟨f,R.mem_incidentEdges.mpr hf⟩
    have eq : a (pairing i).val = a (pairing j).val := by
      simpa only [a, Function.comp_apply, partnered] using same
    exact congrArg Subtype.val (pairing.injective (atz eq))
  · exact Sum.inl.inj (@hc (.inl ⟨x,xv⟩) (.inl e) (.inl f)
      ((R.left_incident_old_iff L v z pairing _ _).mpr he)
      ((R.left_incident_old_iff L v z pairing _ _).mpr hf) same)

theorem colorable_of_replaceVertex {d : ℕ} (hd : 0 < d) (hL : L.OneFactorization d)
    (hS : (S).Colorable d) : R.Colorable d := by
  obtain ⟨c,hc⟩ := hS
  exact ⟨_,R.proper_replacement_descent L v z pairing hd hL hc⟩

theorem oneFactorization_of_replaceVertex {d : ℕ} (hd : 0 < d) (hR : R.Regular d)
    (hL : L.OneFactorization d) (hS : (S).OneFactorization d) : R.OneFactorization d :=
  (R.colorable_iff_oneFactorization_of_regular hR).mp
    (R.colorable_of_replaceVertex L v z pairing hd hL ⟨hS.choose,hS.choose_spec.1⟩)

end Overfull.V64.Multigraph
