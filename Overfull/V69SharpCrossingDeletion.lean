import Overfull.V69SharpNineColors
import Overfull.V64ContractionGluing

/-! If nine tight colorable interiors are contracted, removing any copy
that survives the contraction makes the graph Δ-colorable. -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64 Overfull.V64.Multigraph
open scoped Classical

variable {V E W : Type} [Fintype V] [Fintype E] [Fintype W]

theorem crossing_deletion (nine : PlantholtTipnisNine) (G : Multigraph V E) (π : V → W)
    {D : ℕ} (size : Fintype.card W = 9) (feasible : G.Feasible D)
    (tight : ∀ w, G.Tight D (vertexFiber π w))
    (interiors : ∀ w, (G.inducedOn (vertexFiber π w)).Colorable D)
    (e : E) (cross : π (G.ends e).1 ≠ π (G.ends e).2) :
    (G.onEdges (univ.erase e)).Colorable D := by
  classical
  let F := (univ : Finset E).erase e
  let J := G.onEdges F
  have tight' (w) : J.Tight D (vertexFiber π w) := by
    refine ⟨(tight w).1,?_⟩
    change 2*(G.onEdges F).inducedEdgeCount _ = _
    rw [G.inducedEdgeCount_onEdges,inter_eq_right.mpr ?_]
    · exact (tight w).2
    · intro f hf
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      rintro rfl
      obtain ⟨u,v⟩ := G.mem_inducedEdges.mp hf
      exact cross ((mem_vertexFiber.mp u).trans (mem_vertexFiber.mp v).symm)
  have fJ := feasible_keep G feasible F
  have fQ := J.feasible_contract π fJ tight'
  have all := (G.feasible_contract π feasible tight).2 univ
    (by rw [card_univ,size]; decide)
  rw [(G.contract π).inducedEdgeCount_univ,card_univ,size] at all
  let embed (f : J.SurvivingEdge π) : G.SurvivingEdge π := ⟨f.val.val,f.property⟩
  have inj : Function.Injective embed := fun a b eq => Subtype.ext (Subtype.ext (congrArg (fun x : G.SurvivingEdge π => x.val) eq))
  have miss : ¬ Function.Surjective embed := by
    intro onto
    obtain ⟨f,eq⟩ := onto ⟨e,cross⟩
    exact (mem_erase.mp f.val.property).1 (congrArg Subtype.val eq)
  have lt := Fintype.card_lt_of_injective_not_surjective embed inj miss
  obtain ⟨c,hc⟩ := nine_colorable nine (J.contract π) size fQ (by omega)
  have localColor (w) : (J.inducedOn (vertexFiber π w)).Colorable D := by
    obtain ⟨C,p⟩ := interiors w
    let j (f : J.inducedEdges (vertexFiber π w)) : G.inducedEdges (vertexFiber π w) :=
      ⟨f.val.val,G.mem_inducedEdges.mpr (J.mem_inducedEdges.mp f.property)⟩
    refine ⟨C ∘ j,?_⟩
    intro v f g hf hg eq
    have same := @p v (j f) (j g) ((G.incident_inducedOn_iff v (j f)).mpr
      ((J.incident_inducedOn_iff v f).mp hf)) ((G.incident_inducedOn_iff v (j g)).mpr
      ((J.incident_inducedOn_iff v g).mp hg)) eq
    exact Subtype.ext (Subtype.ext (congrArg (fun x : G.inducedEdges (vertexFiber π w) => x.val) same))
  obtain ⟨C,p,_⟩ := J.extends_contractColoring π fJ tight' localColor hc
  exact ⟨C,p⟩

end Overfull.V69.Sharp
