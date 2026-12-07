import Overfull.V64BoundaryPairing

/-! Match the boundary colors of independently colored tight interiors
with a given quotient coloring, simultaneously on both ends of each edge. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V W E : Type*} [Fintype V] [Fintype E] (G : Overfull.V64.Multigraph V E) (π : V → W)
local notation "Q" => G.contract π
local notation "B" => vertexFiber π

theorem crosses_vertexFiber_iff (w : W) (e : E) :
    G.Crosses (B w) e ↔ π (G.ends e).1 ≠ π (G.ends e).2 ∧
      (w = π (G.ends e).1 ∨ w = π (G.ends e).2) := by
  rw [G.crosses_iff_ends]
  simp only [mem_vertexFiber]
  grind

/-- Boundary copies of the fiber are precisely the labeled quotient copies
incident with its contracted vertex. -/
noncomputable def fiberBoundaryEquiv (w : W) : G.boundaryEdges (B w) ≃ (Q).incidentEdges w where
  toFun e := by
    have h := (G.crosses_vertexFiber_iff π w _).mp (mem_filter.mp e.property).2
    exact ⟨⟨e.val,h.1⟩,(Q).mem_incidentEdges.mpr h.2⟩
  invFun e := by
    have h := (Q).mem_incidentEdges.mp e.property
    exact ⟨e.val.val,mem_filter.mpr ⟨mem_univ _,(G.crosses_vertexFiber_iff π w _).mpr
      ⟨e.val.property,h⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem internal_fiber (e : E) (h : π (G.ends e).1 = π (G.ends e).2) :
    e ∈ G.inducedEdges (B (π (G.ends e).1)) := by simp [h]

variable {d : ℕ} (p : ∀ w : W, G.BoundaryPairing (vertexFiber π w) d)
variable {C : Type*} (q : G.SurvivingEdge π → C) (σ : W → Fin d → C)

noncomputable def glueLabels (e : E) : C :=
  if h : π (G.ends e).1 ≠ π (G.ends e).2 then q ⟨e,h⟩
  else σ (π (G.ends e).1) ((p (π (G.ends e).1)).inside ⟨e,G.internal_fiber π e (not_ne_iff.mp h)⟩)

theorem glueLabels_surviving (e : G.SurvivingEdge π) :
    G.glueLabels π p q σ e.val = q e := by simp [glueLabels,e.property]

theorem glueLabels_incident
    (agree : ∀ w (a : G.boundaryEdges (B w)),
      σ w ((p w).boundary a) = q ((G.fiberBoundaryEquiv π w) a).val)
    {v : V} {e : E} (inc : G.Incident v e) :
    G.glueLabels π p q σ e = σ (π v) ((p (π v)).palette
      ⟨v,mem_vertexFiber.mpr rfl⟩ ⟨e,G.mem_incidentEdges.mpr inc⟩) := by
  by_cases survives : π (G.ends e).1 ≠ π (G.ends e).2
  · let t : G.SurvivingEdge π := ⟨e,survives⟩
    have qinc : (Q).Incident (π v) t := by
      rcases inc with h | h
      · exact Or.inl (congrArg π h)
      · exact Or.inr (congrArg π h)
    let b := (G.fiberBoundaryEquiv π (π v)).symm ⟨t,(Q).mem_incidentEdges.mpr qinc⟩
    have eq := (p (π v)).boundaryAgreement ⟨v,mem_vertexFiber.mpr rfl⟩ b inc
    exact (G.glueLabels_surviving π p q σ t).trans
      ((agree (π v) b).symm.trans (congrArg (σ (π v)) eq.symm))
  · have same := not_ne_iff.mp survives
    have tag : π v = π (G.ends e).1 := by
      rcases inc with h | h
      · exact congrArg π h
      · exact (congrArg π h).trans same.symm
    have eq (w : W) (hw : π v = w) (a : G.inducedEdges (B w)) (he : a.val = e) :
        σ w ((p w).inside a) = σ (π v) ((p (π v)).palette
          ⟨v,mem_vertexFiber.mpr rfl⟩ ⟨e,G.mem_incidentEdges.mpr inc⟩) := by
      subst w
      obtain ⟨f,hm⟩ := a
      change f = e at he
      subst f
      exact congrArg _ ((p (π v)).interiorAgreement ⟨v,mem_vertexFiber.mpr rfl⟩ ⟨e,hm⟩ inc).symm
    simp only [glueLabels,dite_eq_right survives]
    exact eq _ tag ⟨e,G.internal_fiber π e same⟩ rfl

/-- The extension takes precisely the prescribed colors on all surviving
labels, including edges whose two ends lie in different interiors. -/
theorem extends_contractColoring {d : ℕ} (feasible : G.Feasible d)
    (tight : ∀ w : W, G.Tight d (B w))
    (interiors : ∀ w, (G.inducedOn (B w)).Colorable d)
    {c : G.SurvivingEdge π → Fin d} (hc : (Q).Proper c) :
    ∃ C : E → Fin d, G.Proper C ∧ ∀ e : G.SurvivingEdge π, C e.val = c e := by
  let p (w : W) := Classical.choice (G.exists_boundaryPairing _ feasible (tight w) (interiors w))
  have localMatch (w : W) : ∃ σ : Equiv.Perm (Fin d), ∀ b : G.boundaryEdges (B w),
      σ ((p w).boundary b) = c ((G.fiberBoundaryEquiv π w) b).val := by
    apply Equiv.Perm.exists_extending_pair _ _ (p w).boundary.injective
    intro b a same
    apply (G.fiberBoundaryEquiv π w).injective
    exact Subtype.ext (hc ((Q).mem_incidentEdges.mp ((G.fiberBoundaryEquiv π w) b).property)
      ((Q).mem_incidentEdges.mp ((G.fiberBoundaryEquiv π w) a).property) same)
  choose σ agree using localMatch
  let relabel (w : W) : Fin d → Fin d := σ w
  refine ⟨G.glueLabels π p c relabel,?_,G.glueLabels_surviving π p c relabel⟩
  intro v e f he hf same
  rw [G.glueLabels_incident π p c relabel agree he,G.glueLabels_incident π p c relabel agree hf] at same
  have localEq := ((p (π v)).palette ⟨v,mem_vertexFiber.mpr rfl⟩).injective ((σ _).injective same)
  exact congrArg (fun a : G.incidentEdges v => a.val) localEq

end Overfull.V64.Multigraph
