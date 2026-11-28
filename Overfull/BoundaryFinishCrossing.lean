import Overfull.BoundaryDetachedData
import Overfull.BoundaryUnassign
import Overfull.BoundaryHallReturn
import Overfull.BoundaryComponentCorrection

/-! Finish the recolouring on the original graph from the physical crossing
colouring selected in Steps 3–5. All link restoration and balancing inputs
refer to the detached graph constructed from the original one. -/

namespace Overfull.BoundaryDetach

open Finset SimpleGraph PaletteBounds BoundaryParity BoundaryStars BoundaryRecords BoundaryCrossing
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj] {d : ℕ}
    (part : V→Option (Fin 5)) (U : Finset V) (p : Fin 5→ℕ) {α : ℝ}

private theorem part_eq_filter {W : Type*} [Fintype W] (tag : W→Option (Fin 5)) (i : Fin 5)
    [DecidablePred (fun v => tag v=some i)] :
    originalPart tag i=univ.filter (fun v => tag v=some i) := by
  ext x
  simp only [originalPart,mem_filter,mem_univ,true_and]

/-- Restore the manuscript's original per-colour target after the contracted
crossing graph has been coloured with its adjusted targets. -/
theorem finish_crossing (ex : ∀ v,part v=none ↔ v∈U)
    (ha : 0<α) (tiny : α≤1/4) (threshold : 5≤α*d) (dp : 0<d)
    (size : (U.card:ℝ)≤α*d) (full : ∀ x∈U,J.degree x=d) (low : ∀ x∉U,(J.degree x:ℝ)≤α*d)
    (edges : (J.edgeFinset.card:ℝ)≤α*d^2) (f : J.lineGraph.Coloring (Fin d))
    (degrees : ∀ i,((∑ x∈originalPart part i,J.degree x:ℕ):Bit)=d*(p i:Bit)) :
    let D := largePlan J d part α
    let G := D.graph univ
    let old := part ∘ D.parent
    let U' := U.map (Function.Embedding.inl : V ↪ D.Vertex)
    let S := switchGraph U' (linkWeight G d old) α
    let orig := D.initial univ f
    ∀ (lab : D.Vertex→S.ConnectedComponent)
      (_fixed : ∀ x i,old x=some i → lab x=S.connectedComponentMk i)
      (Q : Finset (Fin d)) (M : ℝ)
      (_bound : ∀ v,((crossingColors orig lab Q v).card:ℝ)≤M)
      (_space : ∀ b : ℕ,(b:ℝ)≤M+41*α*d → 2*b<Q.card)
      (paint : (BoundaryCrossing.graph G lab).lineGraph.Coloring (Fin d)),
      (∀ e,paint e∈Q ↔ orig (BoundaryCrossing.original G lab e)∈Q) →
      (∀ q c,(covered paint (Function.Embedding.refl _) (univ.filter (fun x => lab x=q)) c:Bit)=
        ((univ.filter (fun x => lab x=q ∧ old x=none)).card:Bit)+
          ∑ i∈univ.filter (fun i => S.connectedComponentMk i=q),(p i:Bit)) →
      ∃ g : J.lineGraph.Coloring (Fin d), ∀ i c,
        (covered g (Function.Embedding.refl V) (originalPart part i) c:Bit)=p i := by
  classical
  intro D G old U' S orig lab fixed Q M bound space paint keep adjusted
  obtain ⟨ex',full',low'⟩ := largePlan_degrees part U ex full low
  have su : (U'.card:ℝ)≤α*d := by simpa [U'] using size
  have priv : HasPrivateLarge G d old α := largePlan_private J d part α
  obtain ⟨g,retains⟩ := BoundaryInternal.reinsert G lab old d α U' ex' orig paint Q dp ha.le tiny su full' low'
    priv keep bound space
  have combined := remove_exceptional g paint old S.connectedComponentMk lab fixed p
    (fun x hx => full' x ((ex' x).mp hx)) adjusted retains
  have partEq (i : Fin 5) : originalPart old i = D.pull (originalPart part i) := original_pulled part i
  have rows (i : Fin 5) : ((∑ x∈originalPart old i,G.degree x:ℕ):Bit)=d*(p i:Bit) := by
    rw [partEq,D.degree_sum univ f]
    exact degrees i
  obtain ⟨h,exactPart⟩ := restore_component_targets g old U' ex' dp ha.le (by linarith) su full' low' priv
    (fun i => (p i:Bit)) (fun i => by rw [←part_eq_filter]; exact rows i) combined
  have sameEdges : (G.edgeFinset.card:ℝ)≤α*d^2 := by simpa only [G,D.edge_count] using edges
  obtain ⟨balanced,scores,classes⟩ := balance_classes h old U' ex' full' p exactPart dp sameEdges
  obtain ⟨final,returned⟩ := return_links part threshold (fun v hv => low v (fun vu => hv ((ex v).mpr vu))) balanced classes
  refine ⟨final,?_⟩
  intro i c
  have ret := returned i c
  rw [←part_eq_filter] at ret
  rw [ret,←partEq]
  have score := scores i c
  rw [←part_eq_filter] at score
  exact score

end Overfull.BoundaryDetach
