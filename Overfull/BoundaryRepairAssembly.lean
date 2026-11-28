import Overfull.BoundaryUnionCuts
import Overfull.BoundaryParityReturn
import Overfull.BoundaryOriginalData
import Overfull.BoundaryPrepareCrossing
import Overfull.BoundaryFinishCrossing
import Overfull.BoundaryExtraBudget

/-! The common boundary parity theorem after native physical correction of
the prepared crossing graph. -/

namespace Overfull.BoundaryApplication

open Finset SimpleGraph PaletteBounds BoundaryParity BoundaryRecords BoundaryDetach BoundaryCrossing
open scoped Classical

set_option exponentiation.threshold 500000 in
/-- Correct the original boundary by preparing the detached five labels,
recolouring their selected crossing classes, and restoring all original edges.
The middle operation receives the degree, base cut, and initial parity
properties proved directly from the boundary hypotheses. -/
theorem correct_of_crossing
    (physical : ∀ {n d k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (part : Fin n→Option (Fin k)) {α : ℝ} (h : BoundaryRepairData (d:=d) α G part),
      0<α → α≤1/4 → 5≤α*d →
      let J := boundaryGraph G d part
      let tag := initialLabel G (d:=d) part h.parts.2.1
      let p := labelTarget part
      let U := initialHubs G part d
      let D := largePlan J d tag α
      let H := D.graph univ
      let old := tag ∘ D.parent
      let U' := U.map (Function.Embedding.inl : _ ↪ D.Vertex)
      let S := switchGraph U' (linkWeight H d old) α
      ∀ (f : J.lineGraph.Coloring (Fin d)) (bad R : Finset (Fin d)) (lab : D.Vertex→S.ConnectedComponent),
        let orig := D.initial univ f
        bad.card≤2 → Disjoint R bad → d≤R.card*(4*800^500000) →
        (∀ q b : ℕ,R.card≤3*q → (b:ℝ)≤max ((R.card:ℝ)/100) (10001*α*d)+500000+41*α*d+1000 →
          20*b+31<q) →
        (∀ x i,old x=some i → lab x=S.connectedComponentMk i) →
        (∀ x,∃ i,(∃ v,old v=some i) ∧ lab x=S.connectedComponentMk i) →
        (∀ x,((crossingColors orig lab R x).card:ℝ)≤max ((R.card:ℝ)/100) (10001*α*d)+500000) →
        (∀ s,(graphCutEdges H (portion lab s)).card%2=(d*target old S.connectedComponentMk lab p s)%2) →
        (∀ s,let B := graphCutEdges H (portion lab s)
          ((target old S.connectedComponentMk lab p s)%2=1 → d≤B.card) ∧
          ((target old S.connectedComponentMk lab p s)%2=0 → ∀ v,2*(B.filter (fun e=>v∈e)).card≤B.card)) →
        (∀ c,c∉bad → ∀ s,(RepairClasses.cut (system H lab) (selected H lab orig {c}).val s).card%2 =
          (target old S.connectedComponentMk lab p s)%2) →
        ∃ (Q : Finset (Fin d)) (s : ℕ) (g : (BoundaryCrossing.graph H lab).lineGraph.Coloring (Fin d)),
          R.card≤3*s ∧ s≤Q.card ∧ (Q\R).card≤33 ∧
          (∀ e,g e∈Q ↔ orig (BoundaryCrossing.original H lab e)∈Q) ∧
          ∀ q c,(covered g (Function.Embedding.refl _) (univ.filter (fun v => lab v=q)) c:Bit)=
            ((univ.filter (fun x => lab x=q ∧ old x=none)).card:Bit) +
              ∑ i∈univ.filter (fun i => S.connectedComponentMk i=q),(p i:Bit)) :
    CorrectBoundaryParity := by
  obtain ⟨α,D0,ha,tiny,numbers⟩ := boundary_constants
  refine ⟨α,D0,ha,by linarith only [tiny],?_⟩
  intro n d k G _ part big h
  obtain ⟨minimum,threshold,five,num⟩ := numbers d big
  let J := boundaryGraph G d part
  let U := initialHubs G part d
  let tag := initialLabel G (d:=d) part h.parts.2.1
  let p := labelTarget part
  obtain ⟨ex,size,full,low⟩ := hub_data G part h
  obtain ⟨f,bad,few,_,columns,rows⟩ := initial_labels G part h
  have correspond (i : Fin 5) : originalPart tag i=labelSet G part h.parts.2.1 i := by
    ext x
    simp only [originalPart,labelSet,tag,mem_filter,mem_univ,true_and]
  simp_rw [←correspond] at columns rows
  let D := largePlan J d tag α
  obtain ⟨lab,R,avoid,dense,fixed,live,cap,oddEven,cuts,unmarked⟩ :=
    prepare_crossing tag U p ex ha tiny minimum threshold num size full low f bad few columns rows (fun T I exT => by
      have before := union_cut_tests G part h T I exT
      exact ⟨before.1,fun ev v => by
        convert before.2 ev v using 3⟩)
  obtain ⟨Q,s,paint,pairing,enough,extra,keep,targets⟩ := physical G part h ha tiny five f bad R lab few avoid dense
    (fun q b rq hb => (num R.card q b dense rq hb).2) fixed live cap oddEven (fun s =>
      ⟨(cuts s).1,fun ev v => by
        convert (cuts s).2 ev v using 3
        ext e
        simp only [tag,graphCutEdges,mem_filter,mem_edgeFinset]⟩) unmarked
  obtain ⟨after,space⟩ := eligible_space (D.initial univ f) lab R Q dense pairing enough extra cap num
  obtain ⟨final,correct⟩ := finish_crossing tag U p ex ha tiny five (lt_of_lt_of_le (by decide : 0<8) minimum)
    size full low h.edges f rows lab fixed Q _ after space paint keep targets
  exact ⟨final,even_missing_of_label_targets G part h.parts.2.1 final (fun i c => by rw [←correspond]; exact correct i c)⟩

end Overfull.BoundaryApplication
