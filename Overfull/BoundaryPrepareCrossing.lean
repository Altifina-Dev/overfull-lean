import Overfull.BoundaryDetachedData
import Overfull.BoundaryActiveRanges
import Overfull.BoundaryBalanceClasses
import Overfull.BoundaryConstants
import Overfull.FiveClassTargets

/-! Boundary selection and the native cut/coverage hypotheses feeding the
five-label correction, derived from the original graph. -/

namespace Overfull.BoundaryDetach

open Finset SimpleGraph PaletteBounds BalancePaletteCounts KempeSelection BoundaryParity BoundaryStars
    BoundaryRecords BoundaryCrossing
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj] {d : ℕ}
    (part : V→Option (Fin 5)) (U : Finset V) (p : Fin 5→ℕ) {α : ℝ}

theorem prepare_crossing (ex : ∀ v,part v=none ↔ v∈U) (ha : 0<α) (tiny : α≤1/4)
    (big : 8≤d) (threshold : 8*moveLoss 500000*(800^500000)≤d)
    (num : ∀ r q b : ℕ,d≤r*(4*800^500000) → r≤3*q →
      (b:ℝ)≤max ((r:ℝ)/100) (10001*α*d)+500000+41*α*d+1000 → 2*b<q ∧ 20*b+31<q)
    (size : (U.card:ℝ)≤α*d) (full : ∀ x∈U,J.degree x=d) (low : ∀ x∉U,(J.degree x:ℝ)≤α*d)
    (f : J.lineGraph.Coloring (Fin d)) (bad : Finset (Fin d)) (few : bad.card≤2)
    (columns : ∀ i c,c∉bad → (covered f (Function.Embedding.refl V) (originalPart part i) c:Bit)=p i)
    (rows : ∀ i,((∑ x∈originalPart part i,J.degree x:ℕ):Bit)=d*(p i:Bit))
    (cuts : ∀ (T : Finset V) (I : Finset (Fin 5)), (∀ v∈T,part v=none) →
      let B := graphCutEdges J (unionParts part T I)
      ((T.card+∑ i∈I,p i)%2=1 → d≤B.card) ∧
      ((T.card+∑ i∈I,p i)%2=0 → ∀ v,2*(B.filter (fun e=>v∈e)).card≤B.card)) :
    let D := largePlan J d part α
    let G := D.graph univ
    let old := part ∘ D.parent
    let U' := U.map (Function.Embedding.inl : V ↪ D.Vertex)
    let S := switchGraph U' (linkWeight G d old) α
    let orig := D.initial univ f
    ∃ (lab : D.Vertex→S.ConnectedComponent) (R : Finset (Fin d)),
      Disjoint R bad ∧ d≤R.card*(4*800^500000) ∧
      (∀ v i,old v=some i → lab v=S.connectedComponentMk i) ∧
      (∀ v,∃ i,(∃ w,old w=some i) ∧ lab v=S.connectedComponentMk i) ∧
      (∀ v,((crossingColors orig lab R v).card:ℝ)≤max ((R.card:ℝ)/100) (10001*α*d)+500000) ∧
      (∀ s, (graphCutEdges G (portion lab s)).card%2=(d*target old S.connectedComponentMk lab p s)%2) ∧
      (∀ s, let B := graphCutEdges G (portion lab s)
        ((target old S.connectedComponentMk lab p s)%2=1 → d≤B.card) ∧
        ((target old S.connectedComponentMk lab p s)%2=0 → ∀ v,2*(B.filter (fun e=>v∈e)).card≤B.card)) ∧
      ∀ c,c∉bad → ∀ s, (RepairClasses.cut (system G lab) (selected G lab orig {c}).val s).card%2 =
        (target old S.connectedComponentMk lab p s)%2 := by
  classical
  intro D G old U' S orig
  obtain ⟨ex',full',low'⟩ := largePlan_degrees part U ex full low
  have su : (U'.card:ℝ)≤α*d := by simpa [U'] using size
  obtain ⟨lab,R,avoid,dense,fixed,cap⟩ := prepare_classes old U' ex' ha (by linarith only [tiny]) su full' low' orig bad few big threshold
  have live := active_ranges orig old U' ex' lab S.connectedComponentMk fixed full' R (fun u _ => by
    have norm : (((crossingColors orig lab R u).card+U'.card:ℕ):ℝ) ≤
        max ((R.card:ℝ)/100) (10001*α*d)+500000+41*α*d+1000 := by
      push_cast
      nlinarith only [cap u,su,mul_nonneg ha.le (Nat.cast_nonneg d (α:=ℝ))]
    have triple : R.card≤3*R.card := (Nat.one_mul R.card).symm.le.trans (Nat.mul_le_mul_right R.card (by decide : 1≤3))
    have strict := (num R.card R.card _ dense triple norm).1
    exact (show ∀ m k : ℕ,2*m<k → m<k from by omega) _ _ strict)
  have degree (i : Fin 5) : (∑ x∈originalPart old i,G.degree x)%2=(d*p i)%2 := by
    rw [original_pulled part i,D.degree_sum univ f]
    apply bits.mp
    simpa only [Nat.cast_mul] using rows i
  have coveredPart (c : Fin d) (good : c∉bad) (i : Fin 5) :
      ((originalPart old i).filter (fun x => hit orig x c)).card%2=p i%2 := by
    have eq := bits.mp (columns i c good)
    rw [←D.initial_covered univ f] at eq
    rw [←original_pulled part i] at eq
    simpa only [covered,Function.Embedding.refl_apply,hit_iff_endpoint] using eq
  refine ⟨lab,R,avoid,dense,fixed,live,cap,?_,?_,?_⟩
  · exact assigned_degree_parity old S.connectedComponentMk lab fixed G p d (fun x h => full' x ((ex' x).mp h)) degree
  · exact assigned_cut_tests old S.connectedComponentMk lab fixed G p d (largePlan_cuts part p cuts)
  · intro c good
    apply unmarked_target G lab old S.connectedComponentMk fixed orig c p _ (coveredPart c good)
    intro v hv
    obtain ⟨w,vw,paint⟩ := saturated_neighbor orig (full' v ((ex' v).mp hv)) c
    exact ⟨⟨s(v,w),vw⟩,Sym2.mem_mk_left ..,paint⟩

end Overfull.BoundaryDetach
