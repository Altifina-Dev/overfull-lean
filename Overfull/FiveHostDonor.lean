import Overfull.FiveDetachedShore
import Overfull.FiveZeroTargets

/-! The original general or regular order estimate supplies the full
zero-target exception test needed by the physical crossing painting. -/

namespace Overfull.BoundaryCrossing

open Finset SimpleGraph FiveCorners FiveActual ContractCircuit BoundaryApplication BoundaryDetach
open scoped Classical

variable {n d k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (part : Fin n→Option (Fin k))

theorem host_donor {α : ℝ} (h : BoundaryRepairData (d:=d) α G part) (tiny : α≤1/4) (five : 5≤α*d) :
    let J := boundaryGraph G d part
    let tag := initialLabel G part h.parts.2.1
    let D := largePlan J d tag α
    let H := D.graph univ
    let old := tag ∘ D.parent
    ∀ (component : L→L) (lab : D.Vertex→L),
      (∀ x i,old x=some i → lab x=component i) →
      (∀ x,∃ i,(∃ v,old v=some i) ∧ lab x=component i) →
      (∀ s,target old component lab (labelTarget part) s%2=0) →
      ∀ {I : Type} [Fintype I] {F : Finset (graph H lab).edgeSet} (_ : Exceptional (system H lab) F) (cs : I→Circuit (system H lab)),
        (∀ e : (graph H lab).edgeSet,e∈F ∨ ∃ i,e∈(cs i).edges) →
        (∀ i j e,e∈(cs i).edges → e∈(cs j).edges → i=j) →
        (∀ i,Disjoint F.val (cs i).edges) → ∃ i,HasDecomposition (system H lab) (F.val+(cs i).edges) := by
  classical
  intro J tag D H old component lab fixed represented zero I _ F ex cs cover unique dis
  have occupied {i : L} (z : D.Vertex) (hi : old z=some i) : i.val<k ∨ i=4 := by
    change initialLabel G part _ (D.parent z)=some i at hi
    cases eq : D.parent z with
    | inr l => simp [eq,initialLabel] at hi;exact Or.inr hi.symm
    | inl v =>
      cases hv : part v with
      | none => simp [eq,initialLabel,hv] at hi
      | some j =>
        have htag : partLabel h.parts.2.1 j=i := by simpa [eq,initialLabel,hv] using hi
        exact Or.inl (htag ▸ j.isLt)
  have active (e) (_ : e∈F) (q) (atQ : incident (system H lab) q e) :
      ∃ i : L,(i.val<k ∨ i=4) ∧ component i=q := by
    let ends := graphEdgeEnds (graph H lab) e
    have located : ∃ v,lab v=q := atQ.elim (fun hl=>⟨ends.1,hl⟩) (fun hr=>⟨ends.2,hr⟩)
    obtain ⟨v,hv⟩ := located
    obtain ⟨i,⟨z,hz⟩,eq⟩ := represented v
    exact ⟨i,occupied z hz,eq.symm.trans hv⟩
  obtain ⟨eq,perm⟩ := five_original_tags h.parts.2.1 ex component active
  subst k
  let base (v : LabelVertices G d) := lab (.inl v)
  have align := (assigned_pull (J:=J) (d:=d) (α:=α) tag component lab fixed).1
  have strong : 12<(1-α)*(d:ℝ) := by
    have gap := mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg d : (0:ℝ)≤d)
    nlinarith only [gap,five]
  apply detached_donor G part h D univ component base lab align (fun v i hi=>fixed (.inl v) i hi) perm strong
    _ (D.degree_le univ) ex cs cover unique dis
  intro i
  have eq := core_target G part (α:=α) component perm.1 lab i
  exact eq ▸ zero (atLabel (component (partLabel (by decide) i)))

end Overfull.BoundaryCrossing
