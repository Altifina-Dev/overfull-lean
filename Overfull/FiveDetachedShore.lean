import Overfull.FiveFifthShore
import Overfull.FiveShoreLifts
import Overfull.FiveZeroDonor
import Overfull.FiveExceptionalSizes
import Overfull.BoundaryDetachMarks

/-! The positive cut of the four original shores or their complement
supplies the exceptional donor in the actual detached crossing graph. -/

namespace Overfull.BoundaryCrossing

open Finset SimpleGraph FiveActual FiveCorners ContractCircuit ColorCircuits BoundaryApplication BoundaryDetach
open scoped Classical
open private hit_info from Overfull.FiveExceptionalSizes

variable {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (lab : W→L)

omit [Fintype W] [DecidableRel H.Adj] in
theorem exceptional_marks {R : Finset (graph H lab).edgeSet} (X : Exceptional (system H lab) R) :
    ∃ M : L→Finset W, (∀ i,(M i).card≤3) ∧ (∀ i,∀ v∈M i,lab v=i) ∧
      ∀ i,∀ e∈R,∀ v,lab v=i → v∈e.val → v∈M i := by
  classical
  let A := system H lab
  let M (i : L) := (R.filter (incident A i)).image (partAt A i)
  have looplessR (e) (_ : e∈R) := loopless H lab e
  refine ⟨M,?_,?_,?_⟩
  · intro i
    simpa [M,A] using X.at_most_three looplessR (X.order.symm i) id
  · intro i v hv
    obtain ⟨e,hi,rfl⟩ := mem_image.mp hv
    have hit : Hits A (i,partAt A i e) e := by
      by_cases yes : (A.left e).1=i
      · exact Or.inl (Prod.ext yes (by simp [partAt,yes]))
      · exact Or.inr (Prod.ext ((mem_filter.mp hi).2.resolve_left yes) (by simp [partAt,yes]))
    exact ((hits H lab e _).mp hit).1.symm
  · intro i e he v hv hit
    have h := (hits H lab e (i,v)).mpr ⟨hv.symm,hit⟩
    obtain ⟨atI,point⟩ := hit_info (A:=A) looplessR he h
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,atI⟩,point⟩

theorem detached_donor {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (part : Fin n→Option (Fin 4)) {α : ℝ} (data : BoundaryRepairData (d:=d) α G part)
    (D : Plan (boundaryGraph G d part)) (F : Finset D.edges) (component : L→L)
    (base : LabelVertices G d→L) (color : D.Vertex→L)
    (aligned : ∀ x,color x=base (D.parent x))
    (fixed : ∀ v i,initialLabel G part (by decide) v=some i → base v=component i)
    (perm : Function.Bijective component) (large : 12<(1-α)*(d:ℝ))
    (zero : ∀ i : Fin 4,((origExceptional G part component base i).card+labelTarget part (partLabel (by decide) i))%2=0)
    (degree : ∀ v,(D.graph F).degree v≤(boundaryGraph G d part).degree (D.parent v))
    {R : Finset (graph (D.graph F) color).edgeSet} (X : Exceptional (system (D.graph F) color) R)
    {I : Type} [Fintype I] (cs : I→Circuit (system (D.graph F) color))
    (cover : ∀ e : (graph (D.graph F) color).edgeSet,e∈R ∨ ∃ i,e∈(cs i).edges)
    (unique : ∀ i j e,e∈(cs i).edges → e∈(cs j).edges → i=j)
    (dis : ∀ i,Disjoint R.val (cs i).edges) :
    ∃ i, HasDecomposition (system (D.graph F) color) (R.val+(cs i).edges) := by
  classical
  obtain ⟨M,size,here,marks⟩ := exceptional_marks (D.graph F) color X
  let N (q : L) := (M q).image D.parent
  have count (q : L) : (N q).card≤3 := card_image_le.trans (size q)
  have atBase (q : L) (v) (hv : v∈N q) : base v=q := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact (aligned x).symm.trans (here q x hx)
  have leaves (l) : base (.inr l)=component 4 := fixed _ 4 rfl
  obtain ⟨whole,separate,sizes⟩ := original_shores G part component base data large perm.1 fixed zero
  have proper := proper_four_shores (D.graph F) color G part component perm.1 base D.parent aligned degree X
  obtain ⟨q,positive⟩ := singleton_slack G component base perm leaves data.absorb whole separate sizes proper N count atBase
  apply absorb_from_shore (D.graph F) color X cs cover unique dis q (M q) (marks q)
  let W := portion base (atLabel q)
  have pull : portion color (atLabel q)=D.pull W := by
    ext v
    simp only [portion,Plan.pull,mem_filter,mem_univ,true_and,W]
    rw [aligned v]
  dsimp only
  rw [pull]
  let B := graphCutEdges (D.graph F) (D.pull W)
  let A := graphCutEdges (boundaryGraph G d part) W
  have card : B.card=A.card := D.cut_card F W
  have mass := D.marked_cut F W (M q)
  have natMass : (∑ v∈M q,(B.filter fun e=>v∈e).card)≤∑ v∈N q,(A.filter fun e=>v∈e).card := by
    dsimp only [A,B,N]
    convert! mass using 1
    congr! 5
  have mass' : (∑ v∈M q,((B.filter fun e=>v∈e).card:ℤ))≤
      ∑ v∈N q,((A.filter fun e=>v∈e).card:ℤ) := by exact_mod_cast natMass
  change 0<(B.card:ℤ)-2*_
  change 0<(A.card:ℤ)-2*_ at positive
  rw [card]
  linarith

end Overfull.BoundaryCrossing
