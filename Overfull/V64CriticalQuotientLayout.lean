import Overfull.V64CriticalQuotientCopies
import Overfull.V64SimpleCriticalFibers

/-! The inherited quotient layout on the physical crossing copies, and
the number of colors unpaired with a crossing copy in each surviving fiber. -/

namespace Overfull.V64.Multigraph

open Finset PetersenWeights OutsideAttachments CriticalPetersen
open scoped Classical

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
variable {G : Multigraph V E} {R : Multigraph PetersenVertex F} {d : ℕ} {z : PetersenVertex}
variable (Q : OutsideQuotient G (R := R) d univ z)

theorem OutsideQuotient.boundary_deficit (f : G.Feasible d) (obs : PetersenObstruction R d) (w : PetersenVertex)
    (ne : w ≠ z) : d-(G.boundaryEdges (vertexFiber Q.project w)).card = R.multiplicity z w := by
  let B := vertexFiber Q.project w
  have tight := Q.tight w ne
  have cut := G.sum_degree_shore B
  have total : (∑ v ∈ B, (d-G.degree v)) + ∑ v ∈ B, G.degree v = B.card*d := by
    rw [← sum_add_distrib]
    simp [Nat.sub_add_cancel (f.1 _)]
  rw [cut] at total
  have each : ∑ v ∈ B, (d-G.degree v) = R.multiplicity z w := Q.fiber_deficiency f obs ne
  have count : 2*G.inducedEdgeCount B = d*(B.card-1) := tight.2
  have pos : 0 < B.card := tight.1.pos
  have book : B.card*d = d*(B.card-1)+d := by
    rw [← Nat.mul_add_one,show B.card-1+1 = B.card by omega,Nat.mul_comm]
  change d-(G.boundaryEdges B).card = _
  rw [book,each,count] at total
  omega

theorem OutsideQuotient.crossing_layout (obs : PetersenObstruction R d) :
    ∃ L : Layout (G.contract Q.project), ∀ e, surviving z (L.slot e) := by
  let K := G.contract Q.project
  let full := layoutOfSupport obs.2.2.1
  have same (e : G.SurvivingEdge Q.project) : K.multiplicity (K.ends e).1 (K.ends e).2 =
      R.multiplicity (K.ends e).1 (K.ends e).2 :=
    Q.pairs _ _ (Q.no_deleted_image _) (Q.no_deleted_image _)
  have pres (e : G.SurvivingEdge Q.project) : ∃ p, Presents p (K.ends e).1 (K.ends e).2 := by
    have pos : 0 < K.multiplicity (K.ends e).1 (K.ends e).2 :=
      card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩
    rw [same] at pos
    obtain ⟨g,hg⟩ := card_pos.mp pos
    have join : R.Joins (K.ends e).1 (K.ends e).2 g := (mem_filter.mp hg).2
    have old := full.presents g
    refine ⟨full.slot g,?_⟩
    rcases join with eq | eq <;> rcases old with h | h <;> rw [eq] at h <;> first | exact Or.inl h | exact Or.inr h
  choose slot presents using pres
  refine ⟨⟨slot,presents⟩,?_⟩
  intro e
  have a : (K.ends e).1 ≠ z := Q.no_deleted_image _
  have b : (K.ends e).2 ≠ z := Q.no_deleted_image _
  change (PetersenWeights.ends (slot e)).1 ≠ z ∧ (PetersenWeights.ends (slot e)).2 ≠ z
  rcases presents e with h | h <;> simp [h,a,b]

theorem deleted_slot_weight (R : Multigraph PetersenVertex F) (z : PetersenVertex) (i : Fin 3) :
    R.multiplicity z (neighbor z i) = R.multiplicity (PetersenWeights.ends (around z i)).1 (PetersenWeights.ends (around z i)).2 := by
  have eq := (show ∀ z i, PetersenWeights.ends (around z i) = (z,neighbor z i) ∨ PetersenWeights.ends (around z i) = (neighbor z i,z) by decide) z i
  rcases eq with h | h
  · rw [h]
  · rw [h]
    exact SharpExpansion.swap_multiplicity R _ _

end Overfull.V64.Multigraph
