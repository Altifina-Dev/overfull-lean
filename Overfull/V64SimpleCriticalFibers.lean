import Overfull.V64SimplePetersenNeighbors
import Overfull.V64AttachmentBounds
import Overfull.V64CriticalDensityTheorem

/-! The deficiency in each surviving fiber of the Petersen deletion of a
simple feasible critical graph. -/

namespace Overfull.V64.Multigraph

open Finset OutsideAttachments
open scoped Classical

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
variable {G : Multigraph V E} {R : Multigraph PetersenVertex F} {d : ℕ} {z : PetersenVertex}
variable (Q : OutsideQuotient G (R := R) d univ z)

theorem OutsideQuotient.simple_singletons (simple : G.MultiplicityLE 1) :
    ∀ a ∈ Q.singles, ∀ b ∈ Q.singles, R.multiplicity a b ≤ 1 := by
  intro a ha b hb
  by_cases same : a = b
  · subst b
    rw [R.multiplicity_self]
    decide
  obtain ⟨u,hu⟩ := Q.single a ha
  obtain ⟨v,hv⟩ := Q.single b hb
  calc R.multiplicity a b = (G.contract Q.project).multiplicity a b :=
         (Q.pairs _ _ (fun h => Q.away (h ▸ ha)) (fun h => Q.away (h ▸ hb))).symm
       _ = (G.edgesBetween (vertexFiber Q.project a) (vertexFiber Q.project b)).card := by
         convert (G.edgesBetween_fibers Q.project same).symm using 1
         congr 2
         exact Subsingleton.elim _ _
       _ = G.multiplicity u v := by rw [hu,hv,G.edgesBetween_singletons]; rfl
       _ ≤ 1 := simple _ _

theorem OutsideQuotient.fiber_deficiency (f : G.Feasible d) (obs : PetersenObstruction R d)
    {w : PetersenVertex} (ne : w ≠ z) :
    ∑ v ∈ vertexFiber Q.project w, (d-G.degree v) = R.multiplicity z w := by
  let K := G.contract Q.project
  let B := vertexFiber Q.project w
  have tight := Q.tight w ne
  have localCount : ∑ v ∈ B, G.degree v = 2*G.inducedEdgeCount B + K.degree w := by
    convert G.sum_degree_vertexFiber Q.project w using 1
    congr 2
    exact Subsingleton.elim _ _
  rw [tight.2] at localCount
  have positive : 0 < B.card := tight.1.pos
  have size : d*(B.card-1)+d = B.card*d := by
    rw [← Nat.mul_add_one,show B.card-1+1 = B.card by omega,Nat.mul_comm]
  have zero : K.multiplicity w z = 0 := by
    have eq : K.multiplicity w z = (G.edgesBetween (vertexFiber Q.project w) (vertexFiber Q.project z)).card := by
      convert (G.edgesBetween_fibers Q.project ne).symm using 1
      congr 2
      exact Subsingleton.elim _ _
    rw [eq,Q.outside]
    simp [edgesBetween]
  have qrow := WeightedPartition.sum_multiplicity K w
  have rrow := WeightedPartition.sum_multiplicity R w
  rw [← sum_erase_add _ _ (mem_univ z),zero,add_zero] at qrow
  rw [← sum_erase_add _ _ (mem_univ z),obs.2.1 w] at rrow
  have eq : ∑ v ∈ univ.erase z, K.multiplicity w v = ∑ v ∈ univ.erase z, R.multiplicity w v :=
    sum_congr rfl fun v hv => Q.pairs w v ne (mem_erase.mp hv).1
  rw [← eq,qrow] at rrow
  have local' : (∑ v ∈ B, G.degree v) = d*(B.card-1)+K.degree w := localCount
  have row' : K.degree w + R.multiplicity w z = d := rrow
  have all : (∑ v ∈ B, G.degree v)+R.multiplicity w z = B.card*d := by
    rw [local',Nat.add_assoc,row',size]
  change ∑ v ∈ B, (d-G.degree v) = _
  rw [sum_tsub_distrib _ (fun v _ => f.1 v),sum_const,nsmul_eq_mul,Nat.cast_id,
    SharpExpansion.swap_multiplicity R z w]
  exact Nat.sub_eq_of_eq_add (all.symm.trans (Nat.add_comm _ _))

theorem OutsideQuotient.no_deleted_image (v : V) : Q.project v ≠ z := by
  intro eq
  have h : v ∈ vertexFiber Q.project z := mem_vertexFiber.mpr eq
  rw [Q.outside] at h
  simp at h

theorem OutsideQuotient.bundle_bound {u v : V} (ne : Q.project u ≠ Q.project v) :
    G.multiplicity u v ≤ R.multiplicity (Q.project u) (Q.project v) := by
  have hu : {u} ⊆ vertexFiber Q.project (Q.project u) := singleton_subset_iff.mpr (mem_vertexFiber.mpr rfl)
  have hv : {v} ⊆ vertexFiber Q.project (Q.project v) := singleton_subset_iff.mpr (mem_vertexFiber.mpr rfl)
  rw [← Q.pairs _ _ (Q.no_deleted_image u) (Q.no_deleted_image v)]
  calc G.multiplicity u v = (G.edgesBetween {u} {v}).card := by rw [G.edgesBetween_singletons]; rfl
       _ ≤ (G.edgesBetween {u} (vertexFiber Q.project (Q.project v))).card :=
         card_le_card (G.edgesBetween_mono_right _ hv)
       _ ≤ (G.edgesBetween (vertexFiber Q.project (Q.project u)) (vertexFiber Q.project (Q.project v))).card := by
         rw [G.edgesBetween_comm {u},G.edgesBetween_comm (vertexFiber Q.project (Q.project u))]
         exact card_le_card (G.edgesBetween_mono_right _ hu)
       _ = _ := by
         convert G.edgesBetween_fibers Q.project ne using 1
         congr 2
         exact Subsingleton.elim _ _

theorem petersen_neighbor_bundle_sum (obs : PetersenObstruction R d) (z : PetersenVertex) :
    ∑ i : Fin 3, R.multiplicity z (neighbor z i) = d := by
  let N := univ.image (neighbor z)
  have small : ∑ v ∈ N, R.multiplicity z v = ∑ v, R.multiplicity z v := by
    apply sum_subset (subset_univ _)
    intro v _ hv
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨i,hi⟩ := (neighbors_eq z v).mp ((obs.2.2.1 z v).mp pos)
    exact hv (mem_image.mpr ⟨i,mem_univ _,hi.symm⟩)
  rw [WeightedPartition.sum_multiplicity,obs.2.1 z] at small
  rw [← small,show N = univ.image (neighbor z) from rfl,sum_image (neighbor_injective z).injOn]

end Overfull.V64.Multigraph
