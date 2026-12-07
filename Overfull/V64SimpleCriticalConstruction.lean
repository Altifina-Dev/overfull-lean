import Overfull.V64SharpAttachmentExpansion
import Overfull.V64SharpDeletionCounts
import Overfull.V64ApplicationsScaling

/-! Four equal replacement blocks in the Petersen obstruction with the two
prescribed heavy bundles. Deleting their common endpoint gives a simple
feasible graph with a specified vertex of degree a. -/

namespace Overfull.V64.SharpExpansion

open Finset
open scoped Classical

theorem prescribed_simple_deletion {d a : ℕ} (large : 6 < d) (low : 2 ≤ a) (high : a ≤ (d+1)/2) :
    ∃ T : FiniteGraph, T.graph.order = 4*evenOrder d 1 (by decide)+1 ∧ T.graph.Feasible d ∧
      T.graph.MultiplicityLE 1 ∧ ¬ T.graph.Colorable d ∧ ∃ x, T.graph.degree x = a := by
  let q := evenOrder d 1 (by decide)
  obtain ⟨s⟩ := attachment_expansion (D := d) (r := 1) (t := d-a) (by decide) (by omega) (by omega)
  let R := s.T.graph
  let z := s.mark 0
  let X := (univ : Finset s.T.Vertex).erase z
  let T : FiniteGraph := { Vertex := X, Edge := R.inducedEdges X, graph := R.vertexDeletion z }
  have even : Even R.order := ⟨2*q+1,s.order_eq.trans (by omega)⟩
  have far : s.mark 2 ≠ z := fun eq => (by decide : (2 : Fin 3) ≠ 0) (s.mark.injective eq)
  let x : X := ⟨s.mark 2,mem_erase.mpr ⟨far,mem_univ _⟩⟩
  obtain ⟨M,perfect,twice⟩ := s.cover
  have cover := R.matchingCover_inducedOn (d := 2*d) (t := 2)
    ⟨M,fun j => (perfect j).1,twice⟩ X
  refine ⟨T,?_,T.graph.feasible_of_matchingCover (t := 2) (by decide) cover,?_,
    fun col => s.lower (R.colorable_of_vertexDeletion z s.reg even col),x,?_⟩
  · change Fintype.card X = 4*q+1
    rw [Fintype.card_coe]
    have h := card_erase_add_one (mem_univ z)
    change X.card + 1 = (univ : Finset s.T.Vertex).card at h
    rw [card_univ] at h
    exact Nat.succ.inj (h.trans s.order_eq)
  · change ∀ a b : X, (R.inducedOn X).multiplicity a b ≤ 1
    intro u v
    rw [R.multiplicity_inducedOn X u v]
    by_contra! h
    have hu := (mem_erase.mp u.property).1
    have hv := (mem_erase.mp v.property).1
    have empty := card_eq_zero.mp s.size
    rcases s.heavy u.val v.val h with (h | h) | k | k
    · exact hu h.1
    · exact hv h.1
    · exact notMem_empty _ (empty ▸ k)
    · exact notMem_empty _ (empty ▸ k)
  · have row : SharpPetersen.copies (SharpPetersen.attachments d 1 (d-a)) 9 = d-a := by
      simp [SharpPetersen.attachments, SharpPetersen.copies,PetersenWeights.rows]
      omega
    change (R.vertexDeletion z).degree x = a
    rw [R.degree_vertexDeletion z x,s.reg,swap_multiplicity R x.val z]
    change d-R.multiplicity (s.mark 0) (s.mark 2) = a
    rw [s.pentagon,row]
    omega

end Overfull.V64.SharpExpansion
