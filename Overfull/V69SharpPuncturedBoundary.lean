import Overfull.V69SharpCliqueBoundary
import Overfull.V64OutsideExpansionRestrict
import Overfull.V64AttachmentBoundsMarked
import Overfull.V69SharpFiveDeletion

/-! The boundary of an expanded outer Petersen vertex loses precisely the
copies joining its position to the deleted tip. -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64 Overfull.V64.Multigraph SharpPetersen
open scoped Classical

theorem deletion_boundary {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E) (z : V)
    (X : Finset ((univ : Finset V).erase z)) :
    ((G.vertexDeletion z).boundaryEdges X).card +
      (G.edgesBetween (originalVertices (univ.erase z) X) {z}).card =
      (G.boundaryEdges (originalVertices (univ.erase z) X)).card := by
  classical
  let U := (univ : Finset V).erase z
  let A := originalVertices U X
  let C := originalVertices U Xᶜ
  have out (Y : Finset U) : z ∉ originalVertices U Y := fun hz =>
    (mem_erase.mp (originalVertices_subset U Y hz)).1 rfl
  have apart : Disjoint A C := by
    apply disjoint_left.mpr
    intro v ha hc
    let x : U := ⟨v,originalVertices_subset U X ha⟩
    exact (mem_compl.mp ((mem_originalVertices (u := x)).mp hc)) ((mem_originalVertices (u := x)).mp ha)
  have both : Aᶜ = C ∪ {z} := by
    ext v
    by_cases eq : v=z
    · subst v; simp [out,A]
    · let u : U := ⟨v,mem_erase.mpr ⟨eq,mem_univ _⟩⟩
      simp only [mem_compl,mem_union,mem_singleton,eq,or_false,A,C]
      exact ((mem_originalVertices (u := u)).not).trans
        ((mem_compl (s := X)).symm.trans (mem_originalVertices (u := u)).symm)
  change ((G.inducedOn U).boundaryEdges X).card + (G.edgesBetween A {z}).card = (G.boundaryEdges A).card
  rw [boundary_between,boundary_between,both,card_edgesBetween_union_right apart (disjoint_singleton_right.mpr (out Xᶜ))]
  congr 1
  convert! G.edgesBetween_inducedOn_original U X Xᶜ using 1
  congr 2
  ext x
  simp

theorem lost_spoke_card {D : ℕ} (large : 5 ≤ D) (i : Fin 5) :
    (Seed D).multiplicity (false,i) zeroTip = if i = 0 then D-2 else 0 := by
  classical
  by_cases eq : i=0
  · subst i
    rw [ite_eq_left rfl]
    have w := ((SharpPetersen.layout (spokeWeights D)).weight_eq_multiplicity 10).symm.trans
      (SharpPetersen.weight (spokeWeights D) 10)
    change (Seed D).multiplicity (false,0) zeroTip = 1+0+(D-3) at w
    omega
  · rw [ite_eq_right eq]
    apply Nat.eq_zero_of_not_pos
    intro pos
    have adj := (SharpPetersen.support (spokeWeights D) (false,i) zeroTip).mp pos
    have no : ∀ i : Fin 5, i ≠ 0 → ¬ PetersenAdjacent (false,i) zeroTip := by decide
    exact no i eq adj

theorem outer_boundary {D : ℕ} (s : FiveStage D) (large : 5 ≤ D) (i : Fin 5) :
    ((punctured s).boundaryEdges (outerBlock s i)).card + (if i=0 then D-2 else 0) = D := by
  have cut := deletion_boundary s.T.graph (deletedTip s) (outerBlock s i)
  rw [outer_original,←tip_fiber,s.counted (false,i) zeroTip (by simp [zeroTip]),
    lost_spoke_card large,s.T.graph.boundary_of_tight_regular s.reg (s.big _ (outer_in_five i)).2] at cut
  exact cut

end Overfull.V69.Sharp
