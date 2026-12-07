import Overfull.V69SharpClique

/-! A tight odd cut splits at most one clique block. A split block has
one vertex on its smaller side. Removing that vertex from its shore
leaves a cut of size at most two. -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64
open scoped Classical

variable {V E : Type*} [Fintype E] (G : Multigraph V E)

def Split (B X : Finset V) : Prop := (B ∩ X).Nonempty ∧ (B \ X).Nonempty

private theorem among_crossings (B X : Finset V) :
    G.edgesBetween (B ∩ X) (B \ X) ⊆ G.boundaryEdges X := by
  intro e he
  apply mem_filter.mpr
  refine ⟨mem_univ _,(G.crosses_iff_ends X e).mpr ?_⟩
  rcases G.mem_edgesBetween.mp he with ⟨h,k⟩ | ⟨k,h⟩ <;> simp only [mem_inter,mem_sdiff] at h k <;> tauto

private theorem internal_split (B X : Finset V) :
    G.edgesBetween (B ∩ X) (B \ X) ⊆ G.inducedEdges B := by
  intro e he
  apply G.mem_inducedEdges.mpr
  rcases G.mem_edgesBetween.mp he with ⟨h,k⟩ | ⟨k,h⟩ <;> simp only [mem_inter,mem_sdiff] at h k <;> tauto

private theorem split_lower {a b d : ℕ} (a1 : 0 < a) (b1 : 0 < b) (sum : a+b=d) :
    d-1 ≤ a*b := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a1.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b1.ne'
  rw [Nat.succ_mul,Nat.mul_succ]
  omega

theorem single_side {D : ℕ} (large : 5 ≤ D) {B X : Finset V} (size : B.card = D)
    (tight : G.Tight D B) (simple : G.MultiplicityLE 1) (cut : (G.boundaryEdges X).card = D)
    (split : Split B X) : (B ∩ X).card = 1 ∨ (B \ X).card = 1 := by
  have inside := card_pos.mpr split.1
  have outside := card_pos.mpr split.2
  have sum := card_sdiff_add_card_inter B X
  rw [size] at sum
  have prod := card_le_card (among_crossings G B X)
  rw [cutProduct G size tight simple,cut] at prod
  by_contra! h
  obtain ⟨a,ha⟩ : ∃ a, (B ∩ X).card = a+2 := ⟨(B ∩ X).card-2,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b, (B \ X).card = b+2 := ⟨(B \ X).card-2,by omega⟩
  rw [ha,hb,Nat.add_mul,Nat.mul_add,Nat.mul_add] at prod
  omega

theorem unique_split {D : ℕ} (large : 5 ≤ D) {A B X : Finset V} (asize : A.card = D)
    (bsize : B.card = D) (atight : G.Tight D A) (btight : G.Tight D B) (simple : G.MultiplicityLE 1)
    (cut : (G.boundaryEdges X).card = D) (dis : Disjoint A B) (aSplit : Split A X) : ¬Split B X := by
  intro bs
  let edges (T : Finset V) := G.edgesBetween (T ∩ X) (T \ X)
  have both : edges A ∪ edges B ⊆ G.boundaryEdges X := union_subset
    (among_crossings G A X) (among_crossings G B X)
  have apart : Disjoint (edges A) (edges B) := by
    apply disjoint_left.mpr
    intro e ha hb
    exact disjoint_left.mp dis (G.mem_inducedEdges.mp (internal_split G A X ha)).1
      (G.mem_inducedEdges.mp (internal_split G B X hb)).1
  have cap := card_le_card both
  rw [card_union_of_disjoint apart,cut] at cap
  have low (T : Finset V) (size : T.card = D) (tight : G.Tight D T) (split : Split T X) :
      D-1 ≤ (edges T).card := by
    rw [show (edges T).card = _ from cutProduct G size tight simple]
    exact split_lower (card_pos.mpr split.1) (card_pos.mpr split.2)
      (by have := card_sdiff_add_card_inter T X; omega)
  have := low A asize atight aSplit
  have := low B bsize btight bs
  omega

theorem cut_after_removal {D : ℕ} (reg : G.Regular D) (simple : G.MultiplicityLE 1)
    {B X : Finset V} {v : V} (size : B.card = D) (block : G.Tight D B) (one : B ∩ X = {v})
    (cut : (G.boundaryEdges X).card = D) : (G.boundaryEdges (X.erase v)).card ≤ 2 := by
  have hv := mem_inter.mp (one ▸ mem_singleton_self v : v ∈ B ∩ X)
  have apart : Disjoint (B.erase v) (X.erase v) := by
    apply disjoint_left.mpr
    intro u hb hx
    have common := mem_inter.mpr ⟨(mem_erase.mp hb).2,(mem_erase.mp hx).2⟩
    exact (mem_erase.mp hb).1 (mem_singleton.mp (one ▸ common))
  let I := G.edgesBetween {v} (B.erase v)
  let O := G.edgesBetween {v} (X.erase v)
  have iDis : Disjoint ({v} : Finset V) (B.erase v) := disjoint_singleton_left.mpr (by simp)
  have oDis : Disjoint ({v} : Finset V) (X.erase v) := disjoint_singleton_left.mpr (by simp)
  have cnt : I.card = D-1 := by
    rw [show I = _ from rfl,between_of_clique G iDis]
    · simp [card_erase_of_mem hv.1,size]
    · intro u hu y hy
      obtain rfl := mem_singleton.mp hu
      exact tight_clique G size block simple _ hv.1 _ (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
  have upper := card_le_card (union_subset (G.edgesBetween_subset_boundary iDis)
    (G.edgesBetween_subset_boundary oDis))
  rw [card_union_of_disjoint (G.disjoint_edgesBetween iDis apart),G.boundary_singleton,reg] at upper
  change I.card + O.card ≤ D at upper
  have glue := G.boundary_union oDis
  rw [singleton_union,insert_erase hv.2,cut,G.boundary_singleton,reg] at glue
  change D+2*O.card = D+(G.boundaryEdges (X.erase v)).card at glue
  omega

end Overfull.V69.Sharp
