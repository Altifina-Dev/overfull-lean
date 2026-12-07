import Overfull.V69SharpClique
import Overfull.V64SharpSeedCuts

/-! A union of replacement blocks has exactly the cut capacity of its
projected shore. Odd block orders preserve the parity of that shore. -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64 Overfull.V64.Multigraph
open scoped Classical

variable {V E F W : Type*} [Fintype V] [Fintype E] [Fintype F] [Fintype W]

private theorem boundary_sum (G : Multigraph V E) (X : Finset V) :
    (G.boundaryEdges X).card = ∑ u : X, ∑ v : ↥Xᶜ, G.multiplicity u.val v.val := by
  have split : G.boundaryEdges X = G.edgesBetween X Xᶜ := by
    ext e
    simp only [boundaryEdges,mem_filter,mem_univ,true_and,crosses_iff_ends,mem_edgesBetween,mem_compl]
    tauto
  rw [split,between_singles G X Xᶜ disjoint_compl_right]
  apply sum_congr rfl
  intro u _
  rw [G.edgesBetween_comm,between_singles G Xᶜ {u.val} (by simp [u.property])]
  apply sum_congr rfl
  intro v _
  rw [G.edgesBetween_comm,G.edgesBetween_singletons]
  rfl

theorem boundary_project (G : Multigraph V E) (R : Multigraph W F) (π : V → W)
    (pairs : ∀ a b, a ≠ b → (G.edgesBetween (vertexFiber π a) (vertexFiber π b)).card = R.multiplicity a b)
    (T : Finset W) : (G.boundaryEdges (liftedShore π T)).card = (R.boundaryEdges T).card := by
  let Q := G.contract π
  have cross (e : G.SurvivingEdge π) : Q.Crosses T e ↔ G.Crosses (liftedShore π T) e.val := by
    simp only [G.crosses_iff_ends,Q.crosses_iff_ends,mem_liftedShore]
    rfl
  have count : (Q.boundaryEdges T).card = (G.boundaryEdges (liftedShore π T)).card := by
    apply card_bij (fun (e : G.SurvivingEdge π) _ => e.val)
    · exact fun e he => mem_filter.mpr ⟨mem_univ _,(cross e).mp (mem_filter.mp he).2⟩
    · exact fun _ _ _ _ => Subtype.ext
    · intro e he
      have h := (G.crosses_iff_ends _ e).mp (mem_filter.mp he).2
      simp only [mem_liftedShore] at h
      have survives : π (G.ends e).1 ≠ π (G.ends e).2 := by rintro eq; simp [eq] at h
      exact ⟨⟨e,survives⟩,mem_filter.mpr ⟨mem_univ _,(cross _).mpr (mem_filter.mp he).2⟩,rfl⟩
  rw [←count,boundary_sum Q,boundary_sum R]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  have diff : a.val ≠ b.val := fun eq => (mem_compl.mp b.property) (eq ▸ a.property)
  exact (G.edgesBetween_fibers π diff).symm.trans (pairs a.val b.val diff)

omit [Fintype W] in
theorem odd_project (π : V → W) (odd : ∀ w, Odd (vertexFiber π w).card) (T : Finset W)
    (oddShore : Odd (liftedShore π T).card) : Odd T.card := by
  choose k hk using odd
  obtain ⟨j,hj⟩ := oddShore
  rw [card_liftedShore,sum_congr rfl (fun w _ => hk w),sum_add_distrib,←mul_sum] at hj
  simp only [sum_const,smul_eq_mul,Nat.mul_one] at hj
  exact ⟨j-∑ w ∈ T, k w,by omega⟩

end Overfull.V69.Sharp
