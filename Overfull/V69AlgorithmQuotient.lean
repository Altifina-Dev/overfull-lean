import Overfull.V69AlgorithmSlots

/-! The maximum degree, outside multiplicity and density estimates required
to apply Theorem 13.5 to the four-set contraction in Theorem 13.1(1). -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64 Overfull.V64.Multigraph
open scoped Classical

variable {n : ℕ} {E : Type*} [Fintype E] {G : Multigraph (Fin n) E}
variable {X : Fin 4 → Finset (Fin n)} {D r : ℕ} (family : G.TightFamily D X)
variable {π : Fin n → Fin (4+(outside X).card)} (fibers : ∀ i, vertexFiber π i = numberedBlocks X (outside X) i)

include family fibers
theorem quotient_degree (feasible : G.Feasible D) (i) : (G.contract π).degree i ≤ D := by
  have tight : G.Tight D (vertexFiber π i) := (fibers i) ▸ numbered_tight family _ i
  convert! G.degree_contract_of_tight_fiber π feasible.1 tight using 1
  congr! 5

omit family in
theorem quotient_cap (cap : G.MultiplicityLE r) {i j : Fin (4+(outside X).card)}
    (hi : i ∉ marked (outside X)) (hj : j ∉ marked (outside X)) : (G.contract π).multiplicity i j ≤ r := by
  let W := outside X
  obtain ⟨x,rfl⟩ := (labels W).surjective i
  obtain ⟨y,rfl⟩ := (labels W).surjective j
  rcases x with a | x
  · exact (hi (mark_left ..)).elim
  rcases y with b | y
  · exact (hj (mark_left ..)).elim
  by_cases eq : x = y
  · subst y
    simp [Multigraph.multiplicity_self]
  have ne : labels W (.inr x) ≠ labels W (.inr y) := fun h => eq (Sum.inr.inj ((labels W).injective h))
  have counts := G.edgesBetween_fibers π ne
  rw [fibers,fibers,numbered_right,numbered_right,G.edgesBetween_singletons] at counts
  apply le_trans _ (cap x.val y.val)
  apply le_of_eq
  convert! counts.symm using 1
  congr! 5

omit fibers in
theorem quotient_outer {c : ℝ} (hr : 0 < r) (cap : G.MultiplicityLE r) (dense : (r:ℝ)*n ≤ (5-c)*D) :
    (((marked (outside X))ᶜ.card : ℕ) : ℝ) ≤ (1-c)*D/r := by
  let W := outside X
  let B := univ.biUnion X
  have each (i : Fin 4) : D ≤ r*(X i).card := by
    have low := (family.1 i).1
    have bound := G.twice_inducedEdgeCount_le cap (X i)
    rw [(family.1 i).2.2] at bound
    exact Nat.le_of_mul_le_mul_right bound (by omega)
  have size : B.card = ∑ i,(X i).card := card_biUnion (fun i _ j _ ne => family.2 i j ne)
  have sum : 4*D ≤ r*B.card := by
    rw [size,mul_sum]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
      sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ => each i)
  have count : W.card+B.card = n := by
    change Bᶜ.card+B.card = n
    simpa only [Fintype.card_fin] using card_compl_add_card B
  have cast : (4:ℝ)*D ≤ r*B.card := by exact_mod_cast sum
  have cover : (W.card:ℝ)+B.card = n := by exact_mod_cast count
  rw [unmarked_card]
  apply (le_div_iff₀ (by exact_mod_cast hr : (0:ℝ)<r)).mpr
  change (W.card:ℝ)*r ≤ _
  nlinarith only [cast,dense,congrArg (fun t : ℝ => r*t) cover]

end Overfull.V69.Algorithm
