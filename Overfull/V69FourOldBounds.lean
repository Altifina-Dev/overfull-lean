import Overfull.V64BoundaryAlternative
import Overfull.V64GeneralClassFibers
import Overfull.V64Endpoint

/-! Claim 11.2 with the two bounds on each chosen shore and the order
of the graph obtained by contracting those same shores in the entire graph. -/

namespace Overfull.V64
open Finset Multigraph
open scoped Classical

theorem four_old_with_sizes (edmonds : EdmondsMatchingPolytopeTheorem) (ten : PlantholtTipnisTen)
    {c : ℝ} (cp : 0 < c) (c1 : c < 1) :
    ∃ L : ℕ, 0 < L ∧ ∀ {D r : ℕ} (hr : 0 < r), 0 < D → L*r ≤ D →
      ∀ {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E),
      G.Feasible D → G.MultiplicityLE r → ¬G.Colorable D → (r:ℝ)*Fintype.card V ≤ (5-c)*D →
      let q := evenOrder D r hr
      ∃ (X : Fin 4 → Finset V) (U : Finset V), G.TightFamily D X ∧
        G.DescribedObstruction D X (U,G.inducedEdges U) ∧
        (∀ i, q-1 ≤ (X i).card ∧ ((X i).card : ℝ) < 2*D/r) ∧
        (let W := (univ : Finset V) \ univ.biUnion X
         ∃ π : ↥(univ : Finset V) → Fin 4 ⊕ W,
           (∀ i, originalVertices univ (vertexFiber π (.inl i)) = X i) ∧
           (∀ w : W, vertexFiber π (.inr w) = {⟨w.val,mem_univ _⟩}) ∧
           ((G.inducedOn univ).contract π).order ≤ Fintype.card V-4*q+8) ∧
        4*q+1 ≤ Fintype.card V ∧ G.deficiency D ≤ (Fintype.card V-4*q)*D := by
  obtain ⟨L,claim⟩ := four_old_of_edmonds edmonds ten c cp c1
  refine ⟨L+1,by omega,?_⟩
  intro D r hr pos enough V E _ _ G feasible cap bad dense q
  have large := (Nat.mul_le_mul_right r (Nat.le_succ L)).trans enough
  obtain ⟨⟨X,U,family,description⟩,order,deficit⟩ := claim D r hr pos large V E G feasible cap bad dense
  change 4*q+1 ≤ Fintype.card V at order
  change G.deficiency D+4*q*D ≤ Fintype.card V*D at deficit
  have low : ∀ i, q-1 ≤ (X i).card := size_of_tight_family hr cap family
  have qpos : 2 ≤ q := evenOrder_two_le D hr
  let B := univ.biUnion X
  have count : B.card = ∑ i, (X i).card := card_biUnion (fun i _ j _ ne => family.2 i j ne)
  have size : ∑ i, (X i).card ≤ Fintype.card V := count ▸ card_le_univ B
  have fit : 4*(q-1) ≤ B.card := by
    rw [count]
    simpa using sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ => low i)
  have upper : r*Fintype.card V < 5*D := by
    have d : 0 < (D:ℝ) := by exact_mod_cast pos
    have u : (r:ℝ)*Fintype.card V < 5*D := by nlinarith only [dense,mul_pos cp d]
    exact_mod_cast u
  refine ⟨X,U,family,description,?_,?_,order,?_⟩
  · intro i
    have rest := card_nsmul_le_sum (univ.erase i) (fun j => (X j).card) (q-1) (fun j _ => low j)
    have three : (univ.erase i).card = 3 := by simp
    rw [three,smul_eq_mul] at rest
    have split := add_sum_erase univ (fun j => (X j).card) (mem_univ i)
    have orders : (X i).card + 3*(q-1) ≤ Fintype.card V := by omega
    have mul := Nat.mul_le_mul_left r orders
    have capacity : D ≤ r*(q-1) := evenOrder_capacity D hr
    have strict : (X i).card*r < 2*D := by nlinarith only [mul,capacity,upper]
    exact ⟨low i,(lt_div_iff₀ (by exact_mod_cast hr : (0:ℝ)<r)).mpr (by exact_mod_cast strict)⟩
  · obtain ⟨π,left,right⟩ := four_family_projection (univ : Finset V) X family.2 (subset_univ _)
    refine ⟨π,left,right,?_⟩
    simp only [Multigraph.order,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
    have eq := card_sdiff_add_card (t := B) (s := (univ : Finset V))
    simp only [union_eq_left.mpr (subset_univ B),card_univ] at eq
    change 4 + (univ \ B).card ≤ Fintype.card V - 4*q + 8
    omega
  · have eq : Fintype.card V - 4*q + 4*q = Fintype.card V := by omega
    have mul := congrArg (fun t => t*D) eq
    rw [Nat.add_mul] at mul
    omega

end Overfull.V64
