import Overfull.PartitionStopping
import Overfull.DoubleCover

/-! Applying the cut-refinement process to the actual bipartite double cover. -/

namespace Overfull.Partition
open Overfull.Refinement Overfull.DoubleCover

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem sheet_degree (v : V) (b : Bool) : (cover G).degree (v,b) = G.degree v := by
  let e : (cover G).neighborSet (v,b) ≃ G.neighborSet v :=
    { toFun := fun x => ⟨x.val.1,x.property.1⟩
      invFun := fun y => ⟨(y.val,!b), y.property, by change b ≠ !b; cases b <;> decide⟩
      left_inv := by
        rintro ⟨⟨w,a⟩,h⟩
        apply Subtype.ext
        change (w,!b) = (w,a)
        have hn : b ≠ a := h.2
        cases a <;> cases b <;> simp_all
      right_inv := fun _ => rfl }
  simpa only [SimpleGraph.card_neighborSet_eq_degree] using Fintype.card_congr e

omit [DecidableEq V] in
theorem initial_deficiency (d : ℕ) :
    deficiency (cover G) (fun _ => ()) d = 2 * ∑ v, (d - G.degree v) := by
  have row (v : V × Bool) : neighbors (cover G) (fun _ => ()) v = (cover G).neighborFinset v := by
    rw [(cover G).neighborFinset_eq_filter]
    simp [neighbors]
  simp only [deficiency, row, SimpleGraph.card_neighborFinset_eq_degree]
  rw [Fintype.sum_prod_type]
  simp [sheet_degree, Finset.mul_sum, two_mul]

def sheetFlip : (V × Bool) ≃ (V × Bool) where
  toFun := flip
  invFun := flip
  left_inv := by rintro ⟨v,b⟩; cases b <;> rfl
  right_inv := by rintro ⟨v,b⟩; cases b <;> rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem sheet_automorphism (x y : V × Bool) :
    (cover G).Adj x y ↔ (cover G).Adj (sheetFlip x) (sheetFlip y) := by
  rcases x with ⟨v,b⟩
  rcases y with ⟨w,a⟩
  cases a <;> cases b <;> simp [cover, sheetFlip, DoubleCover.flip]

open scoped Classical in
/-- A partition of the double cover, a set of deleted vertices stable under
the sheet interchange, and quantitative bounds on every surviving cut and
every surviving internal degree. The scale is chosen among twenty values. -/
theorem partition_cover_before_projection (d : ℕ) (m : ℝ) (hm : 0 < m)
    (order : (Fintype.card V : ℝ) = m) (lower : m/6 ≤ (d : ℝ))
    (upper : (d : ℝ) ≤ m) (deg : G.maxDegree ≤ d) (t r : ℕ → ℝ)
    (positive : ∀ j, 0 < t j) (mono : Monotone t) (tiny : ∀ j ≤ 20, t j ≤ 1/1000000)
    (rpos : ∀ j < 20, 0 < r j) (square : ∀ j < 20, 81*t j*m^2 ≤ (r j)^2)
    (scale : ∀ j < 20, 2*r j ≤ t (j+1)*m)
    (initial : 2 * (∑ v, (d - G.degree v) : ℕ) ≤ t 0 * m^2) :
    ∃ j < 20, ∃ (I : Type) (eqI : DecidableEq I) (c : V × Bool → I) (D : Finset (V × Bool)),
      letI := eqI; Stable c sheetFlip ∧ (D.card : ℝ) ≤ r j ∧
      (∀ v, sheetFlip v ∈ D ↔ v ∈ D) ∧
      (∀ v ∉ D, (d : ℝ) - 2*r j ≤ (Expansion.into (cover G) (fiber c (c v) \ D) v : ℝ)) ∧
      ∀ i, balanced (cover G) (fiber c i \ D) m (t (j+1)*m^2/2) := by
  classical
  have size : (Fintype.card (V × Bool) : ℝ) ≤ 2*m := by simp [Fintype.card_prod, order]; linarith
  have degD (x : V × Bool) : (cover G).degree x ≤ d := by
    rcases x with ⟨v,b⟩
    rw [sheet_degree]
    exact (G.degree_le_maxDegree v).trans deg
  have init : (deficiency (cover G) (fun _ => ()) d : ℝ) ≤ t 0*m^2 := by
    rw [initial_deficiency]
    exact_mod_cast initial
  obtain ⟨j, hj, I, eqI, c, st, loss, cuts⟩ := exists_stopping_partition
    (cover G) sheetFlip sheetFlip.left_inv (sheet_automorphism G) d m hm size degD lower t
    positive mono tiny init
  let _ : DecidableEq I := eqI
  have lbound := loss.trans (square j hj)
  have deletedBound := deleted_count (cover G) c d (rpos j hj) lbound
  refine ⟨j,hj,I,eqI,c,deleted (cover G) c d (r j),st,deletedBound,
    deleted_invariant (cover G) c d (r j) sheetFlip st (sheet_automorphism G),
    fun _ hv => surviving_degree (cover G) c (rpos j hj) lbound hv,?_⟩
  intro i S hS h₁ h₂
  have cut := balanced_sdiff (cover G) (fiber c i) _ hm.le
    (fun v => (show ((cover G).degree v : ℝ) ≤ d by exact_mod_cast degD v).trans upper)
    deletedBound (cuts i) S hS h₁ h₂
  apply le_trans _ cut
  nlinarith [mul_le_mul_of_nonneg_right (scale j hj) hm.le]

end Overfull.Partition
