import Overfull.PartitionRank
import Overfull.V64WeightedRefinement

/-! Locating a partition with large weighted cuts in every large cell.
Each edge weight is an integer numerator over the same positive scale. -/

namespace Overfull.V64.WeightedPartition

open Finset Overfull.Partition Overfull.Refinement Overfull.V64.WeightedRefinement
open scoped Classical

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

def row (w : V × V → ℕ) (S : Finset V) (x : V) : ℕ := ∑ y ∈ S, w (x,y)

def crossingMass (w : V × V → ℕ) (S T : Finset V) : ℕ := ∑ x ∈ S, row w T x

omit [Fintype V] [DecidableEq V] in
private theorem crossing_comm (w : V × V → ℕ) (sym : ∀ x y, w (x,y) = w (y,x))
    (S T : Finset V) : crossingMass w S T = crossingMass w T S := by
  unfold crossingMass row
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sym _ _

private theorem sum_crossing (w : V × V → ℕ) (S T : Finset V) :
    (∑ p : V × V, if p.1 ∈ S ∧ p.2 ∈ T then w p else 0) = crossingMass w S T := by
  classical
  rw [Fintype.sum_prod_type]
  have inner (x : V) : (∑ y : V, if x ∈ S ∧ y ∈ T then w (x,y) else 0) =
      if x ∈ S then row w T x else 0 := by
    by_cases h : x ∈ S <;> simp [h, row]
  rw [sum_congr rfl fun x _ => inner x]
  simp [crossingMass]

private theorem split_mass (w : V × V → ℕ) (sym : ∀ x y, w (x,y) = w (y,x))
    (c : V → I) (i : I) (S : Finset V) (sub : S ⊆ fiber c i) :
    cutWeight w c (bit S) = 2 * crossingMass w S (fiber c i \ S) := by
  classical
  let T := fiber c i \ S
  have eq (p : V × V) :
      (if c p.1 = c p.2 ∧ bit S p.1 ≠ bit S p.2 then w p else 0) =
      (if p.1 ∈ S ∧ p.2 ∈ T then w p else 0) +
      (if p.1 ∈ T ∧ p.2 ∈ S then w p else 0) := by
    rcases p with ⟨x,y⟩
    have mem {v : V} (hv : v ∈ S) : c v = i := (mem_filter.mp (sub hv)).2
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases h : c x = c y <;>
      (simp_all [bit, T, fiber] <;> grind)
  unfold cutWeight
  rw [sum_congr rfl (fun p _ => eq p), sum_add_distrib, sum_crossing, sum_crossing,
    crossing_comm w sym T S, two_mul]

/-- Divide the total degree lost inside the cells by the multiplicity scale. -/
noncomputable def loss (w : V × V → ℕ) (c : V → I) (d scale : ℝ) : ℝ :=
  Fintype.card V * d - (internalWeight w c : ℝ) / scale

omit [DecidableEq V] in
private theorem sum_inside (w : V × V → ℕ) (c : V → I) :
    internalWeight w c = ∑ x, row w (fiber c (c x)) x := by
  classical
  rw [internalWeight, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  simp [row, fiber, sum_filter, eq_comm]

omit [DecidableEq V] in
theorem loss_eq (w : V × V → ℕ) (c : V → I) (d scale : ℝ) :
    loss w c d scale = ∑ x, (d - (row w (fiber c (c x)) x : ℝ) / scale) := by
  simp [loss, sum_inside, sum_sub_distrib, div_eq_mul_inv, sum_mul]

omit [Fintype V] [DecidableEq V] in
private theorem row_mono (w : V × V → ℕ) {S T : Finset V} (s : S ⊆ T) (x : V) :
    row w S x ≤ row w T x := sum_le_sum_of_subset_of_nonneg s (by simp)

omit [DecidableEq V] in
private theorem few_small (w : V × V → ℕ) (c : V → I) {d N scale t : ℝ}
    (scalePos : 0 < scale) (Npos : 0 < N) (density : N/6 ≤ d)
    (weights : ∀ x y, (w (x,y) : ℝ) ≤ scale)
    (degrees : ∀ x, (row w univ x : ℝ) / scale ≤ d)
    (budget : loss w c d scale ≤ 81*t*N^2) :
    ((smallVertices c N).card : ℝ) ≤ 1215*t*N := by
  let f (x : V) := d - (row w (fiber c (c x)) x : ℝ) / scale
  have pos (x : V) : 0 ≤ f x := by
    have sub : (row w (fiber c (c x)) x : ℝ) ≤ row w univ x := by
      exact_mod_cast row_mono w (subset_univ _) x
    exact sub_nonneg.mpr ((div_le_div_of_nonneg_right sub scalePos.le).trans (degrees x))
  have small (x : V) (hx : x ∈ smallVertices c N) : N/15 ≤ f x := by
    have size : ((fiber c (c x)).card : ℝ) ≤ N/10 := (mem_filter.mp hx).2
    have sum : (row w (fiber c (c x)) x : ℝ) ≤ (fiber c (c x)).card * scale := by
      simpa [row] using sum_le_sum (s := fiber c (c x)) (fun y _ => weights x y)
    have divided := (div_le_iff₀ scalePos).mpr sum
    dsimp [f]
    linarith
  have charge : ((smallVertices c N).card : ℝ) * (N/15) ≤ ∑ x, f x := by
    calc
      _ = ∑ _x ∈ smallVertices c N, (N/15) := by simp
      _ ≤ ∑ x ∈ smallVertices c N, f x := sum_le_sum small
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => pos x
  rw [loss_eq] at budget
  change (∑ x, f x) ≤ _ at budget
  apply le_of_mul_le_mul_right _ Npos
  nlinarith

/-- A balanced cut cannot have small normalized weight inside the selected cell. -/
def Balanced (w : V × V → ℕ) (W : Finset V) (N a scale : ℝ) : Prop :=
  ∀ S ⊆ W, N/40 ≤ (S.card : ℝ) → N/40 ≤ ((W \ S).card : ℝ) →
    a ≤ (crossingMass w S (W \ S) : ℝ) / scale

theorem stopping_partition (w : V × V → ℕ) (sym : ∀ x y, w (x,y) = w (y,x))
    (σ : V ≃ V) (invol : Function.Involutive σ) (preserves : ∀ x y, w (σ x, σ y) = w (x,y))
    (N d scale : ℝ) (Npos : 0 < N) (scalePos : 0 < scale)
    (order : (Fintype.card V : ℝ) ≤ 2*N) (density : N/6 ≤ d)
    (weights : ∀ x y, (w (x,y) : ℝ) ≤ scale)
    (degrees : ∀ x, (row w univ x : ℝ) / scale ≤ d)
    (t : ℕ → ℝ) (positive : ∀ j, 0 < t j) (mono : Monotone t)
    (tiny : ∀ j ≤ 20, t j ≤ 1/1000000)
    (initial : loss w (fun _ : V => ()) d scale ≤ t 0 * N^2) :
    ∃ j < 20, ∃ (I : Type) (eqI : DecidableEq I) (c : V → I), letI := eqI
      Stable c σ ∧ loss w c d scale ≤ 81*t j*N^2 ∧
        ∀ i, Balanced w (fiber c i) N (t (j+1)*N^2) scale := by
  classical
  let B (j : ℕ) := (1+4*(j:ℝ))*t j*N^2
  have cap (j : ℕ) (hj : j ≤ 20) : B j ≤ 81*t j*N^2 := by
    have j' : (j:ℝ) ≤ 20 := by exact_mod_cast hj
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : 1+4*(j:ℝ) ≤ 81) (positive j).le) (sq_nonneg N)
  suffices run : ∀ fuel j : ℕ, j+fuel = 20 → ∀ (I : Type) [DecidableEq I] (c : V → I),
      Stable c σ → loss w c d scale ≤ B j → j ≤ (large c N).card →
      ∃ k < 20, ∃ (K : Type) (eqK : DecidableEq K) (p : V → K), letI := eqK
        Stable p σ ∧ loss w p d scale ≤ 81*t k*N^2 ∧
          ∀ i, Balanced w (fiber p i) N (t (k+1)*N^2) scale by
    exact run 20 0 rfl Unit (fun _ => ()) (fun _ _ => Iff.rfl) (by simpa [B] using initial)
      (Nat.zero_le _)
  intro fuel
  induction fuel with
  | zero =>
    intro j endStage I eqI c _ _ rank
    have := rank_lt_twenty c Npos order
    omega
  | succ fuel ih =>
    intro j stage I eqI c stable budget rank
    by_cases done : ∀ i, Balanced w (fiber c i) N (t (j+1)*N^2) scale
    · exact ⟨j, by omega, I, eqI, c, stable, budget.trans (cap j (by omega)), done⟩
    simp only [Balanced, not_forall, not_le, exists_prop] at done
    obtain ⟨i,S,sub,left,right,sparse⟩ := done
    let c' := refine c σ S
    have growth := symmetric_refinement w c σ S stable preserves
    rw [split_mass w sym c i S sub] at growth
    have divided := div_le_div_of_nonneg_right
      (show (internalWeight w c : ℝ) ≤ internalWeight w c' +
        2*(2*(crossingMass w S (fiber c i \ S):ℝ)) by exact_mod_cast growth) scalePos.le
    rw [add_div, mul_div_assoc, mul_div_assoc] at divided
    have enlarge := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mono (Nat.le_succ j)) (by positivity : 0 ≤ 1+4*(j:ℝ))) (sq_nonneg N)
    have next : loss w c' d scale ≤ B (j+1) := by
      dsimp [loss, B] at budget ⊢
      push_cast
      linarith only [divided, budget, sparse, enlarge]
    have small := few_small w c' scalePos Npos density weights degrees (next.trans (cap _ (by omega)))
    have below : ((smallVertices c' N).card : ℝ) < N/40 := by
      have := mul_le_mul_of_nonneg_right (tiny (j+1) (by omega)) Npos.le
      linarith
    have inc := rank_increases c σ S i sub left right below
    exact ih (j+1) (by omega) _ c' (refine_stable stable invol S) next (rank.trans_lt inc)

/-- Remove vertices which lose more than a prescribed amount of normalized degree. -/
noncomputable def deleted (w : V × V → ℕ) (c : V → I) (d scale h : ℝ) : Finset V :=
  univ.filter (fun x => h < d - (row w (fiber c (c x)) x : ℝ) / scale)

omit [DecidableEq V] in
theorem deleted_card (w : V × V → ℕ) (c : V → I) {d scale h : ℝ}
    (scalePos : 0 < scale) (hp : 0 < h) (degrees : ∀ x, (row w univ x : ℝ) / scale ≤ d)
    (budget : loss w c d scale ≤ h^2) : ((deleted w c d scale h).card : ℝ) ≤ h := by
  let gap (x : V) := d - (row w (fiber c (c x)) x : ℝ) / scale
  let D := deleted w c d scale h
  have pos (x : V) : 0 ≤ gap x := by
    have small : (row w (fiber c (c x)) x : ℝ) ≤ row w univ x := by
      exact_mod_cast row_mono w (subset_univ _) x
    exact sub_nonneg.mpr ((div_le_div_of_nonneg_right small scalePos.le).trans (degrees x))
  have charge : (D.card : ℝ)*h ≤ ∑ x, gap x := by
    calc
      _ = ∑ _x ∈ D, h := by simp
      _ ≤ ∑ x ∈ D, gap x := sum_le_sum fun x hx => (mem_filter.mp hx).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => pos x
  rw [loss_eq] at budget
  exact le_of_mul_le_mul_right (charge.trans (by simpa only [pow_two] using budget)) hp

omit [DecidableEq V] in
theorem deleted_invariant (w : V × V → ℕ) (c : V → I) (σ : V ≃ V)
    (stable : Stable c σ) (preserves : ∀ x y, w (σ x, σ y) = w (x,y))
    (d scale h : ℝ) (x : V) :
    σ x ∈ deleted w c d scale h ↔ x ∈ deleted w c d scale h := by
  have same : row w (fiber c (c (σ x))) (σ x) = row w (fiber c (c x)) x := by
    unfold row fiber
    rw [sum_filter, sum_filter, ← σ.sum_comp]
    apply sum_congr rfl
    intro y _
    simp only [← stable y x, preserves]
  simp [deleted, same]

theorem surviving_row (w : V × V → ℕ) (c : V → I) {d scale h : ℝ}
    (scalePos : 0 < scale) (weights : ∀ x y, (w (x,y) : ℝ) ≤ scale)
    (small : ((deleted w c d scale h).card : ℝ) ≤ h)
    {x : V} (hx : x ∉ deleted w c d scale h) :
    d-2*h ≤ (row w (fiber c (c x) \ deleted w c d scale h) x : ℝ)/scale := by
  let S := fiber c (c x)
  let D := deleted w c d scale h
  have above : d - (row w S x : ℝ)/scale ≤ h := by
    simpa [deleted, S] using hx
  have partition : row w (S \ D) x + row w (S ∩ D) x = row w S x := by
    simpa [row] using (sum_sdiff (f := fun y => w (x,y)) (inter_subset_left : S ∩ D ⊆ S))
  have extra : (row w (S ∩ D) x : ℝ) ≤ D.card * scale := by
    have first : (row w (S ∩ D) x : ℝ) ≤ (S ∩ D).card * scale := by
      simpa [row] using sum_le_sum (s := S ∩ D) (fun y _ => weights x y)
    exact first.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_le_card (inter_subset_right (s₁ := S) (s₂ := D))) scalePos.le)
  have lo : (row w S x : ℝ) / scale =
      (row w (S \ D) x : ℝ)/scale + (row w (S ∩ D) x : ℝ)/scale := by
    rw [← add_div, ← Nat.cast_add, partition]
  have hi := (div_le_iff₀ scalePos).mpr extra
  change (D.card : ℝ) ≤ h at small
  change d-2*h ≤ (row w (S \ D) x : ℝ)/scale
  linarith

theorem balanced_after_deletion (w : V × V → ℕ) (sym : ∀ x y, w (x,y) = w (y,x))
    (W D : Finset V) {N a scale h : ℝ} (Np : 0 ≤ N) (scalePos : 0 < scale)
    (degrees : ∀ v, (row w univ v : ℝ)/scale ≤ N)
    (small : (D.card : ℝ) ≤ h) (old : Balanced w W N a scale) :
    Balanced w (W \ D) N (a-h*N) scale := by
  intro S sub hs ht
  let C := W \ S
  let B := (W \ D) \ S
  have inc : B ⊆ C := by intro x; simp [B,C]; tauto
  have rem : C \ B ⊆ D := by intro x; simp [B,C]; tauto
  have size : N/40 ≤ (C.card : ℝ) := ht.trans (by exact_mod_cast card_le_card inc)
  have cut := old S (sub.trans sdiff_subset) hs size
  change a ≤ (crossingMass w S C : ℝ)/scale at cut
  change a-h*N ≤ (crossingMass w S B : ℝ)/scale
  rw [crossing_comm w sym S C] at cut
  rw [crossing_comm w sym S B]
  have partition : crossingMass w (C \ B) S + crossingMass w B S = crossingMass w C S :=
    sum_sdiff inc
  have total : (crossingMass w C S : ℝ)/scale =
      (crossingMass w (C \ B) S : ℝ)/scale + (crossingMass w B S : ℝ)/scale := by
    rw [← add_div, ← Nat.cast_add, partition]
  have extra : (crossingMass w (C \ B) S : ℝ)/scale ≤ h*N := by
    calc
      _ = ∑ v ∈ C \ B, (row w S v : ℝ)/scale := by
        simp [crossingMass, div_eq_mul_inv, sum_mul]
      _ ≤ ∑ _v ∈ C \ B, N := sum_le_sum fun v _ => (div_le_div_of_nonneg_right
        (by exact_mod_cast row_mono w (subset_univ S) v) scalePos.le).trans (degrees v)
      _ = ((C \ B).card : ℝ)*N := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((show ((C \ B).card : ℝ) ≤ D.card by exact_mod_cast card_le_card rem).trans small) Np
  linarith

end Overfull.V64.WeightedPartition
