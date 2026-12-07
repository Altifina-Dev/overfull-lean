import Overfull.V69PaletteRectangleTransfers
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Routing each original transfer through a common allowed row and an
intermediary column, and pairing the two opposite flows at that column. -/

namespace Overfull.V69.Palette.Rectangles
open Finset
open scoped Classical

variable {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]

theorem rotate_sum (f : A → B → D → ℝ) :
    ∑ a, ∑ b, ∑ d, f a b d = ∑ b, ∑ d, ∑ a, f a b d := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R]
variable (g : R → C → ℝ) (ban : C → Finset R)

noncomputable def share (i j c : C) (w : R) : ℝ :=
  spread ban i j c w / Fintype.card C

noncomputable def portion (i j : C) (v : R) (c : C) (w : R) : ℝ :=
  transfer g v i j * share ban i j c w

noncomputable def routed (i j c : C) (w : R) : ℝ :=
  (∑ v, transfer g v i j) * share ban i j c w

noncomputable def leave (i c : C) (w : R) := ∑ j, routed g ban i j c w
noncomputable def enter (i c : C) (w : R) := ∑ j, routed g ban j i c w

noncomputable def paired (i c : C) (w z : R) : ℝ :=
  couple (leave g ban i c) (enter g ban i c) w z

variable (sparse : ∀ i, 12*(ban i).card ≤ Fintype.card R)
variable [Nonempty R]

include sparse in
theorem share_mass (i j c : C) : ∑ w, share ban i j c w = 1/(Fintype.card C : ℝ) := by
  simp only [share,←sum_div,spread_sum ban sparse]

include sparse in
theorem share_bounds (i j c : C) (w : R) : 0 ≤ share ban i j c w ∧
    share ban i j c w ≤ 4/(3*(Fintype.card R:ℝ))/(Fintype.card C:ℝ) := by
  have H := spread_bounds ban sparse i j c w
  exact ⟨div_nonneg H.1 (Nat.cast_nonneg _),div_le_div_of_nonneg_right H.2 (Nat.cast_nonneg _)⟩

include sparse in
theorem portion_nonneg (i j : C) (v : R) (c : C) (w : R) : 0 ≤ portion g ban i j v c w :=
  mul_nonneg (transfer_nonneg ..) (share_bounds ban sparse i j c w).1

include sparse in
theorem routed_nonneg (i j c : C) (w : R) : 0 ≤ routed g ban i j c w :=
  mul_nonneg (sum_nonneg (fun _ _ => transfer_nonneg ..)) (share_bounds ban sparse i j c w).1

include sparse in
theorem paired_nonneg (i c : C) (w z : R) : 0 ≤ paired g ban i c w z :=
  couple_nonneg (fun _ => sum_nonneg (fun _ _ => routed_nonneg g ban sparse ..))
    (fun _ => sum_nonneg (fun _ _ => routed_nonneg g ban sparse ..)) w z

variable (row : ∀ v, ∑ i, g v i = 0) (col : ∀ i, ∑ v, g v i = 0)

include row col sparse in
theorem paired_marginals (i c : C) :
    (∀ w, ∑ z, paired g ban i c w z = leave g ban i c w) ∧
    (∀ z, ∑ w, paired g ban i c w z = enter g ban i c z) := by
  have step (i j : C) : ∑ w, routed g ban i j c w =
      (∑ v, transfer g v i j) / Fintype.card C := by
    simp [routed,←mul_sum,share_mass ban sparse,div_eq_mul_inv]
  have z := col i
  simp_rw [← target_sub_source g _ i] at z
  rw [sum_sub_distrib] at z
  have bal : ∑ w, leave g ban i c w = ∑ z, enter g ban i c z := by
    simp only [leave,enter]
    rw [sum_comm,(sum_comm (f := fun z j => routed g ban j i c z))]
    simp_rw [step]
    simp only [← sum_div]
    congr 1
    rw [sum_comm, (sum_comm (f := fun j v => transfer g v j i))]
    simp_rw [(transfer_marginals g row _).1,(transfer_marginals g row _).2]
    linarith
  exact ⟨couple_left (fun _ => sum_nonneg (fun _ _ => routed_nonneg g ban sparse ..)) bal,
    couple_right (fun _ => sum_nonneg (fun _ _ => routed_nonneg g ban sparse ..)) bal⟩

variable [Nonempty C]

include sparse in
/-- Rerouting the original transfers, tested against arbitrary functions at
their original rows and their new rows. -/
theorem first_sum (F : R → C → C → ℝ) (H : C → C → C → R → ℝ) :
    (∑ i, ∑ j, ∑ v, ∑ c, ∑ w, portion g ban i j v c w * (F v i j + H i j c w)) =
    (∑ i, ∑ j, ∑ v, transfer g v i j * F v i j) +
    ∑ i, ∑ j, ∑ c, ∑ w, routed g ban i j c w * H i j c w := by
  simp only [mul_add,sum_add_distrib]
  congr 1
  · apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro v _
    have cn : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := C)).ne'
    simp [portion,←sum_mul,←mul_sum,share_mass ban sparse]
    field_simp
  · apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    rw [rotate_sum]
    simp [portion,routed,←sum_mul]

omit [Nonempty C] in
include row col sparse in
/-- Pair the transfers involving the intermediary column. Every departure
and arrival has exactly its specified marginal mass. -/
theorem second_sum (F H : C → C → R → ℝ) :
    (∑ i, ∑ c, ∑ w, ∑ z, paired g ban i c w z * (F i c w + H i c z)) =
    ∑ i, ∑ j, ∑ c, ∑ w, routed g ban i j c w * (F i c w + H j c w) := by
  have A (i c : C) : ∑ w, ∑ z, paired g ban i c w z * F i c w =
      ∑ w, leave g ban i c w * F i c w := by
    simp only [←sum_mul,(paired_marginals g ban sparse row col i c).1]
  have B (i c : C) : ∑ w, ∑ z, paired g ban i c w z * H i c z =
      ∑ z, enter g ban i c z * H i c z := by
    rw [sum_comm]
    simp only [←sum_mul,(paired_marginals g ban sparse row col i c).2]
  simp only [mul_add,sum_add_distrib,A,B,leave,enter,sum_mul]
  congr 1
  · apply sum_congr rfl; intro i _
    exact (rotate_sum (fun j c w => routed g ban i j c w * F i c w)).symm
  · rw [sum_comm (f := fun i j => ∑ c, ∑ w, routed g ban i j c w * H j c w)]
    apply sum_congr rfl; intro i _
    exact (rotate_sum (fun j c w => routed g ban j i c w * H i c w)).symm

end Overfull.V69.Palette.Rectangles
