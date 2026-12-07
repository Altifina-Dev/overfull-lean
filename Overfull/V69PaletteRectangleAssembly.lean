import Overfull.V69PaletteRectangleRouting
import Mathlib.Data.Fintype.BigOperators

/-! The two rectangle families obtained by routing and pairing transfers. -/

namespace Overfull.V69.Palette.Rectangles
open Finset
open scoped Classical

variable {R C : Type*}

structure Rectangle (R C : Type*) where
  v : R
  w : R
  i : C
  j : C

def Rectangle.eval (t : Rectangle R C) (f : R → C → ℝ) :=
  (f t.v t.j - f t.v t.i) + (f t.w t.i - f t.w t.j)

def Rectangle.ends (t : Rectangle R C) (f : R → C → ℝ) :=
  (f t.v t.j + f t.v t.i) + (f t.w t.i + f t.w t.j)

def Rectangle.Allowed (t : Rectangle R C) (ban : C → Finset R) : Prop :=
  t.v ∉ ban t.i ∧ t.v ∉ ban t.j ∧ t.w ∉ ban t.i ∧ t.w ∉ ban t.j

abbrev Term (R C : Type*) := (C × C × R × C × R) ⊕ (C × C × R × R)

def rect : Term R C → Rectangle R C
  | .inl (i,j,v,_,w) => ⟨v,w,i,j⟩
  | .inr (i,c,w,z) => ⟨w,z,i,c⟩

variable [Fintype R] [Fintype C] [DecidableEq R]
variable (g : R → C → ℝ) (ban : C → Finset R)

noncomputable def mass : Term R C → ℝ
  | .inl (i,j,v,c,w) => portion g ban i j v c w
  | .inr (i,c,w,z) => paired g ban i c w z

variable (sparse : ∀ i, 12*(ban i).card ≤ Fintype.card R)
variable [Nonempty R]
variable (row : ∀ v, ∑ i, g v i = 0) (col : ∀ i, ∑ v, g v i = 0)

include sparse in
theorem mass_nonneg (t : Term R C) : 0 ≤ mass g ban t := by
  rcases t with ⟨i,j,v,c,w⟩ | ⟨i,c,w,z⟩
  · exact portion_nonneg g ban sparse ..
  · exact paired_nonneg g ban sparse ..

omit [Nonempty R] in
private theorem share_allowed {i j c : C} {w : R} (h : 0 < share ban i j c w) :
    w ∉ ban i ∧ w ∉ ban j ∧ w ∉ ban c := by
  by_contra! contra
  have off : w ∉ common ban i j c := by simpa [common] using contra
  simp [share,spread,off] at h

include sparse in
theorem mass_allowed (zero : ∀ v i, v ∈ ban i → g v i = 0) {t : Term R C}
    (pos : 0 < mass g ban t) : (rect t).Allowed ban := by
  have step {i j c : C} {w : R} (p : 0 < routed g ban i j c w) :=
    share_allowed ban (pos_of_mul_pos_right p (sum_nonneg (fun _ _ => transfer_nonneg ..)))
  rcases t with ⟨i,j,v,c,w⟩ | ⟨i,c,w,z⟩
  · change 0 < transfer g v i j * share ban i j c w at pos
    have gh := transfer_support (pos_of_mul_pos_left pos (share_bounds ban sparse i j c w).1)
    have sh := share_allowed ban (pos_of_mul_pos_right pos (transfer_nonneg ..))
    exact ⟨fun h => gh.1.ne (zero v i h),fun h => gh.2.ne' (zero v j h),sh.1,sh.2.1⟩
  · change 0 < couple (leave g ban i c) (enter g ban i c) w z at pos
    have lp : 0 < leave g ban i c w := by
      by_contra! h
      have lz := h.antisymm (sum_nonneg (fun _ _ => routed_nonneg g ban sparse ..))
      simp [couple,lz] at pos
    have ep : 0 < enter g ban i c z := by
      by_contra! h
      have ez := h.antisymm (sum_nonneg (fun _ _ => routed_nonneg g ban sparse ..))
      simp [couple,ez] at pos
    obtain ⟨j,_,hj⟩ := (sum_pos_iff_of_nonneg (fun _ _ => routed_nonneg g ban sparse ..)).mp lp
    obtain ⟨k,_,hk⟩ := (sum_pos_iff_of_nonneg (fun _ _ => routed_nonneg g ban sparse ..)).mp ep
    exact ⟨(step hj).1,(step hj).2.2,(step hk).2.1,(step hk).2.2⟩

variable [Nonempty C]

include row col sparse in
theorem total_eval (f : R → C → ℝ) :
    ∑ t : Term R C, mass g ban t * (rect t).eval f = ∑ v, ∑ i, g v i * f v i := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,mass,rect,Rectangle.eval]
  rw [first_sum g ban sparse (fun v i j => f v j - f v i)
    (fun i j _ w => f w i - f w j),
    second_sum g ban sparse row col (fun i c w => f w c - f w i)
      (fun i c z => f z i - f z c),add_assoc]
  simp only [← sum_add_distrib,←mul_add]
  have cancel (i j c : C) (w : R) :
      f w i - f w j + (f w c - f w i + (f w j - f w c)) = 0 := by ring
  simp only [cancel,mul_zero,sum_const_zero,add_zero]
  rw [← rotate_sum (fun v i j => transfer g v i j * (f v j - f v i))]
  apply sum_congr rfl; intro v _
  simp only [mul_sub,sum_sub_distrib]
  rw [sum_comm (f := fun i j => transfer g v i j * f v j)]
  simp only [←sum_mul,(transfer_marginals g row v).1,(transfer_marginals g row v).2,
    ←sum_sub_distrib,←sub_mul,target_sub_source]

include row col sparse in
theorem total_ends (f : R → C → ℝ) :
    ∑ t : Term R C, mass g ban t * (rect t).ends f =
      (∑ v, ∑ i, |g v i| * f v i) +
      ∑ i, ∑ j, ∑ c, ∑ w, routed g ban i j c w *
        (2*(f w i + f w j + f w c)) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,mass,rect,Rectangle.ends]
  rw [first_sum g ban sparse (fun v i j => f v j + f v i)
    (fun i j _ w => f w i + f w j),
    second_sum g ban sparse row col (fun i c w => f w c + f w i)
      (fun i c z => f z i + f z c),add_assoc]
  congr 1
  · rw [← rotate_sum (fun v i j => transfer g v i j * (f v j + f v i))]
    apply sum_congr rfl; intro v _
    simp only [mul_add,sum_add_distrib]
    rw [sum_comm (f := fun i j => transfer g v i j * f v j)]
    simp only [←sum_mul,(transfer_marginals g row v).1,(transfer_marginals g row v).2,
      ←sum_add_distrib,←add_mul,target_add_source]
  · simp only [← sum_add_distrib,←mul_add]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro c _
    apply sum_congr rfl; intro w _
    ring

end Overfull.V69.Palette.Rectangles
