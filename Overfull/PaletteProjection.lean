import Overfull.PackingError

/-! Projection of a fractional adjustment onto the colours allowed at
both ends of each edge, as used in Section 5.3. -/

namespace Overfull.PaletteProjection
open Finset

variable {E C : Type*} [Fintype C] [DecidableEq C]

/-- The mass erased from one row of the adjustment matrix. -/
noncomputable def erased (allowed : E → Finset C) (h : E → C → ℝ) (e : E) : ℝ :=
  ∑ c ∈ (allowed e)ᶜ, h e c

/-- Split the erased signed mass uniformly among all legal colours. -/
noncomputable def project (allowed : E → Finset C) (h : E → C → ℝ) (e : E) (c : C) : ℝ :=
  if c ∈ allowed e then h e c + erased allowed h e / (allowed e).card else 0

theorem allowed_only (allowed : E → Finset C) (h : E → C → ℝ) (e : E) {c : C}
    (forbidden : c ∉ allowed e) : project allowed h e c = 0 := by
  simp [project, forbidden]

theorem preserves_edge_sum (allowed : E → Finset C) (h : E → C → ℝ) (e : E)
    (nonempty : (allowed e).Nonempty) :
    ∑ c, project allowed h e c = ∑ c, h e c := by
  have ne : ((allowed e).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr nonempty).ne'
  have all : univ.filter (fun c => c ∈ allowed e) = allowed e := by ext; simp
  rw [← Finset.sum_add_sum_compl (allowed e) (h e)]
  simp only [project, ← Finset.sum_filter, all, sum_add_distrib,
    sum_const, nsmul_eq_mul]
  unfold erased
  field_simp

theorem erased_bound (allowed : E → Finset C) (h : E → C → ℝ) (e : E)
    {u : ℝ} (bound : ∀ c, |h e c| ≤ u) :
    |erased allowed h e| ≤ ((allowed e)ᶜ.card : ℝ) * u := by
  exact (abs_sum_le_sum_abs _ _).trans (by
    simpa using sum_le_sum (s := (allowed e)ᶜ) (fun c _ => bound c))

theorem entry_bound (allowed : E → Finset C) (h : E → C → ℝ) (e : E) (c : C)
    {u b k : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) (hk : 0 < k)
    (bound : ∀ a, |h e a| ≤ u) (holes : ((allowed e)ᶜ.card : ℝ) ≤ b)
    (kept : k ≤ ((allowed e).card : ℝ)) :
    |project allowed h e c| ≤ (1+b/k)*u := by
  have pos := hk.trans_le kept
  by_cases hc : c ∈ allowed e
  · simp only [project, hc, ite_true]
    apply (abs_add_le ..).trans
    rw [abs_div, abs_of_pos pos]
    have err := (erased_bound allowed h e bound).trans (mul_le_mul_of_nonneg_right holes hu)
    have quotient := (div_le_div_of_nonneg_right err pos.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hb hu) hk kept)
    calc
      _ ≤ u+(b*u)/k := add_le_add (bound c) quotient
      _ = _ := by ring
  · rw [allowed_only allowed h e hc, abs_zero]
    positivity

/-- For a fixed allowed vertex--colour incidence, let `S` be the original
edges at the vertex. At most `l` of these lose that colour at their far end.
At most `b` colours are forbidden on any one edge and at least `k` remain.
The discrepancy from the desired correction is at most
`(l + |S| * b / k) * u`, where `u` bounds an entry of the unprojected
adjustment. This is the estimate that makes the iteration contract. -/
theorem incidence_error (allowed : E → Finset C) (h : E → C → ℝ)
    (S : Finset E) (c : C) {u b k l : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) (hk : 0 < k)
    (bound : ∀ e ∈ S, ∀ a, |h e a| ≤ u)
    (holes : ∀ e ∈ S, ((allowed e)ᶜ.card : ℝ) ≤ b)
    (kept : ∀ e ∈ S, k ≤ ((allowed e).card : ℝ))
    (lost : ((S.filter (fun e => c ∉ allowed e)).card : ℝ) ≤ l) :
    |(∑ e ∈ S, project allowed h e c) - ∑ e ∈ S, h e c| ≤
      (l + S.card * (b / k)) * u := by
  classical
  let bad := S.filter (fun e => c ∉ allowed e)
  let good := S.filter (fun e => ¬c ∉ allowed e)
  let diff (e : E) := project allowed h e c - h e c
  have bad_sum : (∑ e ∈ bad, |diff e|) ≤ l*u := calc
    _ ≤ ∑ _e ∈ bad, u := sum_le_sum fun e he => by
      have ⟨mem, missing⟩ := mem_filter.mp he
      simpa [diff, project, missing] using bound e mem c
    _ ≤ _ := by simpa [bad] using mul_le_mul_of_nonneg_right lost hu
  have good_sum : (∑ e ∈ good, |diff e|) ≤ S.card * ((b*u)/k) := calc
    _ ≤ ∑ _e ∈ good, (b*u)/k := sum_le_sum fun e he => by
      have ⟨mem, present⟩ := mem_filter.mp he
      have pos := hk.trans_le (kept e mem)
      have err := (erased_bound allowed h e (bound e mem)).trans (mul_le_mul_of_nonneg_right (holes e mem) hu)
      have permitted : c ∈ allowed e := not_not.mp present
      simp only [diff, project, permitted, ite_true, add_sub_cancel_left, abs_div, abs_of_pos pos]
      exact (div_le_div_of_nonneg_right err pos.le).trans
        (div_le_div_of_nonneg_left (mul_nonneg hb hu) hk (kept e mem))
    _ ≤ _ := by
      have sub : (good.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card (filter_subset _ _)
      simpa using mul_le_mul_of_nonneg_right sub (div_nonneg (mul_nonneg hb hu) hk.le)
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs diff S).trans
  have partition := sum_filter_add_sum_filter_not (s := S) (fun e => c ∉ allowed e) (fun e => |diff e|)
  change (∑ e ∈ bad, |diff e|) + (∑ e ∈ good, |diff e|) = _ at partition
  rw [← partition]
  calc
    _ ≤ _ := add_le_add bad_sum good_sum
    _ = _ := by ring

omit [Fintype C] in
/-- Before correcting the weights, distribute each original edge uniformly
among its common colours. The same row and column omission bound controls
both sides of the initial error at an allowed vertex--colour pair. -/
theorem initial_discrepancy (allowed : E → Finset C) (S : Finset E) (c : C) {d q : ℝ}
    (hq : 0 ≤ q) (pos : 0 < d-q) (deg : (S.card : ℝ) ≤ d)
    (count : d-q ≤ ((S.filter (fun e => c ∈ allowed e)).card : ℝ))
    (row : ∀ e ∈ S, d-q ≤ ((allowed e).card : ℝ) ∧ ((allowed e).card : ℝ) ≤ d) :
    |(∑ e ∈ S, if c ∈ allowed e then (1 : ℝ) / (allowed e).card else 0) - 1| ≤ q / (d-q) := by
  classical
  let T := S.filter (fun e => c ∈ allowed e)
  have hd : 0 < d := by linarith
  have low : (d-q)/d ≤ ∑ e ∈ T, (1 : ℝ) / (allowed e).card := by
    calc
      _ ≤ (T.card : ℝ) / d := div_le_div_of_nonneg_right count hd.le
      _ = ∑ _e ∈ T, (1 : ℝ) / d := by simp [div_eq_mul_inv]
      _ ≤ _ := sum_le_sum fun e he => by
        have bounds := row e (mem_filter.mp he).1
        exact div_le_div_of_nonneg_left zero_le_one (pos.trans_le bounds.1) bounds.2
  have high : (∑ e ∈ T, (1 : ℝ) / (allowed e).card) ≤ d/(d-q) := by
    calc
      _ ≤ ∑ _e ∈ T, (1 : ℝ)/(d-q) := sum_le_sum fun e he =>
        div_le_div_of_nonneg_left zero_le_one pos (row e (mem_filter.mp he).1).1
      _ = (T.card : ℝ)/(d-q) := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right
        ((show (T.card : ℝ) ≤ S.card by exact_mod_cast card_le_card (filter_subset _ _)).trans deg) pos.le
  rw [← sum_filter]
  have comp := div_le_div_of_nonneg_left hq pos (by linarith : d-q ≤ d)
  apply abs_le.mpr
  constructor
  · have eq : (d-q)/d = 1-q/d := by field_simp
    rw [eq] at low
    linarith
  · have eq : d/(d-q) = 1+q/(d-q) := by field_simp; ring
    rw [eq] at high
    linarith

open Filter Topology in
/-- Geometric corrections give exact limiting edge sums. The bound on the
change of each weight can be compared directly with its initial distance
from either endpoint of the allowed interval. -/
theorem exact_weights_of_geometric_corrections {A I : Type*} (support : I → Finset A)
    (w : ℕ → A → ℝ) (demand : I → ℝ) (K B : ℝ)
    (step : ∀ n x, |w (n+1) x - w n x| ≤ K * (1/2 : ℝ)^n)
    (errors : ∀ n i, |(∑ x ∈ support i, w n x) - demand i| ≤ B * (1/2 : ℝ)^n) :
    ∃ f : A → ℝ, (∀ x, Tendsto (fun n => w n x) atTop (𝓝 (f x))) ∧
      (∀ x, |f x - w 0 x| ≤ 2*K) ∧ ∀ i, ∑ x ∈ support i, f x = demand i := by
  classical
  let delta (x : A) (n : ℕ) := w (n+1) x - w n x
  have geom : HasSum (fun n : ℕ => K * (1/2 : ℝ)^n) (2*K) := by
    convert (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1/2:ℝ) < 1 by norm_num)).mul_left K using 1
    ring
  have absStep (x : A) (n : ℕ) : ‖delta x n‖ ≤ K * (1/2 : ℝ)^n := step n x
  have sums (x : A) := Summable.of_norm_bounded geom.summable (absStep x)
  let f (x : A) := w 0 x + ∑' n, delta x n
  have converges (x : A) : Tendsto (fun n => w n x) atTop (𝓝 (f x)) := by
    have telescope (n : ℕ) : w 0 x + ∑ j ∈ range n, delta x j = w n x := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ← add_assoc, ih]; simp [delta]
    have lim := (tendsto_const_nhds (x := w 0 x)).add (sums x).hasSum.tendsto_sum_nat
    simpa only [telescope] using lim
  refine ⟨f, converges, ?_, ?_⟩
  · intro x
    simpa [f, Real.norm_eq_abs] using (sums x).hasSum.norm_le_of_bounded geom (absStep x)
  · intro i
    have lim := tendsto_finsetSum (support i) (fun x _ => converges x)
    have bound := le_of_tendsto_of_tendsto' (lim.sub (tendsto_const_nhds (x := demand i))).abs
      (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) < 1 by norm_num))) (fun n => errors n i)
    apply sub_eq_zero.mp
    simpa using bound

open Filter Topology in
/-- A bounded unrestricted correction for each residual gives exact
nonnegative fractional palette weights. Projection, choice of successive
corrections and convergence are all part of the proof. A column indexes
one prescribed vertex--colour pair and `star i` contains its incident
original edges. -/
theorem fractional_of_unrestricted_correction {I : Type*}
    (allowed : E → Finset C) (star : I → Finset E) (color : I → C)
    (w₀ : E → C → ℝ) (B K b k l D cap : ℝ)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hb : 0 ≤ b) (hk : 0 < k)
    (holes : ∀ e, ((allowed e)ᶜ.card : ℝ) ≤ b)
    (kept : ∀ e, k ≤ ((allowed e).card : ℝ))
    (degree : ∀ i, ((star i).card : ℝ) ≤ D)
    (lost : ∀ i, (((star i).filter (fun e => color i ∉ allowed e)).card : ℝ) ≤ l)
    (factor : (l + D*(b/k))*K ≤ 1/2)
    (margin : ∀ e c, c ∈ allowed e →
      2*((1+b/k)*K*B) ≤ w₀ e c ∧ w₀ e c + 2*((1+b/k)*K*B) ≤ cap)
    (initial : ∀ e, (∑ c, w₀ e c) = 1 ∧ ∀ c ∉ allowed e, w₀ e c = 0)
    (initial_error : ∀ i, |(∑ e ∈ star i, w₀ e (color i)) - 1| ≤ B)
    (lift : ∀ (w : E → C → ℝ) (ρ : ℝ), 0 ≤ ρ →
      (∀ e, (∑ c, w e c) = 1 ∧ ∀ c ∉ allowed e, w e c = 0) →
      (∀ i, |(∑ e ∈ star i, w e (color i)) - 1| ≤ ρ) →
      ∃ h : E → C → ℝ, (∀ e, ∑ c, h e c = 0) ∧
        (∀ i, (∑ e ∈ star i, h e (color i)) = 1 - ∑ e ∈ star i, w e (color i)) ∧
        ∀ e c, |h e c| ≤ K*ρ) :
    ∃ f : E → C → ℝ, (∀ e, (∑ c, f e c) = 1 ∧ ∀ c ∉ allowed e, f e c = 0) ∧
      (∀ i, ∑ e ∈ star i, f e (color i) = 1) ∧
      ∀ e c, c ∈ allowed e → 0 ≤ f e c ∧ f e c ≤ cap := by
  classical
  let R (n : ℕ) := B*(1/2 : ℝ)^n
  let Stage (n : ℕ) := { w : E → C → ℝ //
    (∀ e, (∑ c, w e c) = 1 ∧ ∀ c ∉ allowed e, w e c = 0) ∧
    (∀ i, |(∑ e ∈ star i, w e (color i)) - 1| ≤ R n) }
  have move (n : ℕ) (w : Stage n) :
      ∃ z : Stage (n+1), ∀ e c, |z.val e c - w.val e c| ≤ (1+b/k)*K*R n := by
    have nonneg : 0 ≤ R n := by dsimp [R]; positivity
    have ku := mul_nonneg hK nonneg
    obtain ⟨h, zero, corrective, hbound⟩ := lift w.val (R n) nonneg w.property.1 w.property.2
    let z e c := w.val e c + project allowed h e c
    refine ⟨⟨z, ?_, ?_⟩, ?_⟩
    · intro e
      have existsC := card_pos.mp (show 0 < (allowed e).card by exact_mod_cast hk.trans_le (kept e))
      exact ⟨by simp [z, sum_add_distrib, preserves_edge_sum allowed h e existsC, zero e, (w.property.1 e).1],
        fun c hc => by simp [z, (w.property.1 e).2 c hc, allowed_only allowed h e hc]⟩
    · intro i
      have estimate := incidence_error allowed h (star i) (color i) ku hb hk
        (fun e _ => hbound e) (fun e _ => holes e) (fun e _ => kept e) (lost i)
      have same : (∑ e ∈ star i, z e (color i)) - 1 =
          (∑ e ∈ star i, project allowed h e (color i)) - ∑ e ∈ star i, h e (color i) := by
        simp only [z, sum_add_distrib, corrective]
        ring
      rw [same]
      apply estimate.trans
      have deg := mul_le_mul_of_nonneg_right (degree i) (div_nonneg hb hk.le)
      have coeff := (mul_le_mul_of_nonneg_right (add_le_add_right deg l) hK).trans factor
      calc
        _ = ((l + (star i).card*(b/k))*K)*R n := by ring
        _ ≤ (1/2)*R n := mul_le_mul_of_nonneg_right coeff nonneg
        _ = _ := by dsimp [R]; rw [pow_succ]; ring
    · intro e c
      have estimate := entry_bound allowed h e c ku hb hk (hbound e) (holes e) (kept e)
      simpa [z, mul_assoc] using estimate
  let start : Stage 0 := ⟨w₀, initial, by simpa [R] using initial_error⟩
  let chain : ∀ n, Stage n := fun n => Nat.rec start (fun j w => (move j w).choose) n
  let W (n : ℕ) (a : E × C) := (chain n).val a.1 a.2
  let side (i : I) := (star i).map (Function.Embedding.sectL E (color i))
  have nextEq (n : ℕ) : chain (n+1) = (move n (chain n)).choose := rfl
  have step (n : ℕ) (a : E × C) : |W (n+1) a - W n a| ≤ ((1+b/k)*K*B)*(1/2:ℝ)^n := by
    simp only [W, nextEq, mul_assoc]
    simpa only [R, mul_assoc] using (move n (chain n)).choose_spec a.1 a.2
  have errors (n : ℕ) (i : I) : |(∑ x ∈ side i, W n x) - 1| ≤ B*(1/2:ℝ)^n := by
    simpa [side, W, R] using (chain n).property.2 i
  obtain ⟨f, conv, perturb, cols⟩ := exact_weights_of_geometric_corrections side W
    (fun _ => 1) _ _ step errors
  refine ⟨fun e c => f (e,c), ?_, ?_, ?_⟩
  · intro e
    refine ⟨?_, ?_⟩
    · have tend := tendsto_finsetSum (univ : Finset C) (fun c _ => conv (e,c))
      have rows (n : ℕ) : ∑ c, W n (e,c) = 1 := ((chain n).property.1 e).1
      exact tendsto_nhds_unique tend (by simpa only [rows] using (tendsto_const_nhds (x := (1:ℝ)) (f := atTop)))
    · intro c hc
      have absent (n : ℕ) : W n (e,c) = 0 := ((chain n).property.1 e).2 c hc
      exact tendsto_nhds_unique (conv (e,c)) (by simp only [absent]; exact tendsto_const_nhds)
  · intro i
    simpa [side] using cols i
  · intro e c hc
    have h := abs_le.mp (perturb (e,c))
    change -_ ≤ f (e,c) - w₀ e c ∧ f (e,c) - w₀ e c ≤ _ at h
    obtain ⟨lo,hi⟩ := margin e c hc
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

end Overfull.PaletteProjection
