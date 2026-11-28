import Overfull.PackingError
import Overfull.ExpansionWalks
import Mathlib.Data.Fintype.BigOperators

/-! The signed odd-walk transport in Section 5. Given left and right endpoint
residuals, the construction produces a signed adjustment on actual bipartite
edges, preserving the sum over colors at each edge. -/

namespace Overfull.PaletteTransport

open Finset

variable {A B C : Type*} [DecidableEq A] [DecidableEq B]

/-- The intermediate vertices of a walk of length `2*k+1`, in their order
on alternating shores. The outer endpoints are specified separately. -/
abbrev Middle (A B : Type*) (k : ℕ) := Fin k → B × A

private def point (a : A) (b : B) (u : A) (v : B) : ℝ :=
  if a = u then if b = v then 1 else 0 else 0

/-- Signed edge multiplicity on an odd walk. Repeated visits to the same edge
all contribute, with signs determined by their positions. -/
def signed : (k : ℕ) → A → B → Middle A B k → A → B → ℝ
  | 0, a, b, _, u, v => point a b u v
  | k+1, a, b, p, u, v =>
      point a (p 0).1 u v - point (p 0).2 (p 0).1 u v +
        signed k (p 0).2 b (fun i => p i.succ) u v

/-- Every traversal of the alternating walk is an edge of the given graph. -/
def legal (adj : A → B → Prop) : (k : ℕ) → A → B → Middle A B k → Prop
  | 0, a, b, _ => adj a b
  | k+1, a, b, p =>
      adj a (p 0).1 ∧ adj (p 0).2 (p 0).1 ∧ legal adj k (p 0).2 b (fun i => p i.succ)

private theorem point_zero (adj : A → B → Prop) {a u : A} {b v : B}
    (he : adj a b) (hn : ¬adj u v) : point a b u v = 0 := by
  by_cases ha : a = u
  · subst u
    have h : b ≠ v := fun eq => hn (eq ▸ he)
    simp [point, h]
  · simp [point, ha]

theorem signed_zero (adj : A → B → Prop) (k : ℕ) (a : A) (b : B)
    (p : Middle A B k) (u : A) (v : B) (hn : ¬adj u v)
    (hw : legal adj k a b p) : signed k a b p u v = 0 := by
  induction k generalizing a with
  | zero => exact point_zero adj hw hn
  | succ k ih =>
    rw [signed, point_zero adj hw.1 hn, point_zero adj hw.2.1 hn, ih _ _ hw.2.2]
    ring

variable [Fintype A] [Fintype B]

omit [Fintype A] in
private theorem point_left (a u : A) (b : B) :
    (∑ v : B, point a b u v) = if a = u then 1 else 0 := by
  by_cases h : a = u <;> simp [point, h]

omit [Fintype B] in
private theorem point_right (a : A) (b v : B) :
    (∑ u : A, point a b u v) = if b = v then 1 else 0 := by
  simp [point]

omit [Fintype A] in
theorem signed_left (k : ℕ) (a : A) (b : B) (p : Middle A B k) (u : A) :
    (∑ v : B, signed k a b p u v) = if a = u then 1 else 0 := by
  induction k generalizing a with
  | zero => exact point_left a u b
  | succ k ih =>
    simp only [signed, sum_add_distrib, sum_sub_distrib, point_left, ih]
    ring

omit [Fintype B] in
theorem signed_right (k : ℕ) (a : A) (b : B) (p : Middle A B k) (v : B) :
    (∑ u : A, signed k a b p u v) = if b = v then 1 else 0 := by
  induction k generalizing a with
  | zero => exact point_right a b v
  | succ k ih =>
    simp only [signed, sum_add_distrib, sum_sub_distrib, point_right, ih, sub_self, zero_add]

/-- All legal walks, including repeated edges or vertices. -/
noncomputable def walks (adj : A → B → Prop) (k : ℕ) (a : A) (b : B) :
    Finset (Middle A B k) := by
  classical
  exact univ.filter (legal adj k a b)

/-- The average signed multiplicity of an edge over walks with given ends. -/
noncomputable def kernel (adj : A → B → Prop) (k : ℕ) (a : A) (b : B) (u : A) (v : B) : ℝ :=
  (∑ p ∈ walks adj k a b, signed k a b p u v) / (walks adj k a b).card

private theorem sum_divisor {I : Type*} (t : Finset I) (f : I → ℝ) (d : ℝ) :
    (∑ i ∈ t, f i / d) = (∑ i ∈ t, f i) / d := by
  simp only [div_eq_mul_inv, sum_mul]

theorem kernel_left (adj : A → B → Prop) (k : ℕ) (a : A) (b : B) (u : A)
    (nonempty : (walks adj k a b).Nonempty) :
    (∑ v : B, kernel adj k a b u v) = if a = u then 1 else 0 := by
  classical
  unfold kernel
  rw [sum_divisor, sum_comm]
  simp only [signed_left]
  have nz : ((walks adj k a b).card : ℝ) ≠ 0 := by exact_mod_cast nonempty.card_pos.ne'
  split_ifs <;> simp only [sum_const, nsmul_eq_mul, mul_one, mul_zero, div_self nz, zero_div]

theorem kernel_right (adj : A → B → Prop) (k : ℕ) (a : A) (b : B) (v : B)
    (nonempty : (walks adj k a b).Nonempty) :
    (∑ u : A, kernel adj k a b u v) = if b = v then 1 else 0 := by
  classical
  unfold kernel
  rw [sum_divisor, sum_comm]
  simp only [signed_right]
  have nz : ((walks adj k a b).card : ℝ) ≠ 0 := by exact_mod_cast nonempty.card_pos.ne'
  split_ifs <;> simp only [sum_const, nsmul_eq_mul, mul_one, mul_zero, div_self nz, zero_div]

theorem kernel_zero (adj : A → B → Prop) (k : ℕ) (a : A) (b : B) (u : A) (v : B)
    (hn : ¬adj u v) : kernel adj k a b u v = 0 := by
  classical
  unfold kernel
  have hz (p) (hp : p ∈ walks adj k a b) : signed k a b p u v = 0 :=
    signed_zero adj k a b p u v hn (mem_filter.mp hp).2
  rw [sum_eq_zero hz, zero_div]

/-- The combined amount sent between a pair of endpoints in the two sweeps. -/
noncomputable def share (r : A → C → ℝ) (s : B → C → ℝ) (a : A) (b : B) (c : C) : ℝ :=
  r a c / Fintype.card B + s b c / Fintype.card A -
    (∑ x, r x c) / ((Fintype.card A : ℝ) * Fintype.card B)

variable [Nonempty A] [Nonempty B]

omit [DecidableEq A] [DecidableEq B] in
theorem share_left (r : A → C → ℝ) (s : B → C → ℝ)
    (balance : ∀ c, ∑ a, r a c = ∑ b, s b c) (a : A) (c : C) :
    ∑ b, share r s a b c = r a c := by
  have ha : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hb : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [share, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    sum_divisor, ← balance c]
  field_simp
  ring

omit [DecidableEq A] [DecidableEq B] in
theorem share_right (r : A → C → ℝ) (s : B → C → ℝ) (b : B) (c : C) :
    ∑ a, share r s a b c = s b c := by
  have ha : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hb : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [share, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    sum_divisor]
  field_simp
  ring

omit [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B] in
theorem share_colors [Fintype C] (r : A → C → ℝ) (s : B → C → ℝ)
    (hr : ∀ a, ∑ c, r a c = 0) (hs : ∀ b, ∑ c, s b c = 0) (a : A) (b : B) :
    ∑ c, share r s a b c = 0 := by
  simp only [share, sum_sub_distrib, sum_add_distrib, sum_divisor, hr, hs, zero_div, zero_add]
  rw [sum_comm]
  simp [hr]

/-- The signed adjustment on the color coordinates of an edge. -/
noncomputable def transport (adj : A → B → Prop) (k : ℕ) (r : A → C → ℝ)
    (s : B → C → ℝ) (u : A) (v : B) (c : C) : ℝ :=
  ∑ a, ∑ b, share r s a b c * kernel adj k a b u v

/-- Exact finite transport. The only graph assumption is that every pair of
opposite vertices is joined by a walk of the prescribed odd length. -/
theorem transport_spec [Fintype C] (adj : A → B → Prop) (k : ℕ)
    (paths : ∀ a b, (walks adj k a b).Nonempty) (r : A → C → ℝ) (s : B → C → ℝ)
    (hr : ∀ a, ∑ c, r a c = 0) (hs : ∀ b, ∑ c, s b c = 0)
    (balance : ∀ c, ∑ a, r a c = ∑ b, s b c) :
    (∀ u c, ∑ v, transport adj k r s u v c = r u c) ∧
    (∀ v c, ∑ u, transport adj k r s u v c = s v c) ∧
    (∀ u v, ∑ c, transport adj k r s u v c = 0) ∧
    (∀ u v, ¬adj u v → ∀ c, transport adj k r s u v c = 0) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u c
    unfold transport
    rw [sum_comm]
    simp_rw [sum_comm (s := univ (α := B)) (t := univ (α := B))
      (f := fun v b => share r s _ b c * kernel adj k _ b u v), ← mul_sum]
    simp only [kernel_left adj k _ _ _ (paths _ _)]
    simpa [mul_ite] using share_left r s balance u c
  · intro v c
    unfold transport
    rw [sum_comm]
    simp_rw [sum_comm (s := univ (α := A)) (t := univ (α := B))
      (f := fun u b => share r s _ b c * kernel adj k _ b u v), ← mul_sum]
    simp only [kernel_right adj k _ _ _ (paths _ _)]
    simpa [mul_ite, sum_comm] using share_right r s v c
  · intro u v
    unfold transport
    rw [sum_comm]
    simp_rw [sum_comm (s := univ (α := C)) (t := univ (α := B))
      (f := fun c b => share r s _ b c * kernel adj k _ b u v), ← sum_mul]
    simp [share_colors r s hr hs]
  · intro u v hn c
    simp [transport, kernel_zero adj k _ _ u v hn]

omit [Nonempty A] [Nonempty B] in
/-- Quantitative finite bound in terms of the actual signed walk kernels. -/
theorem transport_bound (adj : A → B → Prop) (k : ℕ) (r : A → C → ℝ) (s : B → C → ℝ)
    (u : A) (v : B) (c : C) (M K : ℝ) (hM : 0 ≤ M)
    (hshare : ∀ a b, |share r s a b c| ≤ M)
    (hK : (∑ a, ∑ b, |kernel adj k a b u v|) ≤ K) :
    |transport adj k r s u v c| ≤ M * K := by
  unfold transport
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ a, ∑ b, M * |kernel adj k a b u v| := by
      apply sum_le_sum
      intro a _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro b _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hshare a b) (abs_nonneg _)
    _ = M * (∑ a, ∑ b, |kernel adj k a b u v|) := by simp only [mul_sum]
    _ ≤ M * K := mul_le_mul_of_nonneg_left hK hM

private def multiplicity : (k : ℕ) → A → B → Middle A B k → A → B → ℝ
  | 0, a, b, _, u, v => point a b u v
  | k+1, a, b, p, u, v =>
      point a (p 0).1 u v + point (p 0).2 (p 0).1 u v +
        multiplicity k (p 0).2 b (fun i => p i.succ) u v

omit [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] in
private theorem abs_signed_le (k : ℕ) (a : A) (b : B) (p : Middle A B k) (u : A) (v : B) :
    |signed k a b p u v| ≤ multiplicity k a b p u v := by
  have pos (x : A) (y : B) : 0 ≤ point x y u v := by unfold point; split_ifs <;> norm_num
  induction k generalizing a with
  | zero => exact (abs_of_nonneg (pos a b)).le
  | succ k ih =>
    rw [signed, multiplicity]
    apply (abs_add_le _ _).trans
    apply add_le_add _ (ih _ _)
    simpa only [abs_of_nonneg (pos _ _)] using
      abs_sub (point a (p 0).1 u v) (point (p 0).2 (p 0).1 u v)

private def consEquiv (X : Type*) (k : ℕ) : X × (Fin k → X) ≃ (Fin (k+1) → X) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv := by rintro ⟨x,f⟩; rfl
  right_inv f := by funext i; exact Fin.cases rfl (fun _ => rfl) i

private theorem sum_middle {X M : Type*} [Fintype X] [AddCommMonoid M] (k : ℕ)
    (f : (Fin (k+1) → X) → M) :
    (∑ p, f p) = ∑ x, ∑ t, f (Fin.cons x t) := by
  rw [← (consEquiv X k).sum_comp f, Fintype.sum_prod_type]
  rfl

omit [Nonempty A] [Nonempty B] in
private theorem all_multiplicities (k : ℕ) (u : A) (v : B) :
    (∑ a, ∑ b, ∑ p : Middle A B k, multiplicity k a b p u v) =
      (2 * k + 1 : ℝ) * ((Fintype.card A : ℝ) * Fintype.card B) ^ k := by
  classical
  induction k with
  | zero => simp [multiplicity, point]
  | succ k ih =>
    simp_rw [sum_middle k, Fintype.sum_prod_type, multiplicity, Fin.cons_zero, Fin.cons_succ,
      sum_add_distrib]
    have first :
        (∑ a : A, ∑ _b : B, ∑ b' : B, ∑ _a' : A, ∑ _p : Middle A B k, point a b' u v) =
          ((Fintype.card A : ℝ) * Fintype.card B) ^ (k+1) := by
      simp [point, pow_succ, Nat.cast_mul]
      ring
    have second :
        (∑ _a : A, ∑ _b : B, ∑ b' : B, ∑ a' : A, ∑ _p : Middle A B k, point a' b' u v) =
          ((Fintype.card A : ℝ) * Fintype.card B) ^ (k+1) := by
      simp [point, pow_succ, Nat.cast_mul]
      ring
    have tail :
        (∑ _a : A, ∑ b : B, ∑ _b' : B, ∑ a' : A, ∑ p : Middle A B k, multiplicity k a' b p u v) =
          ((Fintype.card A : ℝ) * Fintype.card B) *
            ((2 * k + 1 : ℝ) * ((Fintype.card A : ℝ) * Fintype.card B) ^ k) := by
      simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
      rw [sum_comm (s := univ (α := B)) (t := univ (α := A)), ih]
      ring
    rw [first, second, tail, pow_succ, Nat.cast_succ]
    ring

omit [Nonempty A] [Nonempty B] in
/-- A lower bound on the number of legal walks gives a congestion bound,
using the exact number of occurrences of an oriented traversal position. -/
theorem kernel_congestion (adj : A → B → Prop) (k : ℕ) (u : A) (v : B)
    (N : ℝ) (positive : 0 < N) (many : ∀ a b, N ≤ ((walks adj k a b).card : ℝ)) :
    (∑ a, ∑ b, |kernel adj k a b u v|) ≤
      ((2 * k + 1 : ℝ) * ((Fintype.card A : ℝ) * Fintype.card B) ^ k) / N := by
  classical
  let total (a : A) (b : B) := ∑ p : Middle A B k, multiplicity k a b p u v
  have nonneg (a : A) (b : B) (p : Middle A B k) : 0 ≤ multiplicity k a b p u v :=
    (abs_nonneg _).trans (abs_signed_le k a b p u v)
  have bound (a : A) (b : B) : |kernel adj k a b u v| ≤ total a b / N := by
    have partialSum : |∑ p ∈ walks adj k a b, signed k a b p u v| ≤ total a b := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply (sum_le_sum (fun p _ => abs_signed_le k a b p u v)).trans
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => nonneg a b p)
    have hden : |((walks adj k a b).card : ℝ)| = ((walks adj k a b).card : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [kernel, abs_div, hden]
    exact (div_le_div_of_nonneg_right partialSum (Nat.cast_nonneg _)).trans
      (div_le_div_of_nonneg_left (sum_nonneg (fun p _ => nonneg a b p)) positive (many a b))
  calc
    _ ≤ ∑ a, ∑ b, total a b / N := sum_le_sum (fun a _ => sum_le_sum (fun b _ => bound a b))
    _ = _ := by simp only [sum_divisor, total, all_multiplicities]

omit [DecidableEq A] [DecidableEq B] in
theorem share_bound (r : A → C → ℝ) (s : B → C → ℝ) (a : A) (b : B) (c : C) (R : ℝ)
    (hr : ∀ x, |r x c| ≤ R) (hs : ∀ y, |s y c| ≤ R) :
    |share r s a b c| ≤ 2 * R / Fintype.card B + R / Fintype.card A := by
  have ha : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hb : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have sum_r : |∑ x, r x c| ≤ (Fintype.card A : ℝ) * R :=
    (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_sum (s := univ) (fun x _ => hr x))
  unfold share
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  simp only [abs_div, abs_of_nonneg ha.le, abs_of_nonneg hb.le,
    abs_of_nonneg (mul_pos ha hb).le]
  apply (add_le_add (add_le_add (div_le_div_of_nonneg_right (hr a) hb.le)
    (div_le_div_of_nonneg_right (hs b) ha.le))
    (div_le_div_of_nonneg_right sum_r (mul_pos ha hb).le)).trans
  apply le_of_eq
  field_simp
  ring

/-- A bound involving only the shore sizes, the walk length and multiplicity
lower bound, and the original residual amplitude. -/
theorem transport_bound_from_walks (adj : A → B → Prop) (k : ℕ) (r : A → C → ℝ) (s : B → C → ℝ)
    (u : A) (v : B) (c : C) (N R : ℝ) (hN : 0 < N) (hR : 0 ≤ R)
    (many : ∀ a b, N ≤ ((walks adj k a b).card : ℝ))
    (hr : ∀ x, |r x c| ≤ R) (hs : ∀ y, |s y c| ≤ R) :
    |transport adj k r s u v c| ≤ (2 * R / Fintype.card B + R / Fintype.card A) *
      (((2 * k + 1 : ℝ) * ((Fintype.card A : ℝ) * Fintype.card B) ^ k) / N) := by
  exact transport_bound adj k r s u v c _ _ (by positivity)
    (fun a b => share_bound r s a b c R hr hs) (kernel_congestion adj k u v N hN many)

omit [Nonempty A] [Nonempty B] in
private theorem native_first (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj]
    (n : ℕ) (z t : A ⊕ B) :
    (G.finsetWalkLength (n+1) z t).card =
      (∑ a : A, if G.Adj z (.inl a) then (G.finsetWalkLength n (.inl a) t).card else 0) +
      (∑ b : B, if G.Adj z (.inr b) then (G.finsetWalkLength n (.inr b) t).card else 0) := by
  classical
  have h : G.neighborFinset z = univ.filter (G.Adj z) := by ext; simp
  rw [Overfull.Expansion.walk_count_rec, h, sum_filter, Fintype.sum_sum_type]

omit [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B] in
private theorem walks_succ (adj : A → B → Prop) (k : ℕ) (a : A) (b : B)
    [∀ x y, Decidable (adj x y)] :
    (walks adj (k+1) a b).card = ∑ y : B, ∑ x : A,
      if adj a y ∧ adj x y then (walks adj k x b).card else 0 := by
  classical
  have count (j : ℕ) (x : A) (y : B) : (walks adj j x y).card =
      ∑ p : Middle A B j, if legal adj j x y p then 1 else 0 := by
    unfold walks
    rw [card_filter]
  rw [count, sum_middle k, Fintype.sum_prod_type]
  simp only [legal, Fin.cons_zero, Fin.cons_succ]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  by_cases h : adj a y <;> by_cases h' : adj x y <;> simp [h,h',count]

omit [Nonempty A] [Nonempty B] in
/-- Equality with mathlib's count of fixed-length walks in a bipartite graph.
The two summands carry the given shores and their sizes may differ. -/
theorem native_walk_count (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj]
    (ha : ∀ x y : A, ¬G.Adj (.inl x) (.inl y))
    (hb : ∀ x y : B, ¬G.Adj (.inr x) (.inr y))
    (k : ℕ) (a : A) (b : B) :
    (G.finsetWalkLength (2*k+1) (.inl a) (.inr b)).card =
      (walks (fun x y => G.Adj (.inl x) (.inr y)) k a b).card := by
  classical
  induction k generalizing a with
  | zero =>
    rw [Nat.mul_zero, native_first]
    simp only [ha, ite_false, sum_const_zero, zero_add]
    have one (y : B) : (G.finsetWalkLength 0 (.inr y) (.inr b)).card =
        if y = b then 1 else 0 := by
      by_cases h : y = b
      · subst y
        simp [SimpleGraph.finsetWalkLength]
      · simp [SimpleGraph.finsetWalkLength, h]
    simp_rw [one]
    have summand (y : B) :
        (if G.Adj (.inl a) (.inr y) then if y = b then 1 else 0 else 0) =
        (if y = b then if G.Adj (.inl a) (.inr b) then 1 else 0 else 0 : ℕ) := by
      by_cases h : y = b <;> simp [h]
    by_cases he : G.Adj (.inl a) (.inr b) <;> simp [summand, walks, legal, he]
  | succ k ih =>
    rw [show 2*(k+1)+1 = ((2*k+1)+1)+1 by omega, native_first]
    simp only [ha, ite_false, sum_const_zero, zero_add]
    simp_rw [native_first G (2*k+1)]
    simp only [hb, ite_false, sum_const_zero, add_zero, ih]
    rw [walks_succ]
    apply sum_congr rfl
    intro y _
    by_cases h : G.Adj (.inl a) (.inr y)
    · simp only [h, ite_true, true_and]
      apply sum_congr rfl
      intro x _
      by_cases g : G.Adj (.inl x) (.inr y)
      · simp [g, g.symm]
      · have t : ¬G.Adj (.inr y) (.inl x) := fun q => g q.symm
        simp [g,t]
    · simp [h]

/-- The finite graph version of the bounded right inverse. Both shores have
size between `σ*m` and `m`; every pair has at least `β*m^(2*k)` odd walks.
The constant in the entry bound is uniform in the graph order and residuals. -/
theorem signed_adjustment [Fintype C] (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj]
    (ha : ∀ x y : A, ¬G.Adj (.inl x) (.inl y)) (hb : ∀ x y : B, ¬G.Adj (.inr x) (.inr y))
    (k : ℕ) (m σ β R : ℝ) (hm : 0 < m) (hσ : 0 < σ) (hβ : 0 < β) (hR : 0 ≤ R)
    (sizeA : σ*m ≤ Fintype.card A ∧ (Fintype.card A : ℝ) ≤ m)
    (sizeB : σ*m ≤ Fintype.card B ∧ (Fintype.card B : ℝ) ≤ m)
    (many : ∀ a b, β*m^(2*k) ≤ ((G.finsetWalkLength (2*k+1) (.inl a) (.inr b)).card : ℝ))
    (r : A → C → ℝ) (s : B → C → ℝ)
    (hr : ∀ a, ∑ c, r a c = 0) (hs : ∀ b, ∑ c, s b c = 0)
    (balance : ∀ c, ∑ a, r a c = ∑ b, s b c)
    (br : ∀ x c, |r x c| ≤ R) (bs : ∀ y c, |s y c| ≤ R) :
    ∃ h : A → B → C → ℝ,
      (∀ u c, ∑ v, h u v c = r u c) ∧ (∀ v c, ∑ u, h u v c = s v c) ∧
      (∀ u v, ∑ c, h u v c = 0) ∧ (∀ u v, ¬G.Adj (.inl u) (.inr v) → ∀ c, h u v c = 0) ∧
      (∀ u v c, |h u v c| ≤ (3*(2*k+1)/(σ*β)) * (R/m)) := by
  let adj (a : A) (b : B) := G.Adj (.inl a) (.inr b)
  have uniform (a : A) (b : B) : β*m^(2*k) ≤ ((walks adj k a b).card : ℝ) := by
    simpa only [native_walk_count G ha hb] using many a b
  have hn : 0 < β*m^(2*k) := by positivity
  have paths (a : A) (b : B) : (walks adj k a b).Nonempty := by
    apply card_pos.mp
    exact_mod_cast hn.trans_le (uniform a b)
  obtain ⟨left, right, colors, support⟩ := transport_spec adj k paths r s hr hs balance
  refine ⟨transport adj k r s, left, right, colors, support, ?_⟩
  intro u v c
  have raw := transport_bound_from_walks adj k r s u v c _ R hn hR uniform (fun a => br a c)
    (fun b => bs b c)
  have size : 2*R / Fintype.card B + R / Fintype.card A ≤ 3*R/(σ*m) := by
    apply (add_le_add (div_le_div_of_nonneg_left (by positivity) (mul_pos hσ hm) sizeB.1)
      (div_le_div_of_nonneg_left hR (mul_pos hσ hm) sizeA.1)).trans
    apply le_of_eq
    ring
  have product : ((Fintype.card A : ℝ) * Fintype.card B)^k ≤ m^(2*k) := by
    rw [pow_mul, sq]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul sizeA.2 sizeB.2 (by positivity) hm.le) k
  have congestion : ((2*k+1 : ℝ)*((Fintype.card A : ℝ)*Fintype.card B)^k)/(β*m^(2*k)) ≤
      (2*k+1 : ℝ)/β := by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left product (by positivity)) hn.le).trans
    apply le_of_eq
    exact (div_eq_div_iff hn.ne' hβ.ne').mpr (by ring)
  apply (raw.trans (mul_le_mul size congestion (by positivity) (by positivity))).trans
  apply le_of_eq
  ring

end Overfull.PaletteTransport
