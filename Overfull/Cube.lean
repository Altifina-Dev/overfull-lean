import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

namespace Overfull.Cube

open Finset

/-- Two ways of pairing a finite collection of objects admit a common transversal.
Choose one object in each left pair and one in each right pair. -/
theorem commonTransversal {L R : Type*} [Fintype L] [Fintype R]
    (p : L × Bool ≃ R × Bool) :
    ∃ (f : L ≃ R) (b : L → Bool), ∀ i, (p (i, b i)).1 = f i := by
  classical
  let nbr (i : L) : Finset R := {(p (i, false)).1, (p (i, true)).1}
  have hall (s : Finset L) : s.card ≤ (s.biUnion nbr).card := by
    let t := s ×ˢ (univ : Finset Bool)
    have hsub : t.map p.toEmbedding ⊆ s.biUnion nbr ×ˢ (univ : Finset Bool) := by
      intro y hy
      obtain ⟨⟨i, b⟩, hmem, rfl⟩ := mem_map.mp hy
      have hi : i ∈ s := (mem_product.mp hmem).1
      apply mem_product.mpr
      refine ⟨mem_biUnion.mpr ⟨i, hi, ?_⟩, mem_univ _⟩
      cases b <;> simp [nbr]
    have hbound := card_le_card hsub
    simp [t] at hbound
    omega
  obtain ⟨f, hf, hn⟩ := (all_card_le_biUnion_card_iff_existsInjective' nbr).mp hall
  have hs := Fintype.card_congr p
  simp at hs
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by omega⟩)
  have hb (i : L) : ∃ b : Bool, (p (i, b)).1 = e i := by
    have hm := hn i
    simp [nbr] at hm
    rcases hm with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩
  choose b hb using hb
  exact ⟨e, b, hb⟩

/-- Pair up the objects of every even-sized fiber. The index of a pair remembers
the fiber containing its two objects. -/
private theorem pairEvenFibers {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
    (g : E → V) (h : ∀ v, Even (Fintype.card {e // g e = v})) :
    ∃ (m : V → ℕ) (p : (Σ v, Fin (m v)) × Bool ≃ E),
      ∀ i b, g (p (i, b)) = i.1 := by
  classical
  choose m hm using h
  let fiber (v : V) : Fin (m v) × Bool ≃ {e // g e = v} :=
    Fintype.equivOfCardEq (by simp [hm, Nat.mul_two])
  let p := ((Equiv.sigmaProdDistrib (fun v => Fin (m v)) Bool).trans
    (Equiv.sigmaCongrRight fiber)).trans (Equiv.sigmaFiberEquiv g)
  exact ⟨m, p, fun i b => (fiber i.1 (i.2, b)).2⟩

private def sign (b t : Bool) : ℤ := if b = t then 1 else -1

private theorem cancellation {E I V : Type*} [Fintype E] [Fintype I] [DecidableEq V]
    (p : I × Bool ≃ E) (w : E → ℤ) (g : E → V)
    (label : I → V) (choice : I → Bool) (hg : ∀ i b, g (p (i,b)) = label i)
    (hw : ∀ i b, w (p (i,b)) = sign b (choice i)) (v : V) :
    (∑ e, if g e = v then w e else 0) = 0 := by
  classical
  rw [← p.sum_comp (fun e => if g e = v then w e else (0 : ℤ)), Fintype.sum_prod_type]
  apply sum_eq_zero
  intro i _
  simp only [Fintype.sum_bool, hg, hw]
  cases choice i <;> by_cases hv : label i = v <;> simp [sign, hv]

/-- Integral bisection of a bipartite multigraph with even degrees.
Every edge receives a sign +1 or -1 and each fiber of either endpoint map
has total sign zero. Parallel edges have distinct indices in `E`. -/
theorem evenIncidenceSplit {E L R : Type*} [Fintype E] [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (left : E → L) (right : E → R)
    (hl : ∀ i, Even (Fintype.card {e // left e = i}))
    (hr : ∀ j, Even (Fintype.card {e // right e = j})) :
    ∃ w : E → ℤ, (∀ e, w e = 1 ∨ w e = -1) ∧
      (∀ i, (∑ e, if left e = i then w e else 0) = 0) ∧
      (∀ j, (∑ e, if right e = j then w e else 0) = 0) := by
  classical
  obtain ⟨m, p, hp⟩ := pairEvenFibers left hl
  obtain ⟨n, q, hq⟩ := pairEvenFibers right hr
  let perm := p.trans q.symm
  obtain ⟨f, b, hf⟩ := commonTransversal perm
  let w (e : E) := sign (p.symm e).2 (b (p.symm e).1)
  have hw i t : w (p (i,t)) = sign t (b i) := by simp [w]
  let d (j : Σ r, Fin (n r)) := (perm (f.symm j, b (f.symm j))).2
  have mapped i : perm (i,b i) = (f i,d (f i)) := by
    apply Prod.ext
    · exact hf i
    · simp [d]
  have hwq j t : w (q (j,t)) = sign t (d j) := by
    let x := p.symm (q (j,t))
    have hx : perm x = (j,t) := by simp [perm, x]
    have hiff : x.2 = b x.1 ↔ t = d j := by
      constructor
      · intro h
        have hm : perm x = (f x.1, d (f x.1)) := by
          simpa [← h] using mapped x.1
        have hs := hx.symm.trans hm
        exact (congrArg Prod.snd hs).trans (congrArg d (congrArg Prod.fst hs).symm)
      · intro h
        have hm : perm (f.symm j, b (f.symm j)) = (j,t) := by
          simpa [h] using mapped (f.symm j)
        have hs := perm.injective (hx.trans hm.symm)
        rw [hs]
    change sign x.2 (b x.1) = sign t (d j)
    simp only [sign, hiff]
  refine ⟨w, ?_, cancellation p w left Sigma.fst b hp hw,
    cancellation q w right Sigma.fst d hq hwq⟩
  intro e
  simp only [w, sign]
  split <;> simp

/-- Split edge weights one and two into two integral 0/1 weightings with equal
totals at each vertex of each shore. The two edge types index the original
weight-one entries and weight-two entries, respectively. -/
theorem integralWeightSplit {O D L R : Type*} [Fintype O] [Fintype D] [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (lo : O → L) (ro : O → R) (ld : D → L) (rd : D → R)
    (hl : ∀ i, Even (Fintype.card {e // lo e = i} + 2 * Fintype.card {e // ld e = i}))
    (hr : ∀ j, Even (Fintype.card {e // ro e = j} + 2 * Fintype.card {e // rd e = j})) :
    ∃ u v : O ⊕ D → ℤ,
      (∀ e, (u e = 0 ∨ u e = 1) ∧ (v e = 0 ∨ v e = 1)) ∧
      (∀ e, u e + v e = Sum.elim (fun _ => 1) (fun _ => 2) e) ∧
      (∀ i, (∑ e, if Sum.elim lo ld e = i then u e else 0) =
        ∑ e, if Sum.elim lo ld e = i then v e else 0) ∧
      (∀ j, (∑ e, if Sum.elim ro rd e = j then u e else 0) =
        ∑ e, if Sum.elim ro rd e = j then v e else 0) := by
  classical
  have dropDouble {x y : ℕ} (hh : Even (x + 2 * y)) : Even x := by
    obtain ⟨k, hk⟩ := hh
    exact ⟨k - y, by omega⟩
  obtain ⟨w, hw, hlw, hrw⟩ := evenIncidenceSplit lo ro
    (fun i => dropDouble (hl i)) (fun j => dropDouble (hr j))
  let a (e : O) : ℤ := if w e = 1 then 1 else 0
  let b (e : O) : ℤ := 1 - a e
  have hab (e : O) : a e - b e = w e := by
    rcases hw e with h | h <;> simp [a, b, h]
  have eqSums (test : O → Prop) [DecidablePred test]
      (hz : (∑ e, if test e then w e else 0) = 0) :
      (∑ e, if test e then a e else 0) = ∑ e, if test e then b e else 0 := by
    rw [← sub_eq_zero, ← sum_sub_distrib, ← hz]
    apply sum_congr rfl
    intro e _
    by_cases h : test e <;> simp [h, hab]
  refine ⟨Sum.elim a (fun _ => 1), Sum.elim b (fun _ => 1), ?_, ?_, ?_, ?_⟩
  · rintro (e | e)
    · by_cases h : w e = 1 <;> simp [a, b, h]
    · simp
  · rintro (e | e)
    · simp [b]
    · rfl
  · intro i
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    exact congrArg (· + _) (eqSums (fun e => lo e = i) (hlw i))
  · intro j
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    exact congrArg (· + _) (eqSums (fun e => ro e = j) (hrw j))

/-- The first-coordinate preparations in Lemma 5.1. Rows are pairs of cube
points and columns are labels. A zero or one in a half gives the presence
of that label at the point receiving the half. -/
structure HalfSplit {P A : Type*} [Fintype P] [Fintype A]
    (r : ℕ) (initial target : P → A → ℕ) where
  initial0 : P → A → ℕ
  initial1 : P → A → ℕ
  target0 : P → A → ℕ
  target1 : P → A → ℕ
  initial0_le : ∀ p a, initial0 p a ≤ 1
  initial1_le : ∀ p a, initial1 p a ≤ 1
  target0_le : ∀ p a, target0 p a ≤ 1
  target1_le : ∀ p a, target1 p a ≤ 1
  initial_add : ∀ p a, initial0 p a + initial1 p a = initial p a
  target_add : ∀ p a, target0 p a + target1 p a = target p a
  initial0_row : ∀ p, ∑ a, initial0 p a = r
  initial1_row : ∀ p, ∑ a, initial1 p a = r
  target0_row : ∀ p, ∑ a, target0 p a = r
  target1_row : ∀ p, ∑ a, target1 p a = r
  col0 : ∀ a, (∑ p, initial0 p a) = ∑ p, target0 p a
  col1 : ∀ a, (∑ p, initial1 p a) = ∑ p, target1 p a

private theorem sumExtend {E M : Type*} [Fintype E] [AddCommMonoid M]
    (pred : E → Prop) [DecidablePred pred] (f : {e // pred e} → M) :
    (∑ e, if h : pred e then f ⟨e,h⟩ else 0) = ∑ t, f t := by
  rw [← Fintype.sum_subtype_add_sum_subtype pred]
  have yes (e : Subtype pred) :
      (if h : pred e.1 then f ⟨e.1,h⟩ else 0) = f e := by simp [e.2]
  have no (e : {x // ¬ pred x}) :
      (if h : pred e.1 then f ⟨e.1,h⟩ else 0) = 0 := by simp [e.2]
  simp only [yes, no, sum_const_zero, add_zero]

private theorem boundedWeightBisection {E L R : Type*} [Fintype E] [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (left : E → L) (right : E → R) (k : E → ℕ)
    (hk : ∀ e, k e ≤ 2)
    (hl : ∀ i, Even (∑ e, if left e = i then k e else 0))
    (hr : ∀ j, Even (∑ e, if right e = j then k e else 0)) :
    ∃ u v : E → ℕ, (∀ e, u e ≤ 1 ∧ v e ≤ 1 ∧ u e + v e = k e) ∧
      (∀ i, (∑ e, if left e = i then u e else 0) = ∑ e, if left e = i then v e else 0) ∧
      (∀ j, (∑ e, if right e = j then u e else 0) = ∑ e, if right e = j then v e else 0) := by
  classical
  let O := {e // k e = 1}
  have oddEven (test : E → Prop) [DecidablePred test]
      (hh : Even (∑ e, if test e then k e else 0)) :
      Even (Fintype.card {z : O // test z.1}) := by
    have cardOdd : Fintype.card {z : O // test z.1} =
        ∑ e, if test e then k e % 2 else 0 := by
      calc
        _ = ∑ z : O, if test z.1 then (1 : ℕ) else 0 := by
          simpa using (sumExtend (fun z : O => test z.1) (fun _ => (1 : ℕ))).symm
        _ = ∑ e, if _h : k e = 1 then (if test e then (1 : ℕ) else 0) else 0 :=
          (sumExtend (fun e => k e = 1) (fun z => if test z.1 then (1 : ℕ) else 0)).symm
        _ = _ := by
          apply sum_congr rfl
          intro e _
          have := hk e
          by_cases ht : test e <;> by_cases he : k e = 1 <;> simp [ht, he]
          omega
    let n := ∑ e, if test e then k e / 2 else 0
    have decomp : (∑ e, if test e then k e else 0) =
        2*n + ∑ e, if test e then k e % 2 else 0 := by
      rw [show 2*n = ∑ e, 2 * (if test e then k e / 2 else 0) by rw [← mul_sum]]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      by_cases ht : test e <;> simp [ht]
      omega
    obtain ⟨t, ht⟩ := hh
    exact ⟨t - n, by omega⟩
  obtain ⟨s, hs, sl, sr⟩ := evenIncidenceSplit (fun e : O => left e.1) (fun e : O => right e.1)
    (fun i => oddEven (fun e => left e = i) (hl i)) (fun j => oddEven (fun e => right e = j) (hr j))
  let u (e : E) := if h : k e = 1 then (if s ⟨e,h⟩ = 1 then 1 else 0) else k e / 2
  let v (e : E) := k e - u e
  have unit (e : E) : u e ≤ 1 ∧ v e ≤ 1 ∧ u e + v e = k e := by
    have := hk e
    by_cases he : k e = 1
    · by_cases h : s ⟨e,he⟩ = 1 <;> simp [u, v, he, h]
    · simp [u, v, he]
      omega
  have diff (e : E) : (u e : ℤ) - (v e : ℤ) =
      if h : k e = 1 then s ⟨e,h⟩ else 0 := by
    have := hk e
    by_cases he : k e = 1
    · rcases hs ⟨e,he⟩ with h | h <;> simp [u, v, he, h]
    · simp [u, v, he]
      omega
  have balance (test : E → Prop) [DecidablePred test]
      (hz : (∑ z : O, if test z.1 then s z else 0) = 0) :
      (∑ e, if test e then u e else 0) = ∑ e, if test e then v e else 0 := by
    have h : ((∑ e, if test e then u e else 0 : ℕ) : ℤ) -
        ((∑ e, if test e then v e else 0 : ℕ) : ℤ) = 0 := by
      rw [Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib, ← hz,
        ← sumExtend (fun e => k e = 1) (fun z : O => if test z.1 then s z else 0)]
      apply sum_congr rfl
      intro e _
      by_cases ht : test e
      · simpa [ht] using diff e
      · simp [ht]
    omega
  exact ⟨u, v, unit, fun i => balance (fun e => left e = i) (sl i),
    fun j => balance (fun e => right e = j) (sr j)⟩

private theorem sumRow {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I]
    (x : I × A → ℕ) (i : I) :
    (∑ z, if z.1 = i then x z else 0) = ∑ a, x (i,a) := by
  rw [Fintype.sum_prod_type_right]
  simp

private theorem sumCol {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]
    (x : I × A → ℕ) (a : A) :
    (∑ z, if z.2 = a then x z else 0) = ∑ i, x (i,a) := by
  rw [Fintype.sum_prod_type]
  simp

/-- Divide both occurrence matrices between the two values of the first coordinate.
On target rows the assignments to the two halves are reversed. Equality of the
combined column margins then gives matching column counts within each half. -/
theorem existsHalfSplit {P A : Type*} [Fintype P] [Fintype A]
    (r : ℕ) (initial target : P → A → ℕ)
    (hI : ∀ p a, initial p a ≤ 2) (hT : ∀ p a, target p a ≤ 2)
    (hIR : ∀ p, (∑ a, initial p a) = 2*r) (hTR : ∀ p, (∑ a, target p a) = 2*r)
    (hC : ∀ a, (∑ p, initial p a) = ∑ p, target p a) :
    Nonempty (HalfSplit r initial target) := by
  classical
  let W (z : (P ⊕ P) × A) := Sum.elim initial target z.1 z.2
  have bound (z) : W z ≤ 2 := by rcases z with ⟨p | p,a⟩; exact hI p a; exact hT p a
  have row (i : P ⊕ P) : (∑ a, W (i,a)) = 2*r := by
    cases i with
    | inl p => exact hIR p
    | inr p => exact hTR p
  have re (i : P ⊕ P) : Even (∑ z, if z.1 = i then W z else 0) := by
    rw [sumRow, row]
    exact ⟨r, by omega⟩
  have ce (a : A) : Even (∑ z, if z.2 = a then W z else 0) := by
    rw [sumCol, Fintype.sum_sum_type]
    change Even ((∑ p, initial p a) + ∑ p, target p a)
    rw [hC a]
    exact ⟨_, rfl⟩
  obtain ⟨u,v,uv,ur,uc⟩ := boundedWeightBisection Prod.fst Prod.snd W bound re ce
  have rows (i : P ⊕ P) : (∑ a, u (i,a)) = r ∧ (∑ a, v (i,a)) = r := by
    have eqr := ur i
    rw [sumRow, sumRow] at eqr
    have add : (∑ a, u (i,a)) + (∑ a, v (i,a)) = 2*r := by
      rw [← sum_add_distrib, ← row i]
      exact sum_congr rfl (fun a _ => (uv (i,a)).2.2)
    omega
  have cols (a : A) :
      (∑ p, u (Sum.inl p,a)) = (∑ p, v (Sum.inr p,a)) ∧
      (∑ p, v (Sum.inl p,a)) = (∑ p, u (Sum.inr p,a)) := by
    have eqc := uc a
    rw [sumCol, sumCol, Fintype.sum_sum_type, Fintype.sum_sum_type] at eqc
    have leftSum : (∑ p, u (Sum.inl p,a)) + (∑ p, v (Sum.inl p,a)) = ∑ p, initial p a := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun p _ => (uv (Sum.inl p,a)).2.2)
    have rightSum : (∑ p, u (Sum.inr p,a)) + (∑ p, v (Sum.inr p,a)) = ∑ p, target p a := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun p _ => (uv (Sum.inr p,a)).2.2)
    have := hC a
    omega
  exact ⟨{
    initial0 := fun p a => u (Sum.inl p,a)
    initial1 := fun p a => v (Sum.inl p,a)
    target0 := fun p a => v (Sum.inr p,a)
    target1 := fun p a => u (Sum.inr p,a)
    initial0_le := fun p a => (uv (Sum.inl p,a)).1
    initial1_le := fun p a => (uv (Sum.inl p,a)).2.1
    target0_le := fun p a => (uv (Sum.inr p,a)).2.1
    target1_le := fun p a => (uv (Sum.inr p,a)).1
    initial_add := fun p a => (uv (Sum.inl p,a)).2.2
    target_add := fun p a => (Nat.add_comm _ _).trans (uv (Sum.inr p,a)).2.2
    initial0_row := fun p => (rows (Sum.inl p)).1
    initial1_row := fun p => (rows (Sum.inl p)).2
    target0_row := fun p => (rows (Sum.inr p)).2
    target1_row := fun p => (rows (Sum.inr p)).1
    col0 := fun a => (cols a).1
    col1 := fun a => (cols a).2 }⟩

end Overfull.Cube
