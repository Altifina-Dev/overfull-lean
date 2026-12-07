import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-! The integer thresholds and the count of disjoint tight odd sets in §1.1
of the multigraph manuscript. The two density inequalities use the structural
theorem's parameter `c = 1/2` and have their denominators cleared. -/

namespace Overfull.V64

private theorem exists_capacity (D : ℕ) {r : ℕ} (hr : 0 < r) :
    ∃ t : ℕ, D ≤ r * (2 * t + 1) := by
  refine ⟨D, ?_⟩
  calc
    D ≤ 2 * D + 1 := by omega
    _ = 1 * (2 * D + 1) := by simp
    _ ≤ r * (2 * D + 1) := Nat.mul_le_mul_right _ hr

/-- The least positive even order `q` for which `D ≤ r * (q - 1)`. -/
noncomputable def evenOrder (D r : ℕ) (hr : 0 < r) : ℕ :=
  2 * Nat.find (exists_capacity D hr) + 2

theorem evenOrder_two_le (D : ℕ) {r : ℕ} (hr : 0 < r) :
    2 ≤ evenOrder D r hr := by
  unfold evenOrder
  omega

theorem evenOrder_even (D : ℕ) {r : ℕ} (hr : 0 < r) :
    Even (evenOrder D r hr) := by
  refine ⟨Nat.find (exists_capacity D hr) + 1, ?_⟩
  unfold evenOrder
  omega

/-- Testing an even order for capacity is equivalent to comparison with `q`. -/
theorem evenOrder_le_iff {D r : ℕ} (hr : 0 < r) (a : ℕ) :
    evenOrder D r hr ≤ 2 * (a + 1) ↔ D ≤ r * (2 * a + 1) := by
  unfold evenOrder
  constructor
  · intro h
    apply (Nat.find_spec (exists_capacity D hr)).trans
    exact Nat.mul_le_mul_left _ (by omega)
  · intro h
    have := Nat.find_min' (exists_capacity D hr) h
    omega

theorem evenOrder_capacity (D : ℕ) {r : ℕ} (hr : 0 < r) :
    D ≤ r * (evenOrder D r hr - 1) := by
  have h := Nat.find_spec (exists_capacity D hr)
  unfold evenOrder
  simpa only [show ∀ t : ℕ, 2 * t + 2 - 1 = 2 * t + 1 by intro t; omega] using h

theorem evenOrder_isLeast (D : ℕ) {r : ℕ} (hr : 0 < r) :
    IsLeast {q : ℕ | 0 < q ∧ Even q ∧ D ≤ r * (q - 1)} (evenOrder D r hr) := by
  have htwo := evenOrder_two_le D hr
  refine ⟨⟨by omega, evenOrder_even D hr, evenOrder_capacity D hr⟩, ?_⟩
  rintro q ⟨hq, ⟨u, hu⟩, hcap⟩
  let a := u - 1
  have eq : q = 2 * (a + 1) := by dsimp only [a]; omega
  rw [eq]
  apply (evenOrder_le_iff hr a).mpr
  simpa only [show q - 1 = 2 * a + 1 by omega] using hcap

/-- The strict predecessor bound `q - 3 < D/r`, including `q = 2`. -/
theorem evenOrder_predecessor (D : ℕ) {r : ℕ} (hr : 0 < r) :
    evenOrder D r hr * r < D + 3 * r := by
  let t := Nat.find (exists_capacity D hr)
  change (2 * t + 2) * r < D + 3 * r
  cases ht : t with
  | zero => nlinarith only [hr]
  | succ a =>
    have ha : a < t := by omega
    have h := lt_of_not_ge (Nat.find_min (exists_capacity D hr) ha)
    nlinarith only [h]

/-- Strict comparison with the capacity at `2*m` also covers `m = 0`,
where the natural subtraction in the threshold is truncated. -/
theorem discrete_threshold_iff {D r : ℕ} (hD : 0 < D) (hr : 0 < r) (m : ℕ) :
    r * (2 * m - 1) < D ↔ 2 * m < evenOrder D r hr := by
  cases m with
  | zero =>
    have := evenOrder_two_le D hr
    simpa using (show 0 < D ↔ 0 < evenOrder D r hr by omega)
  | succ a =>
    rw [show 2 * (a + 1) - 1 = 2 * a + 1 by omega]
    simpa only [not_le] using not_congr (evenOrder_le_iff (D := D) hr a).symm

/-- The sharp general threshold includes order `4*q`. -/
theorem general_threshold_iff {n D r : ℕ} (hD : 0 < D) (hr : 0 < r) :
    r * (2 * ((n - 1) / 8) - 1) < D ↔ n ≤ 4 * evenOrder D r hr := by
  rw [discrete_threshold_iff hD hr]
  obtain ⟨a, ha⟩ := evenOrder_even D hr
  have := evenOrder_two_le D hr
  omega

/-- The sharp regular threshold excludes order `5*q`. -/
theorem regular_threshold_iff {n D r : ℕ} (hD : 0 < D) (hr : 0 < r) :
    r * (2 * (n / 10) - 1) < D ↔ n < 5 * evenOrder D r hr := by
  rw [discrete_threshold_iff hD hr]
  obtain ⟨a, ha⟩ := evenOrder_even D hr
  omega

/-- The general structural density range at `c = 1/2`. -/
theorem general_density {n D r : ℕ} (hD : 0 < D) (hr : 0 < r) (hn : 165 ≤ n)
    (hdeg : r * (2 * ((n - 1) / 8) - 1) < D) : 2 * n * r < 9 * D := by
  have hq := (general_threshold_iff hD hr).mp hdeg
  have room : 2 * n + 27 ≤ 9 * evenOrder D r hr := by omega
  nlinarith only [Nat.mul_le_mul_right r room, evenOrder_predecessor D hr]

/-- The regular structural density range at `c = 1/2`. -/
theorem regular_density {n D r : ℕ} (hD : 0 < D) (hr : 0 < r) (hn : 165 ≤ n)
    (hdeg : r * (2 * (n / 10) - 1) < D) : 2 * n * r < 11 * D := by
  have hq := (regular_threshold_iff hD hr).mp hdeg
  have room : 2 * n + 33 ≤ 11 * evenOrder D r hr := by omega
  nlinarith only [Nat.mul_le_mul_right r room, evenOrder_predecessor D hr]

/-- Cancelling `s-1` in the tightness equality and multiplicity bound gives
`D ≤ r*s`. An odd order `s` therefore has `s+1 ≥ q`. -/
theorem tight_card_lower {D r s e : ℕ} (hr : 0 < r) (hs : 1 < s) (hodd : Odd s)
    (htight : D * (s - 1) = 2 * e) (hmult : 2 * e ≤ r * s * (s - 1)) :
    evenOrder D r hr - 1 ≤ s := by
  have hcap : D ≤ r * s :=
    Nat.le_of_mul_le_mul_right (htight.le.trans hmult) (by omega)
  obtain ⟨a, ha⟩ := hodd
  have bound := (evenOrder_le_iff (D := D) hr a).mpr (ha ▸ hcap)
  omega

/-- A family of `k` disjoint sets of size at least `b`, together with the
vertices of an outside set, gives a lower bound on the ambient order. -/
theorem packing_card_bound {V : Type*} [Fintype V] {k b : ℕ}
    (X : Fin k → Finset V) (Y : Finset V)
    (hpair : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (hout : ∀ i, Disjoint (X i) Y) (hsize : ∀ i, b ≤ (X i).card) :
    k * b + Y.card ≤ Fintype.card V := by
  classical
  let U := Finset.univ.biUnion X
  have hu : U.card = ∑ i, (X i).card :=
    Finset.card_biUnion (fun i _ j _ hij => hpair i j hij)
  have hdis : Disjoint U Y := by
    apply Finset.disjoint_left.mpr
    intro v hv hy
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (hout i) hi hy
  have hsum : k * b ≤ U.card := by
    rw [hu]
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsize i))
  have ht := Finset.card_le_univ (U ∪ Y)
  rw [Finset.card_union_of_disjoint hdis] at ht
  omega

theorem general_count_impossible {n D r : ℕ} (hD : 0 < D) (hr : 0 < r)
    (hdeg : r * (2 * ((n - 1) / 8) - 1) < D)
    (hpack : 4 * (evenOrder D r hr - 1) + 5 ≤ n) : False := by
  have := (general_threshold_iff hD hr).mp hdeg
  omega

theorem regular_count_impossible {n D r : ℕ} (hD : 0 < D) (hr : 0 < r)
    (hdeg : r * (2 * (n / 10) - 1) < D)
    (hpack : 5 * (evenOrder D r hr - 1) + 5 ≤ n) : False := by
  have := (regular_threshold_iff hD hr).mp hdeg
  omega

end Overfull.V64
