import Overfull.V64SwitchHelperPaths

/-! Counting the helper colors in the proof of Theorem 4.1 (TeX lines
2108–2136): the number of successful ordered helper pairs at one vertex, the
sum over the exceptional vertices, the averaging over the ordered color
pairs, the pigeonhole principle for the far-end labels, and the choice of a
second vertex outside the two paths of the first. -/

set_option autoImplicit false

namespace Overfull.V64.Kempe

open Finset
open scoped Classical

/-- The hypothesis `Δ₀ ≥ 1/a` in the form `aΔ ≥ 1` makes both numbers positive. -/
theorem pos_of_one_le_mul {a : ℝ} {D : ℕ} (one : 1 ≤ a * D) : 0 < D ∧ 0 < a := by
  have Dpos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with zero | pos
    · rw [zero,Nat.cast_zero,mul_zero] at one
      exact absurd one (by norm_num)
    · exact pos
  refine ⟨Dpos,?_⟩
  have Dr : (0:ℝ) < D := by exact_mod_cast Dpos
  by_contra neg
  have prod := mul_nonneg (neg_nonneg.mpr (not_lt.mp neg)) Dr.le
  linarith

/-- "The two links provide `a_i(u)a_j(u)Δ²` ordered color pairs. Excluding
`c_1,c_2` from either coordinate removes at most `4Δ` pairs. Each further
requirement excludes at most `41aΔ` choices for its coordinate and thus at
most `41aΔ²` pairs" (TeX lines 2108–2112), for arbitrary sets of colors. -/
theorem card_helper_pairs {D : ℕ} (A₁ A₂ B₁ B₂ : Finset (Fin D)) (c₁ c₂ : Fin D) {a : ℝ}
    (b₁ : (B₁.card : ℝ) ≤ 41 * a * D) (b₂ : (B₂.card : ℝ) ≤ 41 * a * D) :
    (A₁.card : ℝ) * A₂.card - 4 * D - 82 * a * (D:ℝ)^2 ≤
      (((A₁ \ ({c₁,c₂} ∪ B₁)) ×ˢ (A₂ \ ({c₁,c₂} ∪ B₂))).card : ℝ) := by
  obtain ⟨L,hL⟩ : ∃ L, L = A₁ \ ({c₁,c₂} ∪ B₁) := ⟨_,rfl⟩
  obtain ⟨R,hR⟩ : ∃ R, R = A₂ \ ({c₁,c₂} ∪ B₂) := ⟨_,rfl⟩
  rw [← hL,← hR,card_product,Nat.cast_mul]
  have excl (B : Finset (Fin D)) (hB : (B.card : ℝ) ≤ 41 * a * D) :
      ((({c₁,c₂} : Finset (Fin D)) ∪ B).card : ℝ) ≤ 2 + 41 * a * D := by
    have h := (card_union_le ({c₁,c₂} : Finset (Fin D)) B).trans
      (Nat.add_le_add_right card_le_two _)
    have cast : ((({c₁,c₂} : Finset (Fin D)) ∪ B).card : ℝ) ≤ 2 + B.card := by
      exact_mod_cast h
    linarith
  have loss (A X : Finset (Fin D)) : (A.card : ℝ) ≤ (A \ X).card + X.card := by
    have eq := card_sdiff_add_card_inter A X
    have less := card_le_card (inter_subset_right : A ∩ X ⊆ X)
    exact_mod_cast (by omega : A.card ≤ (A \ X).card + X.card)
  have lossL := loss A₁ ({c₁,c₂} ∪ B₁)
  have lossR := loss A₂ ({c₁,c₂} ∪ B₂)
  rw [← hL] at lossL
  rw [← hR] at lossR
  have e₁ := excl B₁ b₁
  have e₂ := excl B₂ b₂
  have subL : L ⊆ A₁ := by
    rw [hL]
    exact sdiff_subset
  have subR : R ⊆ A₂ := by
    rw [hR]
    exact sdiff_subset
  have leftSize : (A₁.card : ℝ) ≤ D := by
    exact_mod_cast (by simpa using card_le_univ A₁ : A₁.card ≤ D)
  have rightSize : (R.card : ℝ) ≤ D := by
    exact_mod_cast (by simpa using card_le_univ R : R.card ≤ D)
  have al : (0:ℝ) ≤ (A₁.card : ℝ) - L.card :=
    sub_nonneg.mpr (by exact_mod_cast card_le_card subL)
  have ar : (0:ℝ) ≤ (A₂.card : ℝ) - R.card :=
    sub_nonneg.mpr (by exact_mod_cast card_le_card subR)
  have dl : (A₁.card : ℝ) - L.card ≤ 2 + 41 * a * D := by linarith
  have dr : (A₂.card : ℝ) - R.card ≤ 2 + 41 * a * D := by linarith
  have Dn : (0:ℝ) ≤ D := Nat.cast_nonneg D
  nlinarith [mul_le_mul_of_nonneg_right leftSize ar,mul_le_mul_of_nonneg_right rightSize al,
    mul_le_mul_of_nonneg_left dr Dn,mul_le_mul_of_nonneg_left dl Dn]

/-- If the sum of the numbers of successes over `U` exceeds `n` times the
number of candidates, some candidate succeeds at more than `n` elements of `U`:
"averaging over them gives a fixed pair" (TeX lines 2122–2124). -/
theorem exists_lt_card_of_sum {α β : Type*} [Fintype β] (U : Finset α)
    (success : α → β → Prop) {n : ℕ}
    (large : n * Fintype.card β < ∑ u ∈ U, (univ.filter fun p => success u p).card) :
    ∃ p : β, n < (U.filter fun u => success u p).card := by
  by_contra none
  have small (p : β) : (U.filter fun u => success u p).card ≤ n :=
    not_lt.mp fun h => none ⟨p,h⟩
  have count : ∑ u ∈ U, (univ.filter fun p => success u p).card =
      ∑ p : β, (U.filter fun u => success u p).card := by
    simp only [card_filter]
    exact sum_comm
  have upper := sum_le_sum (s := (univ : Finset β)) fun p _ => small p
  rw [sum_const,smul_eq_mul,card_univ] at upper
  rw [count] at large
  exact lt_irrefl _ (large.trans_le (upper.trans_eq (Nat.mul_comm _ _)))

/-- The pigeonhole principle: "there are at most `k²` ordered pairs of far-end
labels for the two paths, so four of the successful vertices give the same
ordered pair" (TeX lines 2131–2133). -/
theorem exists_lt_card_fiber {α β : Type*} [DecidableEq β] (A : Finset α) (t : Finset β)
    (lbl : α → β) (maps : ∀ x ∈ A, lbl x ∈ t) {n : ℕ} (size : t.card * n < A.card) :
    ∃ y ∈ t, n < (A.filter fun x => lbl x = y).card := by
  by_contra none
  have small (y : β) (hy : y ∈ t) : (A.filter fun x => lbl x = y).card ≤ n :=
    not_lt.mp fun h => none ⟨y,hy,h⟩
  have split := card_eq_sum_card_fiberwise (f := lbl) (s := A) (t := t)
    (fun x hx => maps x hx)
  have upper := sum_le_sum small
  rw [sum_const,smul_eq_mul] at upper
  rw [split] at size
  exact lt_irrefl _ (size.trans_le upper)

/-- "Its two paths together contain at most two other vertices of `U`, so a
second of the four lies on neither path" (TeX lines 2135–2136): a set has an
element outside every smaller set. -/
theorem exists_mem_outside {α : Type*} (B X : Finset α) (lt : X.card < B.card) :
    ∃ w ∈ B, w ∉ X := by
  by_contra none
  have sub : B ⊆ X := fun w hw => by_contra fun hx => none ⟨w,hw,hx⟩
  exact absurd (card_le_card sub) (not_le.mpr lt)

variable {W F : Type*} [Fintype F] {H : Multigraph W F} {k D : ℕ}

/-- The helper colors available at `u` on the link to `i` for the specified
color `c`: the colors of the link, other than `c₁` and `c₂`, that the
requirement at the other end of the copy of color `c` at `u` does not exclude. -/
noncomputable def helperColors (f : Coloring H (Fin D)) (lab : W → Option (Fin k)) (a : ℝ)
    (c₁ c₂ : Fin D) (u : W) (i : Fin k) (c : Fin D) : Finset (Fin D) :=
  ((H.link lab u i).image fun e => f e) \ ({c₁,c₂} ∪ blocked f lab a (mate f u c))

/-- The ordered pair `p = (c₃,c₄)` of helper colors works at the vertex `u`:
the product `a_i(u) a_j(u)` exceeds `100a`, the color `c₃` is available on the
link to `i` for `c₁`, and the color `c₄` is available on the link to `j` for `c₂`. -/
def HelperPair (f : Coloring H (Fin D)) (lab : W → Option (Fin k)) (a : ℝ) (i j : Fin k)
    (c₁ c₂ : Fin D) (u : W) (p : Fin D × Fin D) : Prop :=
  100 * a < H.linkWeight lab D u i * H.linkWeight lab D u j ∧
    p.1 ∈ helperColors f lab a c₁ c₂ u i c₁ ∧ p.2 ∈ helperColors f lab a c₁ c₂ u j c₂

/-- A link has as many colors as copies. -/
theorem card_linkColors (f : Coloring H (Fin D)) (lab : W → Option (Fin k)) (u : W)
    (i : Fin k) : ((H.link lab u i).image fun e => f e).card = (H.link lab u i).card := by
  apply card_image_of_injOn
  intro e he e' he' same
  exact f.proper ((H.mem_link lab).mp he).1 ((H.mem_link lab).mp he').1 same

section Count

variable (f : Coloring H (Fin D)) (lab : W → Option (Fin k)) {a : ℝ} (one : 1 ≤ a * D)
  (low : ∀ v, lab v ≠ none → (H.degree v : ℝ) ≤ a * D)
  (few : ∀ u, lab u = none → ((H.outsideLarge lab a D u).card : ℝ) ≤ 41 * a * D)
include one low few

/-- "The number of successful ordered pairs is therefore at least
`a_i(u)a_j(u)Δ² - 4Δ - 82aΔ² ≥ (a_i(u)a_j(u) - 86a)Δ²`, using `4Δ ≤ 4aΔ²`"
(TeX lines 2112–2118). -/
theorem card_helperPairs_ge (i j : Fin k) (c₁ c₂ : Fin D) {u : W}
    (active : 100 * a < H.linkWeight lab D u i * H.linkWeight lab D u j) :
    (H.linkWeight lab D u i * H.linkWeight lab D u j - 86 * a) * (D:ℝ)^2 ≤
      ((univ.filter fun p => HelperPair f lab a i j c₁ c₂ u p).card : ℝ) := by
  obtain ⟨Dpos,_⟩ := pos_of_one_le_mul one
  have Dr : (0:ℝ) < D := by exact_mod_cast Dpos
  have eqset : (univ.filter fun p => HelperPair f lab a i j c₁ c₂ u p) =
      helperColors f lab a c₁ c₂ u i c₁ ×ˢ helperColors f lab a c₁ c₂ u j c₂ := by
    ext p
    rw [mem_filter,mem_product]
    exact ⟨fun h => h.2.2,fun h => ⟨mem_univ _,active,h⟩⟩
  rw [eqset]
  unfold helperColors
  have nonneg : 0 ≤ a * D := by linarith
  have b₁ := card_blocked_le f lab nonneg low few (mate f u c₁)
  have b₂ := card_blocked_le f lab nonneg low few (mate f u c₂)
  have count := card_helper_pairs ((H.link lab u i).image fun e => f e)
    ((H.link lab u j).image fun e => f e) (blocked f lab a (mate f u c₁))
    (blocked f lab a (mate f u c₂)) c₁ c₂ b₁ b₂
  rw [card_linkColors,card_linkColors,← H.linkWeight_mul lab Dpos u i,
    ← H.linkWeight_mul lab Dpos u j] at count
  have four : 4 * (D:ℝ) ≤ 4 * a * (D:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right one Dr.le]
  refine le_trans ?_ count
  nlinarith

/-- "In particular, at least a proportion `a_i(u)a_j(u) - 100a` of all ordered
helper pairs works at `u`. Summing over `u` in (4.2) gives more than `4k²Δ²`
successful choices of `(u,c_3,c_4)`" (TeX lines 2118–2121). -/
theorem helper_volume [Fintype W] {i j : Fin k} (edge : (H.switchGraph lab a D).Adj i j)
    (c₁ c₂ : Fin D) :
    4 * k^2 * Fintype.card (Fin D × Fin D) <
      ∑ u ∈ univ.filter (fun u => lab u = none),
        (univ.filter fun p => HelperPair f lab a i j c₁ c₂ u p).card := by
  obtain ⟨Dpos,apos⟩ := pos_of_one_le_mul one
  have Dr : (0:ℝ) < D := by exact_mod_cast Dpos
  have estimate (u : W) (_ : u ∈ univ.filter fun u => lab u = none) :
      H.switchSurplus lab a D i j u * (D:ℝ)^2 ≤
        ((univ.filter fun p => HelperPair f lab a i j c₁ c₂ u p).card : ℝ) := by
    by_cases active : 100 * a < H.linkWeight lab D u i * H.linkWeight lab D u j
    · have h := card_helperPairs_ge f lab one low few i j c₁ c₂ active
      unfold Multigraph.switchSurplus
      rw [max_eq_left (sub_nonneg.mpr active.le)]
      nlinarith [mul_nonneg apos.le (sq_nonneg (D:ℝ))]
    · unfold Multigraph.switchSurplus
      rw [max_eq_right (sub_nonpos.mpr (not_lt.mp active)),zero_mul]
      exact Nat.cast_nonneg _
  have total := sum_le_sum estimate
  rw [← sum_mul] at total
  have before := mul_lt_mul_of_pos_right ((H.switchGraph_adj lab).mp edge).2 (pow_pos Dr 2)
  have real := lt_of_lt_of_le before total
  have sqD : (D:ℝ)^2 = (D:ℝ) * D := sq _
  rw [sqD] at real
  rw [Fintype.card_prod,Fintype.card_fin]
  exact_mod_cast real

/-- "There are at most `Δ²` ordered color pairs, so averaging over them gives
a fixed pair `c_3,c_4` that works at more than `3k²` vertices of `U`" (TeX
lines 2122–2124). -/
theorem exists_helper_pair [Fintype W] {i j : Fin k} (edge : (H.switchGraph lab a D).Adj i j)
    (c₁ c₂ : Fin D) :
    ∃ p : Fin D × Fin D, 3 * k^2 < ((univ.filter fun u => lab u = none).filter
      fun u => HelperPair f lab a i j c₁ c₂ u p).card := by
  obtain ⟨p,hp⟩ := exists_lt_card_of_sum (univ.filter fun u => lab u = none)
    (fun u p => HelperPair f lab a i j c₁ c₂ u p) (helper_volume f lab one low few edge c₁ c₂)
  exact ⟨p,lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num)) hp⟩

end Count

end Overfull.V64.Kempe
