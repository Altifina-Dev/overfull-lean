import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The robust-neighbourhood growth calculation for one surviving bipartite
cell in Lemma 2.1, page 6. The edges of the cell are the edges of `G`
between the two disjoint shores `P` and `Q`. -/

namespace Overfull.Expansion

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of neighbours of `v` belonging to `T`. -/
def into (T : Finset V) (v : V) : ℕ := (T.filter (G.Adj v)).card

/-- On disjoint sides this counts each edge between them once. -/
def between (A B : Finset V) : ℝ := ∑ v ∈ A, (into G B v : ℝ)

theorem between_comm (A B : Finset V) : between G A B = between G B A := by
  simp only [between, into, Finset.natCast_card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  by_cases hadj : G.Adj x y
  · simp [hadj, hadj.symm]
  · simp [hadj, show ¬G.Adj y x from fun h => hadj h.symm]

variable [DecidableEq V]

/-- Edges of the bipartite cell that cross the cut at `U`. Each crossing
edge has exactly one of its two possible directions across the cut. -/
def cut (P Q U : Finset V) : ℝ :=
  between G (P ∩ U) (Q \ U) + between G (P \ U) (Q ∩ U)

/-- Vertices of the opposite shore with at least `a` neighbours in `S`. -/
noncomputable def robust (Q S : Finset V) (a : ℝ) : Finset V :=
  Q.filter fun y => a ≤ (into G S y : ℝ)

private theorem split_between {P S : Finset V} (sub : S ⊆ P) (R : Finset V) :
    between G (P \ S) R + between G S R = between G P R := Finset.sum_sdiff sub

/-- Exact signed form of the cut at the union of two subsets of the
opposite shores. -/
theorem cut_union {P Q S R : Finset V} (sep : Disjoint P Q) (hs : S ⊆ P) (hr : R ⊆ Q) :
    cut G P Q (S ∪ R) =
      between G R P - between G S Q + 2 * between G (Q \ R) S := by
  have hz : ∀ v ∈ P, v ∉ Q := Finset.disjoint_left.mp sep
  have pIn : P ∩ (S ∪ R) = S := by ext v; grind
  have qIn : Q ∩ (S ∪ R) = R := by ext v; grind
  have pOut : P \ (S ∪ R) = P \ S := by ext v; grind
  have qOut : Q \ (S ∪ R) = Q \ R := by ext v; grind
  rw [cut, pIn, qIn, pOut, qOut, between_comm G S (Q \ R), between_comm G R P,
    between_comm G S Q]
  linarith [split_between G hs R, split_between G hr S, between_comm G R S]

/-- A lower bound on every balanced cut of a nearly regular bipartite
cell forces the robust neighbourhood of `S` to grow by at least `t*m/4`.
The threshold for membership in this neighbourhood is `t*m/16` neighbours. -/
theorem robust_growth {P Q S : Finset V} (sep : Disjoint P Q) (sub : S ⊆ P)
    {m d h t : ℝ} (hm : 0 < m) (hd : 0 < d) (ht : 0 < t)
    (hdm : d ≤ m) (hh : 0 ≤ h) (hsmall : 8 * h ≤ t * m)
    (pSize : (P.card : ℝ) ≤ m) (qSize : (Q.card : ℝ) ≤ m)
    (leftDeg : ∀ x ∈ P, d - h ≤ (into G Q x : ℝ))
    (rightDeg : ∀ y ∈ Q, (into G P y : ℝ) ≤ d)
    (cutLower : ∀ U ⊆ P ∪ Q, m / 40 ≤ (U.card : ℝ) →
      m / 40 ≤ ((P ∪ Q) \ U).card → t * m ^ 2 / 2 ≤ cut G P Q U)
    (sizeS : m / 40 ≤ (S.card : ℝ)) (sizeComp : m / 40 ≤ ((P \ S).card : ℝ)) :
    (S.card : ℝ) + t * m / 4 ≤ (robust G Q S (t * m / 16)).card := by
  let R := robust G Q S (t * m / 16)
  have hr : R ⊆ Q := Finset.filter_subset _ _
  have hz : ∀ v ∈ P, v ∉ Q := Finset.disjoint_left.mp sep
  have complSub : P \ S ⊆ (P ∪ Q) \ (S ∪ R) := by intro x; grind
  have memberSub : S ∪ R ⊆ P ∪ Q := Finset.union_subset_union sub hr
  have incut := cutLower (S ∪ R) memberSub
    (sizeS.trans (by exact_mod_cast Finset.card_le_card (Finset.subset_union_left (s₂ := R))))
    (sizeComp.trans (by exact_mod_cast Finset.card_le_card complSub))
  rw [cut_union G sep sub hr] at incut
  have outDeg : between G R P ≤ R.card * d := by
    calc
      _ ≤ ∑ _y ∈ R, d := Finset.sum_le_sum fun y hy => rightDeg y (hr hy)
      _ = _ := by simp
  have inDeg : S.card * (d - h) ≤ between G S Q := by
    calc
      _ = ∑ _x ∈ S, (d - h) := by simp [mul_sub]
      _ ≤ _ := Finset.sum_le_sum fun x hx => leftDeg x (sub hx)
  have outside : ∀ y ∈ Q \ R, (into G S y : ℝ) ≤ t * m / 16 := by
    intro y hy
    obtain ⟨hyQ, hyR⟩ := Finset.mem_sdiff.mp hy
    apply le_of_not_ge
    exact fun ha => hyR (Finset.mem_filter.mpr ⟨hyQ, ha⟩)
  have escape : between G (Q \ R) S ≤ m * (t * m / 16) := by
    calc
      _ ≤ ∑ _y ∈ Q \ R, (t * m / 16) := Finset.sum_le_sum outside
      _ = ((Q \ R).card : ℝ) * (t * m / 16) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((show ((Q \ R).card : ℝ) ≤ Q.card by exact_mod_cast Finset.card_le_card Finset.sdiff_subset).trans qSize)
        (by positivity)
  have hSm : (S.card : ℝ) ≤ m :=
    (show (S.card : ℝ) ≤ P.card by exact_mod_cast Finset.card_le_card sub).trans pSize
  change (S.card : ℝ) + t * m / 4 ≤ (R.card : ℝ)
  by_contra! bad
  have diff : (R.card : ℝ) - S.card < t * m / 4 := by linarith
  nlinarith [mul_lt_mul_of_pos_left diff hd,
    mul_le_mul_of_nonneg_right hdm (show 0 ≤ t * m / 4 by positivity),
    mul_le_mul_of_nonneg_right hSm hh, mul_le_mul_of_nonneg_right hsmall hm.le]

end Overfull.Expansion
