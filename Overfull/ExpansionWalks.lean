import Overfull.Expansion
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-! From surviving-cell expansion to walks of common odd length (Lemma 2.1). -/

namespace Overfull.Expansion

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Split walks by their first step. Each tail at a different neighbour gives
a distinct walk to the fixed terminal vertex. -/
theorem walk_count_rec (n : ℕ) (y z : V) :
    (G.finsetWalkLength (n + 1) y z).card =
      ∑ w ∈ G.neighborFinset y, (G.finsetWalkLength n w z).card := by
  classical
  rw [SimpleGraph.finsetWalkLength, Finset.card_biUnion]
  · simp only [Finset.card_map, SimpleGraph.neighborFinset_def]
    symm
    apply Finset.sum_toFinset_eq_subtype
  · rintro ⟨v, hv⟩ - ⟨w, hw⟩ - hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro p hp hq
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨b, _, hab⟩ := Finset.mem_map.mp hq
    cases hab
    exact hne rfl

/-- Propagation through one robust neighbourhood multiplies a lower bound
on the number of walks by its neighbour threshold. -/
theorem propagate {S Q : Finset V} {a M : ℝ} {n : ℕ} {y z : V}
    (hM : 0 ≤ M) (hy : y ∈ robust G Q S a)
    (hwalk : ∀ w ∈ S, M ≤ ((G.finsetWalkLength n w z).card : ℝ)) :
    a * M ≤ ((G.finsetWalkLength (n + 1) y z).card : ℝ) := by
  have hy' : a ≤ (into G S y : ℝ) := (Finset.mem_filter.mp hy).2
  rw [walk_count_rec, Nat.cast_sum]
  calc
    a * M ≤ (into G S y : ℝ) * M := mul_le_mul_of_nonneg_right hy' hM
    _ = ∑ _w ∈ S.filter (G.Adj y), M := by simp [into]
    _ ≤ ∑ w ∈ S.filter (G.Adj y), ((G.finsetWalkLength n w z).card : ℝ) :=
      Finset.sum_le_sum fun w hw => hwalk w (Finset.mem_filter.mp hw).1
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun w hw => (G.mem_neighborFinset y w).mpr (Finset.mem_filter.mp hw).2)
      (fun _ _ _ => Nat.cast_nonneg _)

omit [Fintype V] in
private theorem neighbors_missing {S P : Finset V} (y : V) :
    into G P y ≤ into G S y + (P \ S).card := by
  have incl : P.filter (G.Adj y) ⊆ S.filter (G.Adj y) ∪ (P \ S) := by
    intro w hw
    by_cases hs : w ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, (Finset.mem_filter.mp hw).2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hw).1, hs⟩)
  exact (Finset.card_le_card incl).trans (Finset.card_union_le _ _)

/-- All balanced cuts of the cell have the indicated lower bound. -/
def LargeCuts (P Q : Finset V) (m t : ℝ) : Prop :=
  ∀ U ⊆ P ∪ Q, m / 40 ≤ (U.card : ℝ) → m / 40 ≤ ((P ∪ Q) \ U).card →
    t * m ^ 2 / 2 ≤ cut G P Q U

omit [Fintype V] in
theorem LargeCuts.swap {P Q : Finset V} {m t : ℝ} (h : LargeCuts G P Q m t) :
    LargeCuts G Q P m t := by
  intro U hu hlarge hlarge'
  rw [Finset.union_comm Q P] at hu hlarge'
  have hc := h U hu hlarge hlarge'
  simpa only [cut, between_comm G (Q ∩ U) (P \ U), between_comm G (Q \ U) (P ∩ U),
    add_comm] using hc

/-- A step from `P` to `Q` either reaches all of `Q` or gains at least the
fixed increment. Once a shore is full the next shore is full as well. -/
private def Step (P Q : Finset V) (m a inc : ℝ) : Prop :=
  robust G Q P a = Q ∧ ∀ S ⊆ P, m / 40 ≤ (S.card : ℝ) →
    robust G Q S a = Q ∨ S.card + inc ≤ (robust G Q S a).card

omit [Fintype V] in
private theorem cell_step {P Q : Finset V} (sep : Disjoint P Q) {m d h t : ℝ}
    (hm : 0 < m) (hd : 0 < d) (ht : 0 < t) (ht₁ : t ≤ 1) (hdm : d ≤ m)
    (hh : 0 ≤ h) (hsmall : 8 * h ≤ t * m) (mindeg : m / 6 ≤ d - h)
    (pSize : (P.card : ℝ) ≤ m) (qSize : (Q.card : ℝ) ≤ m)
    (left : ∀ x ∈ P, d - h ≤ (into G Q x : ℝ) ∧ (into G Q x : ℝ) ≤ d)
    (right : ∀ y ∈ Q, d - h ≤ (into G P y : ℝ) ∧ (into G P y : ℝ) ≤ d)
    (lower : LargeCuts G P Q m t) : Step G P Q m (t*m/16) (t*m/4) := by
  have nearly {S : Finset V} (few : ((P \ S).card : ℝ) < m / 40) :
      robust G Q S (t*m/16) = Q := by
    apply Finset.filter_eq_self.mpr
    intro y hy
    have missing : (into G P y : ℝ) ≤ into G S y + (P \ S).card := by
      exact_mod_cast neighbors_missing G (S := S) (P := P) y
    have low := (right y hy).1
    nlinarith [mul_le_mul_of_nonneg_right ht₁ hm.le]
  refine ⟨nearly (by simp; linarith), ?_⟩
  intro S hs hS
  rcases lt_or_ge ((P \ S).card : ℝ) (m/40) with hcomp | hcomp
  · exact Or.inl (nearly hcomp)
  · exact Or.inr (robust_growth G sep hs hm hd ht hdm hh hsmall pSize qSize
      (fun x hx => (left x hx).1) (fun y hy => (right y hy).2) lower hS hcomp)

/-- For every odd length at least `4/t + 5`, each prescribed pair in
opposite shores has the walk count used on page 6. The input consists of
the size, degree, and cut bounds established for a surviving cell. -/
theorem walks_of_surviving_cell {P Q : Finset V} (sep : Disjoint P Q) {m d h t : ℝ}
    (hm : 0 < m) (hd : 0 < d) (ht : 0 < t) (ht₁ : t ≤ 1) (hdm : d ≤ m)
    (hh : 0 ≤ h) (hsmall : 8 * h ≤ t * m) (mindeg : m / 6 ≤ d - h)
    (pSize : (P.card : ℝ) ≤ m) (qSize : (Q.card : ℝ) ≤ m)
    (left : ∀ x ∈ P, d - h ≤ (into G Q x : ℝ) ∧ (into G Q x : ℝ) ≤ d)
    (right : ∀ y ∈ Q, d - h ≤ (into G P y : ℝ) ∧ (into G P y : ℝ) ≤ d)
    (lower : LargeCuts G P Q m t) {L : ℕ} (odd : Odd L) (long : 4/t + 5 ≤ (L : ℝ))
    {x z : V} (hx : x ∈ P) (hz : z ∈ Q) :
    (t * m / 16) ^ (L - 1) ≤ ((G.finsetWalkLength L x z).card : ℝ) := by
  let a := t * m / 16
  let inc := t * m / 4
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hinc : 0 ≤ inc := by dsimp [inc]; positivity
  have pq := cell_step G sep hm hd ht ht₁ hdm hh hsmall mindeg pSize qSize left right lower
  have qp := cell_step G sep.symm hm hd ht ht₁ hdm hh hsmall mindeg qSize pSize right left
    (lower.swap G)
  -- At level n we have taken one initial edge and n pairs of steps.
  let seed := P.filter (G.Adj z)
  let reached : ℕ → Finset V :=
    Nat.rec seed (fun _ S => robust G P (robust G Q S a) a)
  have next (n : ℕ) : reached (n+1) = robust G P (robust G Q (reached n) a) a := rfl
  have inP (n : ℕ) : reached n ⊆ P := by
    cases n <;> exact Finset.filter_subset _ _
  have hseed : m/6 ≤ (seed.card : ℝ) := mindeg.trans (right z hz).1
  have large (n : ℕ) : reached n = P ∨
      (seed.card : ℝ) + 2 * (n : ℝ) * inc ≤ (reached n).card := by
    induction n with
    | zero => exact Or.inr (by simp [reached])
    | succ n ih =>
      rcases ih with full | grow
      · left
        rw [next, full, pq.1, qp.1]
      · have hSn : m/40 ≤ ((reached n).card : ℝ) := by
          nlinarith [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) hinc]
        rcases pq.2 (reached n) (inP n) hSn with full | gain
        · left
          rw [next, full, qp.1]
        · let T := robust G Q (reached n) a
          change (reached n).card + inc ≤ (T.card : ℝ) at gain
          have hT : m/40 ≤ (T.card : ℝ) := by linarith
          rcases qp.2 T (Finset.filter_subset _ _) hT with full | gain'
          · exact Or.inl full
          · right
            change (T.card : ℝ) + inc ≤ (reached (n+1)).card at gain'
            push_cast
            nlinarith
  have many (n : ℕ) (w : V) (hw : w ∈ reached n) :
      a ^ (2*n) ≤ ((G.finsetWalkLength (2*n+1) w z).card : ℝ) := by
    induction n generalizing w with
    | zero =>
      have adj : G.Adj z w := (Finset.mem_filter.mp hw).2
      have pos : 0 < (G.finsetWalkLength 1 w z).card :=
        Finset.card_pos.mpr ⟨adj.symm.toWalk, SimpleGraph.mem_finsetWalkLength_iff.mpr adj.symm.length_toWalk⟩
      simpa using (show (1 : ℝ) ≤ (G.finsetWalkLength 1 w z).card by exact_mod_cast pos)
    | succ n ih =>
      have first (v : V) (hv : v ∈ robust G Q (reached n) a) :=
        propagate G (pow_nonneg ha (2*n)) hv ih
      have second := propagate G (mul_nonneg ha (pow_nonneg ha (2*n))) hw first
      rw [show 2*(n+1) = 2*n+1+1 by omega, pow_succ, pow_succ]
      convert second using 1
      ac_rfl
  obtain ⟨k, rfl⟩ := odd
  have htime : 4 / t ≤ 2 * (k : ℝ) := by push_cast at long; linarith
  have enough : m ≤ 2 * (k : ℝ) * inc := by
    dsimp [inc]
    nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp htime) hm.le]
  have full : reached k = P := by
    rcases large k with full | grow
    · exact full
    · have sizeBound : ((reached k).card : ℝ) ≤ m :=
        (show ((reached k).card : ℝ) ≤ P.card by exact_mod_cast Finset.card_le_card (inP k)).trans pSize
      exfalso
      linarith
  simpa [a] using many k x (full.symm ▸ hx)

end Overfull.Expansion
