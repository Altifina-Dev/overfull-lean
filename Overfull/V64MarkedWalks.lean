import Overfull.V64BoundedDifferences
import Overfull.Walks

/-! One mark per unordered edge is shared by all candidate walks.
The expectation is obtained by multiplying along a single walk.
The change bounds are then added across walks using the same edge. -/

namespace Overfull.V64.Marking

open Finset
open scoped Classical BigOperators

variable {I W : Type*} [Fintype I]

def survives (S : Finset I) (allowed : I → Finset Bool) (ω : I → Bool) : Prop :=
  ∀ i ∈ S, ω i ∈ allowed i

noncomputable def markedCount (C : Finset W) (edges : W → Finset I)
    (allowed : W → I → Finset Bool) (ω : I → Bool) : ℝ :=
  (C.filter (fun p => survives (edges p) (allowed p) ω)).card

/-- The exact probability of satisfying a fixed family of restrictions
on the edges of one candidate. -/
theorem survival_mean (S : Finset I) (allowed : I → Finset Bool) :
    (𝔼 ω, (if survives S allowed ω then (1:ℝ) else 0)) =
      ∏ e ∈ S, ((allowed e).card : ℝ)/2 := by
  let atom (i : I) (b : Bool) : ℝ := if i ∈ S → b ∈ allowed i then 1 else 0
  have factor (ω : I → Bool) : (if survives S allowed ω then (1:ℝ) else 0) =
      ∏ i, atom i (ω i) := by
    rw [show (∏ i, atom i (ω i)) = if ∀ i, i ∈ S → ω i ∈ allowed i then 1 else 0
      from Fintype.prod_boole]
    split_ifs with h₁ h₂ h₂ <;> first | rfl | exact (h₁ h₂).elim | exact (h₂ h₁).elim
  have total (i : I) : (∑ b, atom i b) / 2 =
      if i ∈ S then ((allowed i).card : ℝ)/2 else 1 := by
    by_cases h : i ∈ S
    · simp only [atom, h, true_implies, ite_true]
      rw [sum_boole]
      rw [show (univ.filter (fun x => x ∈ allowed i)) = allowed i by ext; simp only [mem_filter,
        mem_univ, true_and]]
    · simp [atom, h]
  simp_rw [factor]
  rw [Fintype.expect_eq_sum_div_card, ← Fintype.prod_sum]
  have denom : (Fintype.card (I → Bool) : ℝ) = ∏ _i : I, (2:ℝ) := by simp
  rw [denom, ← prod_div_distrib]
  simp_rw [total]
  rw [prod_ite_mem_eq]

omit [Fintype I] in
private theorem count_as_sum (C : Finset W) (edges : W → Finset I)
    (allowed : W → I → Finset Bool) (ω : I → Bool) :
    markedCount C edges allowed ω =
      ∑ p ∈ C, if survives (edges p) (allowed p) ω then (1:ℝ) else 0 := by
  simp [markedCount]

/-- Nonempty allowed mark sets on at most j distinct edges suffice for
the expected count, even when different candidates share all their edges. -/
theorem markedCount_mean_le_from_below (C : Finset W) (edges : W → Finset I)
    (allowed : W → I → Finset Bool) (j : ℕ) (size : ∀ p ∈ C, (edges p).card ≤ j)
    (possible : ∀ p ∈ C, ∀ e ∈ edges p, (allowed p e).Nonempty) :
    (C.card : ℝ)*(1/2:ℝ)^j ≤ 𝔼 ω, markedCount C edges allowed ω := by
  simp_rw [count_as_sum]
  rw [expect_sum_comm]
  have bound (p : W) (hp : p ∈ C) :
      (1/2:ℝ)^j ≤ 𝔼 ω, (if survives (edges p) (allowed p) ω then (1:ℝ) else 0) := by
    rw [survival_mean]
    calc
      _ ≤ (1/2:ℝ)^(edges p).card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (size p hp)
      _ = ∏ _e ∈ edges p, (1/2:ℝ) := by simp
      _ ≤ _ := by
        apply prod_le_prod₀ (fun _ _ => by norm_num)
        intro e he
        have hi : (1:ℝ) ≤ (allowed p e).card := by
          exact_mod_cast (possible p hp e he).card_pos
        linarith
  simpa using sum_le_sum (s := C) (fun p hp => bound p hp)

omit [Fintype I] in
/-- The number of candidates that use the resampled edge bounds the
change in the number that survive. -/
theorem markedCount_change (C : Finset W) (edges : W → Finset I)
    (allowed : W → I → Finset Bool) :
    BoundedChanges (markedCount C edges allowed)
      (fun i => ((C.filter (fun p => i ∈ edges p)).card : ℝ)) := by
  intro i x y off
  let a (p : W) (ω : I → Bool) : ℝ := if survives (edges p) (allowed p) ω then 1 else 0
  have localChange (p : W) :
      |a p x - a p y| ≤ (if i ∈ edges p then (1:ℝ) else 0) := by
    by_cases hi : i ∈ edges p
    · simp only [ite_eq_left hi, a]
      split_ifs <;> norm_num
    · have eq : survives (edges p) (allowed p) x ↔ survives (edges p) (allowed p) y := by
        unfold survives
        apply forall_congr' (fun e => ?_)
        apply forall_congr' (fun he => ?_)
        rw [off e (fun h => hi (h ▸ he))]
      simp [a, eq, hi]
  rw [count_as_sum, count_as_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa [a] using sum_le_sum (s := C) (fun p _ => localChange p)

theorem sum_squared_incidence_le (C : Finset W) (edges : W → Finset I) (K j : ℕ)
    (localBound : ∀ i, (C.filter (fun p => i ∈ edges p)).card ≤ K)
    (lengthBound : ∀ p ∈ C, (edges p).card ≤ j) :
    (∑ i, (C.filter (fun p => i ∈ edges p)).card ^ 2) ≤ K * (j * C.card) := by
  let c (i : I) := (C.filter (fun p => i ∈ edges p)).card
  have total : ∑ i, c i ≤ j * C.card := by
    have cf (i : I) : c i = ∑ p ∈ C, if i ∈ edges p then 1 else 0 := by
      simp [c]
    simp_rw [cf]
    rw [sum_comm]
    have row (p : W) : (∑ i : I, if i ∈ edges p then (1:ℕ) else 0) = (edges p).card := by simp
    simp_rw [row]
    simpa [Nat.mul_comm] using sum_le_sum (s := C) lengthBound
  apply le_trans (sum_le_sum (s := univ) (fun i _ =>
    show (c i)^2 ≤ K*c i by rw [sq]; exact Nat.mul_le_mul_right _ (localBound i)))
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ total

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The two fixed endpoints need not be distinct. -/
noncomputable def candidates (n : ℕ) (u v : V) : Finset (G.Walk u v) :=
  (G.finsetWalkLength n u v).filter (fun p => ¬ Overfull.internalRepetition G p)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A vertex-simple open walk or closed walk of length at least three has
distinct unoriented edges. This allows marks that depend on the step. -/
theorem nodup_edges_of_no_internal_repetition {u v : V} (p : G.Walk u v)
    (size : 3 ≤ p.length) (simple : ¬ Overfull.internalRepetition G p) : p.edges.Nodup := by
  have ordered {i j : ℕ} (hi : i < p.edges.length) (hj : j < p.edges.length)
      (lt : i < j) : p.edges[i] ≠ p.edges[j] := by
    rw [SimpleGraph.Walk.getElem_edges hi, SimpleGraph.Walk.getElem_edges hj]
    rw [p.length_edges] at hi hj
    intro eq
    rcases Sym2.eq_iff.mp eq with ⟨eq, _⟩ | ⟨eq₁, eq₂⟩
    · exact simple ⟨i, j, lt, hj.le, Or.inr hj, eq⟩
    · by_cases inside : 0 < i ∨ j+1 < p.length
      · exact simple ⟨i, j+1, by omega, by omega, inside, eq₁⟩
      · exact simple ⟨i+1, j, by omega, hj.le, Or.inr hj, eq₂⟩
  apply List.nodup_iff_injective_getElem.mpr
  rintro ⟨i, hi⟩ ⟨j, hj⟩ eq
  rcases Nat.lt_trichotomy i j with lt | rfl | lt
  · exact (ordered hi hj lt eq).elim
  · rfl
  · exact (ordered hj hi lt eq.symm).elim

theorem edge_hit_count (m : ℕ) (deg : ∀ v, G.degree v ≤ m) (k : ℕ)
    (u v : V) (e : Sym2 V) :
    ((candidates G (k+2) u v).filter (fun p => e ∈ p.edges.toFinset)).card ≤ (k+2)*m^k := by
  let D := SimpleGraph.fromEdgeSet ({e} : Set (Sym2 V))
  have one (x : V) : D.degree x ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro y z hy hz
    have ey := ((D.mem_neighborFinset x y).mp hy)
    have ez := ((D.mem_neighborFinset x z).mp hz)
    simp only [D, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at ey ez
    exact Sym2.congr_right.mp (ey.1.trans ez.1.symm)
  have sub : (candidates G (k+2) u v).filter (fun p => e ∈ p.edges.toFinset) ⊆
      Overfull.walksUsingEdge G D (k+2) u v := by
    intro p hp
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    have he' : e ∈ p.edges := List.mem_toFinset.mp he
    have nonloop := G.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet he')
    simp only [Overfull.walksUsingEdge, Finset.mem_filter]
    refine ⟨(Finset.mem_filter.mp hp).1, e, he', ?_⟩
    change e ∈ (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 V))).edgeSet
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Set.mem_singleton _, nonloop⟩
  exact (Finset.card_le_card sub).trans (by
    simpa using Overfull.walkCount_using_deleted_edge_le G D m 1 deg one k u v)

/-- All candidates use at most j edges. Counting incidences by walk as
well as by edge bounds the sum of the squared changes. -/
theorem walk_squared_changes (m : ℕ) (deg : ∀ v, G.degree v ≤ m) (k : ℕ) (u v : V) :
    (∑ e : Sym2 V, (((candidates G (k+2) u v).filter
      (fun p => e ∈ p.edges.toFinset)).card : ℝ)^2) ≤
      (k+2:ℕ)^2 * (m:ℝ)^(2*k+1) := by
  let C := candidates G (k+2) u v
  have lengths (p : G.Walk u v) (hp : p ∈ C) : p.edges.toFinset.card ≤ k+2 :=
    p.edges.toFinset_card_le.trans (by
      rw [p.length_edges, SimpleGraph.mem_finsetWalkLength_iff.mp (Finset.mem_filter.mp hp).1])
  have card : C.card ≤ m^(k+1) :=
    (Finset.card_filter_le ..).trans (Overfull.walkCount_le_pow G m deg (k+1) u v)
  have bound := sum_squared_incidence_le C (fun p => p.edges.toFinset) ((k+2)*m^k) (k+2)
    (fun e => by simpa [C] using edge_hit_count G m deg k u v e) lengths
  have rearrange : (k+2)*m^k*((k+2)*m^(k+1)) = (k+2)^2*m^(2*k+1) := by
    rw [show 2*k+1 = k+(k+1) by omega, pow_add]
    ring
  have done := bound.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card))
  rw [rearrange] at done
  norm_cast
  convert! done using 1
  apply sum_congr rfl
  intro e _
  congr 2
  ext p
  simp [C]

end Graph

end Overfull.V64.Marking
