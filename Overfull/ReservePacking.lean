import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Sym.Sym2

/-! The two deterministic greedy reserve-completion arguments at the end of
Section 5. The numerical hypothesis counts possible third vertices before any
choices have been made. A used pair is an unordered edge. -/

namespace Overfull.Reserve

open Finset

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- The two sides from a target's endpoints to the third vertex of a triangle. -/
def sides (ends : E → Finset V) (e : E) (z : V) : Finset (Sym2 V) :=
  (ends e).image (fun x => s(x, z))

/-- All previous neighbors of `u` in the already chosen sides. -/
private def oldNeighbors (s : Finset E) (ends : E → Finset V) (tip : E → V) (u : V) :
    Finset V :=
  (s.filter (fun e => u ∈ ends e)).image tip ∪
    (s.filter (fun e => tip e = u)).biUnion ends

omit [Fintype V] [DecidableEq E] in
private theorem neighbor_bound (s : Finset E) (ends : E → Finset V) (tip : E → V)
    (r q : ℕ) (hends : ∀ e ∈ s, (ends e).card ≤ 2)
    (hdeg : ∀ u, (s.filter (fun e => u ∈ ends e)).card ≤ r)
    (hcap : ∀ u, (s.filter (fun e => tip e = u)).card ≤ q) (u : V) :
    (oldNeighbors s ends tip u).card ≤ r + 2*q := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (card_image_le.trans (hdeg u))
  have h := card_biUnion_le_card_mul (s.filter (fun e => tip e = u)) ends 2
    (fun e he => hends e (mem_filter.mp he).1)
  exact h.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 2 (hcap u))

omit [DecidableEq E] in
private theorem busy_bound (s : Finset E) (tip : E → V) (q : ℕ) (hq : 0 < q) :
    ((univ : Finset V).filter (fun u => q ≤ (s.filter (fun e => tip e = u)).card)).card ≤
      s.card / q := by
  let busy := (univ : Finset V).filter (fun u => q ≤ (s.filter (fun e => tip e = u)).card)
  apply (Nat.le_div_iff_mul_le hq).mpr
  calc
    busy.card * q = ∑ _u ∈ busy, q := by simp
    _ ≤ ∑ u ∈ busy, (s.filter (fun e => tip e = u)).card :=
      sum_le_sum (fun _ hu => (mem_filter.mp hu).2)
    _ = _ := sum_card_fiberwise_eq_card_filter s busy tip
    _ ≤ _ := card_le_card (filter_subset _ _)

omit [Fintype V] [DecidableEq E] in
private theorem old_side_blocked (s : Finset E) (ends : E → Finset V) (tip : E → V)
    {u z : V} {e : E} (he : e ∈ s) (h : s(u,z) ∈ sides ends e (tip e)) :
    z ∈ oldNeighbors s ends tip u := by
  obtain ⟨v, hv, eq⟩ := mem_image.mp h
  rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact mem_union_left _ (mem_image_of_mem tip (mem_filter.mpr ⟨he, hv⟩))
  · exact mem_union_right _ (mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he, rfl⟩, hv⟩)

/-- If every target admits more candidates than can be lost at its ends or
to the global tip cap, choose a tip for every target. The two added edges for
different targets are pairwise disjoint and no tip is used more than `q`
times. The function `initial` supplies an arbitrary value off the target
set, for example the first endpoint. -/
theorem choose_triangle_tips (targets : Finset E) (ends : E → Finset V) (initial : E → V)
    (candidates : E → Finset V) (r q : ℕ) (hq : 0 < q)
    (hends : ∀ e ∈ targets, (ends e).card ≤ 2)
    (hdeg : ∀ u, (targets.filter (fun e => u ∈ ends e)).card ≤ r)
    (many : ∀ e ∈ targets, targets.card / q + 2 * (r + 2*q) < (candidates e).card) :
    ∃ tip : E → V, (∀ e ∈ targets, tip e ∈ candidates e) ∧
      (∀ u, (targets.filter (fun e => tip e = u)).card ≤ q) ∧
      (targets : Set E).PairwiseDisjoint (fun e => sides ends e (tip e)) := by
  classical
  suffices solve : ∀ s ⊆ targets, ∃ tip : E → V, (∀ e ∈ s, tip e ∈ candidates e) ∧
      (∀ u, (s.filter (fun e => tip e = u)).card ≤ q) ∧
      (s : Set E).PairwiseDisjoint (fun e => sides ends e (tip e)) by
    exact solve targets (Subset.rfl)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨initial, by simp, by simp, by simp⟩
  | @insert e s he ih =>
    intro hsub
    have hs : s ⊆ targets := (subset_insert e s).trans hsub
    have het := hsub (mem_insert_self e s)
    obtain ⟨tip, hcand, hcap, hdis⟩ := ih hs
    let busy := (univ : Finset V).filter (fun u => q ≤ (s.filter (fun i => tip i = u)).card)
    let used := oldNeighbors s ends tip
    let forbidden := busy ∪ (ends e).biUnion used
    have hused (u : V) : (used u).card ≤ r + 2*q :=
      neighbor_bound s ends tip r q (fun i hi => hends i (hs hi))
        (fun u => (card_le_card (filter_subset_filter _ hs)).trans (hdeg u)) hcap u
    have hbusy : busy.card ≤ targets.card / q :=
      (busy_bound s tip q hq).trans (Nat.div_le_div_right (card_le_card hs))
    have hforbid : forbidden.card ≤ targets.card / q + 2 * (r + 2*q) := by
      apply (card_union_le _ _).trans
      apply Nat.add_le_add hbusy
      exact (card_biUnion_le_card_mul _ _ _ (fun u _ => hused u)).trans
        (Nat.mul_le_mul_right _ (hends e het))
    obtain ⟨z, hz, hfree⟩ := exists_mem_notMem_of_card_lt_card (hforbid.trans_lt (many e het))
    have hzcap : (s.filter (fun i => tip i = z)).card < q := by
      by_contra! h
      exact hfree (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    have hclean (u : V) (hu : u ∈ ends e) : z ∉ used u :=
      fun h => hfree (mem_union_right _ (mem_biUnion.mpr ⟨u, hu, h⟩))
    let tip' (i : E) := if i = e then z else tip i
    have hold (i : E) (hi : i ∈ s) : tip' i = tip i := by
      have different : i ≠ e := by rintro rfl; exact he hi
      simp [tip', different]
    have hnew : tip' e = z := by simp [tip']
    have hseparate (j : E) (hj : j ∈ s) : Disjoint (sides ends e z) (sides ends j (tip j)) := by
      apply Finset.disjoint_left.mpr
      intro t ht hprev
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
      exact hclean u hu (old_side_blocked s ends tip hj hprev)
    refine ⟨tip', ?_, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · rwa [hnew]
      · rw [hold i hi]
        exact hcand i hi
    · intro u
      have hrest : s.filter (fun i => tip' i = u) = s.filter (fun i => tip i = u) :=
        filter_congr (fun i hi => by rw [hold i hi])
      rw [filter_insert, hrest, hnew]
      split_ifs with h
      · subst u
        exact (Finset.card_insert_le _ _).trans hzcap
      · exact hcap u
    · intro i hi j hj ne
      change Disjoint (sides ends i (tip' i)) (sides ends j (tip' j))
      by_cases ie : i = e
      · subst i
        have hj' := mem_of_mem_insert_of_ne hj (Ne.symm ne)
        rw [hnew, hold j hj']
        exact hseparate j hj'
      · have hi' := mem_of_mem_insert_of_ne hi ie
        by_cases je : j = e
        · subst j
          rw [hold i hi', hnew]
          exact (hseparate i hi').symm
        · have hj' := mem_of_mem_insert_of_ne hj je
          rw [hold i hi', hold j hj']
          exact hdis hi' hj' ne

/-- Pack triangles on actual unordered target edges from a disjoint reserve.
The list of legal third vertices may enforce additional restrictions. The
degree hypothesis concerns the target edges, before any choices are made. -/
theorem pack_from_reserve (targets reserve : Finset (Sym2 V))
    (candidates : Sym2 V → Finset V) (r q : ℕ) (hq : 0 < q)
    (disj : Disjoint targets reserve) (simple : ∀ e ∈ targets, ¬e.IsDiag)
    (hdeg : ∀ u : V, (targets.filter (fun e => u ∈ e.toFinset)).card ≤ r)
    (legal : ∀ e ∈ targets, ∀ z ∈ candidates e, z ∉ e.toFinset ∧
      sides Sym2.toFinset e z ⊆ reserve)
    (many : ∀ e ∈ targets, targets.card / q + 2 * (r + 2*q) < (candidates e).card) :
    ∃ tip : Sym2 V → V,
      (∀ e ∈ targets, tip e ∈ candidates e ∧ tip e ∉ e.toFinset ∧
        sides Sym2.toFinset e (tip e) ⊆ reserve ∧
        (insert e (sides Sym2.toFinset e (tip e))).card = 3) ∧
      (∀ u, (targets.filter (fun e => tip e = u)).card ≤ q) ∧
      (targets : Set (Sym2 V)).PairwiseDisjoint
        (fun e => insert e (sides Sym2.toFinset e (tip e))) := by
  classical
  have two (e : Sym2 V) (he : e ∈ targets) : e.toFinset.card = 2 :=
    Sym2.card_toFinset_of_not_isDiag e (simple e he)
  obtain ⟨tip, hcand, hcap, hside⟩ := choose_triangle_tips targets Sym2.toFinset
    (fun e => e.out.1) candidates r q hq (fun e he => (two e he).le) hdeg many
  have hreserved (e : Sym2 V) (he : e ∈ targets) :
      sides Sym2.toFinset e (tip e) ⊆ reserve := (legal e he _ (hcand e he)).2
  have no_target {e f : Sym2 V} (he : e ∈ targets) (hf : f ∈ targets) :
      e ∉ sides Sym2.toFinset f (tip f) :=
    fun h => disjoint_left.mp disj he (hreserved f hf h)
  refine ⟨tip, ?_, hcap, ?_⟩
  · intro e he
    refine ⟨hcand e he, (legal e he _ (hcand e he)).1, hreserved e he, ?_⟩
    have inj : Function.Injective (fun x : V => s(x, tip e)) := by
      intro x y eq
      rcases Sym2.eq_iff.mp eq with h | h
      · exact h.1
      · exact h.1.trans h.2
    rw [card_insert_of_notMem (no_target he he), sides, card_image_of_injective _ inj, two e he]
  · intro e he f hf ne
    apply disjoint_left.mpr
    intro x hx hy
    rcases mem_insert.mp hx with rfl | hx
    · rcases mem_insert.mp hy with eq | hy
      · exact ne eq
      · exact no_target he hf hy
    · rcases mem_insert.mp hy with rfl | hy
      · exact no_target hf he hx
      · exact disjoint_left.mp (hside he hf ne) hx hy

end Overfull.Reserve
