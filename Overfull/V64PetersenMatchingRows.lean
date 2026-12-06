import Overfull.V64PetersenMatchingCuts

/-! The six matchings of the simple Petersen graph, their intersections,
and their incidences with arbitrary pentagons. -/

namespace Overfull.V64.PetersenWeights

open Finset

/-- Every vertex belongs to exactly one selected edge. -/
def IsPerfect (M : Finset Slot) : Prop :=
  ∀ v, ∃! s, s ∈ M ∧ s ∈ vertexSlots v

theorem row_perfect (j : Row) : IsPerfect (rowSlots j) := unique_slot_at_row j

theorem row_intersections :
    (∀ s : Slot, (univ.filter fun j => s ∈ rowSlots j).card = 2) ∧
      ∀ i j : Row, i ≠ j → (rowSlots i ∩ rowSlots j).card = 1 := by decide +kernel

private def selected (M : Finset Slot) : Multigraph PetersenVertex M where
  ends e := ends e.val
  loopless e := (show ∀ s : Slot, (ends s).1 ≠ (ends s).2 by decide) e.val

private def selectedLayout (M : Finset Slot) : Layout (selected M) :=
  ⟨Subtype.val, fun _ => Or.inl rfl⟩

private theorem selected_weight (M : Finset Slot) (s : Slot) :
    (selectedLayout M).weight s = if s ∈ M then 1 else 0 := by
  classical
  by_cases hs : s ∈ M
  · have eq : (selectedLayout M).fiber s = {⟨s,hs⟩} := by
      ext e
      rw [Layout.fiber, mem_filter, mem_singleton]
      exact ⟨fun h => Subtype.ext h.2, fun h => ⟨mem_univ _, congrArg Subtype.val h⟩⟩
    simp [Layout.weight, eq, hs]
  · have eq : (selectedLayout M).fiber s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have h : e.val = s := (mem_filter.mp he).2
      exact hs (h ▸ e.property)
    simp [Layout.weight, eq, hs]

/-- The six displayed rows exhaust the perfect matchings. Apply the integral
coefficient description at degree one to the selected edges. -/
theorem isPerfect_iff_row (M : Finset Slot) : IsPerfect M ↔ ∃! j, M = rowSlots j := by
  classical
  constructor
  · intro hm
    let l := selectedLayout M
    have atVertex (v : PetersenVertex) : ∃! e : M, (selected M).Incident v e := by
      obtain ⟨s, ⟨sm, sv⟩, unique⟩ := hm v
      refine ⟨⟨s,sm⟩, (l.incident_iff _ _).mpr sv, ?_⟩
      exact fun e he => Subtype.ext (unique e.val ⟨e.property, (l.incident_iff _ _).mp he⟩)
    have reg : (selected M).Regular 1 := by
      intro v
      obtain ⟨e, he, unique⟩ := atVertex v
      apply card_eq_one.mpr
      refine ⟨e, ?_⟩
      ext f
      rw [Multigraph.mem_incidentEdges, mem_singleton]
      exact ⟨fun h => unique _ h, fun h => h ▸ he⟩
    have color : (selected M).Colorable 1 := by
      refine ⟨fun _ => 0, ?_⟩
      intro v e f he hf _
      obtain ⟨x, _, unique⟩ := atVertex v
      exact (unique e he).trans (unique f hf).symm
    obtain ⟨base, c, _, total, repr⟩ := l.coefficient_data reg
      ((selected M).noOverfull_of_colorable color)
    have baseZero : base = 0 := by omega
    have totalOne : ∑ j, c j = 1 := by omega
    obtain ⟨j, pos⟩ : ∃ j, 0 < c j := by
      by_contra! no
      have h : ∑ j, c j = 0 := sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (no i)
      omega
    have cj : c j = 1 := by
      have := single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ j)
      omega
    have other (k : Row) (hk : k ≠ j) : c k = 0 := by
      have h : ∑ i ∈ ({k,j} : Finset Row), c i ≤ ∑ i, c i :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      simp [hk, cj, totalOne] at h
      omega
    have coordinate (k : Row) : c k = if k = j then 1 else 0 := by
      by_cases hk : k = j
      · simp [hk, cj]
      · simp [hk, other k hk]
    have equal : M = rowSlots j := by
      ext s
      rw [row_mem]
      have rep := repr s
      change (selectedLayout M).weight s = _ at rep
      rw [selected_weight, baseZero, Nat.zero_add, coordinate, coordinate] at rep
      have distinct := rows_of_edges.1 s
      clear * - rep distinct
      by_cases h : s ∈ M <;> by_cases a : (rows s).1 = j <;> by_cases b : (rows s).2 = j <;>
        simp [h, a, b] at rep <;> grind
    have inject : Function.Injective rowSlots := by decide
    exact ⟨j, equal, fun k h => inject (h.symm.trans equal)⟩
  · rintro ⟨j, rfl, _⟩
    exact row_perfect j

/-- A perfect matching uses precisely zero or two edges of any specified
pentagon. Consecutive edges cannot both be used. -/
theorem pentagon_count (p : PetersenVertex → PetersenVertex)
    (paired : ∀ u, p (p u) = u) (edge : ∀ u, PetersenAdjacent u (p u))
    (cycle : Fin 5 ↪ PetersenVertex) (adj : ∀ i, PetersenAdjacent (cycle i) (cycle (i+1))) :
    let n := ∑ i, if p (cycle i) = cycle (i+1) then 1 else 0
    n = 0 ∨ n = 2 := by
  let use (i : Fin 5) : ℕ := if p (cycle i) = cycle (i+1) then 1 else 0
  have localBound (i : Fin 5) : use i + use (i+1) ≤ 1 := by
    dsimp [use]
    split <;> split <;> try omega
    rename_i h k
    have same := paired (cycle i)
    rw [h, k] at same
    exact False.elim ((show ∀ t : Fin 5, t+1+1 ≠ t by decide) i (cycle.injective same))
  have even := PetersenParity.perfectMatching_pentagon_even p paired edge cycle adj
  change (∑ i, use i) % 2 = 0 at even
  change (∑ i, use i) = 0 ∨ (∑ i, use i) = 2
  have total : (∑ i, use i) = use 0 + use 1 + use 2 + use 3 + use 4 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero]
    change use 0 + (use 1 + (use 2 + (use 3 + use 4))) = _
    omega
  have h0 : use 0 + use 1 ≤ 1 := localBound 0
  have h1 : use 1 + use 2 ≤ 1 := localBound 1
  have h2 : use 2 + use 3 ≤ 1 := localBound 2
  have h3 : use 3 + use 4 ≤ 1 := localBound 3
  have h4 : use 4 + use 0 ≤ 1 := localBound 4
  omega

end Overfull.V64.PetersenWeights
