import Overfull.V64PetersenMatchingPartition
import Overfull.V64ApplicationsScaling

/-! The common Petersen construction in Section 10, with independent numbers
of added perfect matchings of each of the six types. -/

namespace Overfull.V64.SharpPetersen

open Finset PetersenWeights

def degree (c : Row → ℕ) := 3 + ∑ j, c j

def copies (c : Row → ℕ) (s : Slot) := 1 + c (rows s).1 + c (rows s).2

abbrev Edge (c : Row → ℕ) := (s : Slot) × Fin (copies c s)

def graph (c : Row → ℕ) : Multigraph PetersenVertex (Edge c) where
  ends e := ends e.1
  loopless e := (show ∀ s : Slot, (ends s).1 ≠ (ends s).2 by decide) e.1

def layout (c : Row → ℕ) : Layout (graph c) := ⟨Sigma.fst, fun _ => Or.inl rfl⟩

theorem weight (c : Row → ℕ) (s : Slot) : (layout c).weight s = copies c s := by
  classical
  let equiv : ↥((layout c).fiber s) ≃ Fin (copies c s) :=
    { toFun := fun e => Fin.cast (congrArg (copies c) ((mem_filter.mp e.property).2)) e.val.2
      invFun := fun i => ⟨⟨s,i⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨t,i⟩,h⟩
        have ht : t = s := (mem_filter.mp h).2
        subst t
        rfl
      right_inv := fun _ => rfl }
  simpa only [Layout.weight, Fintype.card_coe, Fintype.card_fin] using Fintype.card_congr equiv

private instance (u v : PetersenVertex) : Decidable (PetersenAdjacent u v) := by
  unfold PetersenAdjacent
  split <;> infer_instance

theorem support (c : Row → ℕ) (u v : PetersenVertex) :
    0 < (graph c).multiplicity u v ↔ PetersenAdjacent u v := by
  classical
  have pair : ∀ u v : PetersenVertex, PetersenAdjacent u v ↔ ∃ s, Presents s u v := by
    change ∀ u v : PetersenVertex, PetersenAdjacent u v ↔
      ∃ s : Slot, ends s = (u,v) ∨ ends s = (v,u)
    decide
  rw [pair]
  constructor
  · intro nonempty
    obtain ⟨e, he⟩ := card_pos.mp nonempty
    exact ⟨e.1, (mem_filter.mp he).2⟩
  · rintro ⟨s, hs⟩
    let e : Edge c := ⟨s, ⟨0, by dsimp [copies]; omega⟩⟩
    exact card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, hs⟩⟩

private theorem sum_six (f : Row → ℕ) :
    ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ, Nat.add_assoc]

theorem regular (c : Row → ℕ) : (graph c).Regular (degree c) := by
  intro v
  rw [← (layout c).vertexWeight_eq_degree]
  rcases v with ⟨b,i⟩
  cases b <;> fin_cases i <;>
    simp [vertexWeight, weight, copies, rows, degree, sum_six] <;> omega

theorem doubleCover (c : Row → ℕ) :
    (graph c).PerfectMatchingCover 2 (2 * degree c) := by
  let H := (graph c).parallelCopies 2
  let l : Layout H := ⟨fun e => e.1.1, fun _ => Or.inl rfl⟩
  let d (j : Row) := 1 + 2 * c j
  apply (graph c).perfectMatchingCover_of_parallelCopies_factorization
  apply factor_of_matching_weights (l := l) (c := d)
  · intro v
    rw [Multigraph.degree_parallelCopies, regular c v]
  · simp [d, degree, sum_add_distrib, ← mul_sum]
    omega
  · intro s
    rw [l.weight_eq_multiplicity]
    change ((graph c).parallelCopies 2).multiplicity _ _ = _
    rw [Multigraph.multiplicity_parallelCopies, ← (layout c).weight_eq_multiplicity, weight]
    dsimp [copies, d]
    omega

theorem feasible (c : Row → ℕ) : (graph c).Feasible (degree c) := by
  obtain ⟨M, perfect, twice⟩ := doubleCover c
  exact (graph c).feasible_of_matchingCover (t := 2) (by decide)
    ⟨M, fun j => (perfect j).1, twice⟩

private def outerCycle : Fin 5 ↪ PetersenVertex := ⟨fun i => (false,i), fun _ _ h => congrArg Prod.snd h⟩

private def outerSlot : Fin 5 → Slot := ![0,1,2,3,4]

private theorem outerCycle_odd (c : Row → ℕ) :
    Odd (∑ i, (graph c).multiplicity (outerCycle i) (outerCycle (i+1))) := by
  have pair : ∀ i, ends (outerSlot i) = (outerCycle i, outerCycle (i+1)) := by decide
  have bundles (i) : (graph c).multiplicity (outerCycle i) (outerCycle (i+1)) =
      copies c (outerSlot i) := by
    have h := (layout c).weight_eq_multiplicity (outerSlot i)
    rw [pair, weight] at h
    exact h.symm
  simp_rw [bundles]
  refine ⟨2 + c 0 + c 1 + c 2 + c 3 + c 4, ?_⟩
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero]
  change (1 + c 4 + c 2) + ((1 + c 0 + c 3) + ((1 + c 1 + c 4) +
    ((1 + c 2 + c 0) + (1 + c 3 + c 1)))) = _
  omega

theorem obstruction (c : Row → ℕ) : PetersenObstruction (graph c) (degree c) :=
  ⟨feasible c, regular c, support c, outerCycle, by decide, outerCycle_odd c⟩

/-- The construction has degree plus one as its exact chromatic index. -/
theorem chromaticIndex (c : Row → ℕ) : (graph c).chromaticIndex = degree c + 1 := by
  have small := (graph c).chromaticIndex_le_of_colorable
    (colorable_of_one_plus_matching_weights (l := layout c) (c := c) (weight c))
  have large : ¬ (graph c).chromaticIndex ≤ degree c := fun le =>
    (obstruction c).not_colorable ((graph c).colorable_of_chromaticIndex_le le)
  dsimp [degree] at *
  omega

end Overfull.V64.SharpPetersen
