import Overfull.V64PetersenMatchingWeights

/-! Turn the degree equations and six matching-cut inequalities into statements
about the individual edge copies of a feasible regular Petersen multigraph. -/

namespace Overfull.V64.PetersenWeights

open Finset

def vertexSlots (v : PetersenVertex) : Finset Slot :=
  if v.1 then ![{5, 8, 10}, {6, 9, 11}, {5, 7, 12}, {6, 8, 13}, {7, 9, 14}] v.2
  else ![{0, 4, 10}, {0, 1, 11}, {1, 2, 12}, {2, 3, 13}, {3, 4, 14}] v.2

def rowSlots : Row → Finset Slot :=
  ![{1, 3, 6, 7, 10}, {2, 4, 7, 8, 11}, {0, 3, 8, 9, 12}, {1, 4, 5, 9, 13}, {0, 2, 5, 6, 14}, {10, 11, 12, 13, 14}]

/-- One pentagon on either side of the cut formed by a row. -/
def shore : Row → Finset PetersenVertex :=
  ![{(false,0), (false,1), (false,4), (true,1), (true,4)},
    {(false,0), (false,1), (false,2), (true,0), (true,2)},
    {(false,0), (false,4), (true,0), (true,2), (true,4)},
    {(false,0), (false,1), (true,0), (true,1), (true,3)},
    {(false,0), (false,3), (false,4), (true,0), (true,3)},
    {(false,0), (false,1), (false,2), (false,3), (false,4)}]

def Presents (s : Slot) (u v : PetersenVertex) : Prop :=
  ends s = (u,v) ∨ ends s = (v,u)

private instance (s : Slot) (u v : PetersenVertex) : Decidable (Presents s u v) :=
  inferInstanceAs (Decidable (_ ∨ _))

private instance (u v : PetersenVertex) : Decidable (PetersenAdjacent u v) := by
  unfold PetersenAdjacent
  split <;> infer_instance

private theorem slot_of_pair : ∀ u v, PetersenAdjacent u v → ∃! s, Presents s u v := by
  unfold ExistsUnique
  decide +kernel

theorem row_mem {s : Slot} {j : Row} : s ∈ rowSlots j ↔ j = (rows s).1 ∨ j = (rows s).2 := by
  decide +revert

theorem unique_slot_at_row :
    ∀ (j : Row) (v : PetersenVertex), ∃! s, s ∈ rowSlots j ∧ s ∈ vertexSlots v := by
  unfold ExistsUnique
  decide +kernel

private theorem vertex_mem :
    ∀ s v, s ∈ vertexSlots v ↔ v = (ends s).1 ∨ v = (ends s).2 := by decide

private theorem shore_size : ∀ j, (shore j).card = 5 ∧ (shore j)ᶜ.card = 5 := by decide

private theorem row_crosses : ∀ j s, s ∈ rowSlots j ↔
    ((ends s).1 ∈ shore j ∧ (ends s).2 ∉ shore j) ∨
    ((ends s).1 ∉ shore j ∧ (ends s).2 ∈ shore j) := by decide +kernel

theorem rowWeight_eq_sum (w : Slot → ℕ) (j : Row) :
    rowWeight w j = ∑ s ∈ rowSlots j, w s := by
  fin_cases j <;> norm_num [rowSlots, rowWeight, Finset.sum_insert, Nat.add_assoc]

theorem vertexWeight_eq_sum (w : Slot → ℕ) (v : PetersenVertex) :
    vertexWeight w v = ∑ s ∈ vertexSlots v, w s := by
  rcases v with ⟨b,i⟩
  cases b <;> fin_cases i <;> norm_num [vertexSlots, vertexWeight, Finset.sum_insert, Nat.add_assoc]

variable {E : Type*} [Fintype E] {R : Multigraph PetersenVertex E}

structure Layout (R : Multigraph PetersenVertex E) where
  slot : E → Slot
  presents : ∀ e, Presents (slot e) (R.ends e).1 (R.ends e).2

noncomputable def layoutOfSupport
    (support : ∀ u v, 0 < R.multiplicity u v ↔ PetersenAdjacent u v) : Layout R := by
  classical
  have rep (e : E) : ∃! s, Presents s (R.ends e).1 (R.ends e).2 := by
    apply slot_of_pair
    apply (support _ _).mp
    exact card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩⟩
  exact ⟨fun e => (rep e).choose, fun e => (rep e).choose_spec.1⟩

namespace Layout

variable (l : Layout R)

noncomputable def fiber (s : Slot) : Finset E := by
  classical exact univ.filter fun e => l.slot e = s

noncomputable def weight (s : Slot) : ℕ := (l.fiber s).card

private theorem sum_fibers (S : Finset Slot) :
    ((univ : Finset E).filter fun e => l.slot e ∈ S).card = ∑ s ∈ S, l.weight s := by
  classical
  let T := (univ : Finset E).filter fun e => l.slot e ∈ S
  calc
    T.card = ∑ s ∈ S, (T.filter fun e => l.slot e = s).card :=
      card_eq_sum_card_fiberwise (fun e he => (mem_filter.mp he).2)
    _ = _ := sum_congr rfl fun s hs => congrArg card (by
      ext e
      simp only [T, fiber, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      exact fun he => he ▸ hs)

omit [Fintype E] in
theorem slot_iff (e : E) (s : Slot) :
    l.slot e = s ↔ R.Joins (ends s).1 (ends s).2 e := by
  have h := l.presents e
  have uniq : ∀ s t : Slot, Presents s (ends t).1 (ends t).2 → s = t := by decide
  constructor
  · intro same
    rw [same] at h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (Prod.ext (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm)
  · intro joined
    apply uniq
    rcases joined with q | q <;> rcases h with h | h <;> rw [q] at h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr h
    · exact Or.inl h

theorem weight_eq_multiplicity (s : Slot) :
    l.weight s = R.multiplicity (ends s).1 (ends s).2 := by
  classical
  apply congrArg card
  ext e
  simpa only [fiber, Multigraph.parallelEdges, mem_filter, mem_univ, true_and] using l.slot_iff e s

omit [Fintype E] in
theorem incident_iff (e : E) (v : PetersenVertex) : R.Incident v e ↔ l.slot e ∈ vertexSlots v := by
  rw [vertex_mem]
  rcases l.presents e with h | h <;> rw [h] <;> simp only [Multigraph.Incident, or_comm]

theorem vertexWeight_eq_degree (v : PetersenVertex) : vertexWeight l.weight v = R.degree v := by
  classical
  rw [vertexWeight_eq_sum, ← l.sum_fibers, Multigraph.degree]
  apply congrArg card
  ext e
  simp only [mem_filter, mem_univ, true_and, Multigraph.mem_incidentEdges, l.incident_iff]

private theorem cut_partition (j : Row) :
    rowWeight l.weight j + R.inducedEdgeCount (shore j) +
      R.inducedEdgeCount ((shore j)ᶜ) = Fintype.card E := by
  classical
  rw [rowWeight_eq_sum, ← l.sum_fibers]
  simp only [Multigraph.inducedEdgeCount, Multigraph.inducedEdges, Finset.card_filter,
    ← sum_add_distrib]
  calc
    _ = ∑ _e : E, 1 := by
      apply sum_congr rfl
      intro e _
      have h := row_crosses j (l.slot e)
      rcases l.presents e with eq | eq <;> rw [eq] at h <;>
        by_cases h₁ : (R.ends e).1 ∈ shore j <;> by_cases h₂ : (R.ends e).2 ∈ shore j <;>
        simp_all
    _ = _ := by simp

theorem coefficient_data {D : ℕ} (regular : R.Regular D) (odd : R.NoOverfull D) :
    ∃ (base : ℕ) (c : Row → ℕ), base ≤ 1 ∧ D = 3 * base + ∑ j, c j ∧
      ∀ e, l.weight e = base + c (rows e).1 + c (rows e).2 := by
  apply coefficients (fun v => (l.vertexWeight_eq_degree v).trans (regular v))
  intro j
  obtain ⟨sizeA, sizeB⟩ := shore_size j
  have sideA := odd (shore j) (by rw [sizeA]; decide)
  have sideB := odd ((shore j)ᶜ) (by rw [sizeB]; decide)
  rw [sizeA] at sideA
  rw [sizeB] at sideB
  have all := R.sum_degree
  have sumDegree : (∑ v, R.degree v) = ∑ _v : PetersenVertex, D :=
    sum_congr rfl fun v _ => regular v
  rw [sumDegree, sum_const, card_univ, nsmul_eq_mul] at all
  change 10 * D = 2 * Fintype.card E at all
  have := l.cut_partition j
  omega

end Layout
end Overfull.V64.PetersenWeights
