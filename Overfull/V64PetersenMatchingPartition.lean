import Overfull.V64PetersenMatchingCuts
import Mathlib.Data.Finset.Sum

/-! Allocate the individual copies in each Petersen edge bundle to the rows
specified by the coefficient calculation. -/

namespace Overfull.V64.PetersenWeights

open Finset

private def rowCopies (c : Row → ℕ) (j : Row) : Finset (Row × ℕ) :=
  {j} ×ˢ range (c j)

private theorem mem_rowCopies (c : Row → ℕ) (i j : Row) (k : ℕ) :
    (i,k) ∈ rowCopies c j ↔ i = j ∧ k < c j := by simp [rowCopies, and_comm, eq_comm]

private theorem disjoint_rows (c : Row → ℕ) {i j : Row} (h : i ≠ j) :
    Disjoint (rowCopies c i) (rowCopies c j) := by
  apply disjoint_left.mpr
  rintro ⟨b,k⟩ a d
  exact h (((mem_rowCopies c _ _ _).mp a).1.symm.trans ((mem_rowCopies c _ _ _).mp d).1)

private def alphabet (base : ℕ) (c : Row → ℕ) (s : Slot) : Finset (Option (Row × ℕ)) :=
  let tagged := ((rowCopies c (rows s).1 ∪ rowCopies c (rows s).2).image some)
  if base = 0 then tagged else insert none tagged

private theorem none_mem (base : ℕ) (c : Row → ℕ) (s : Slot) :
    none ∈ alphabet base c s ↔ base ≠ 0 := by
  by_cases h : base = 0 <;> simp [alphabet, h]

private theorem some_mem (base : ℕ) (c : Row → ℕ) (s : Slot) (j : Row) (k : ℕ) :
    some (j,k) ∈ alphabet base c s ↔ k < c j ∧ s ∈ rowSlots j := by
  rw [row_mem]
  by_cases h : base = 0 <;> simp [alphabet, h, mem_rowCopies] <;> grind

private theorem alphabet_size {base : ℕ} (limit : base ≤ 1) (c : Row → ℕ) (s : Slot) :
    (alphabet base c s).card = base + c (rows s).1 + c (rows s).2 := by
  have different := disjoint_rows c (rows_of_edges.1 s)
  have size : ((rowCopies c (rows s).1 ∪ rowCopies c (rows s).2).image some).card =
      c (rows s).1 + c (rows s).2 := by
    rw [card_image_of_injective _ (Option.some_injective _), card_union_of_disjoint different]
    simp [rowCopies]
  by_cases h : base = 0
  · simp [alphabet, h, size]
  · have one : base = 1 := by omega
    simp [alphabet, one, size, Nat.add_comm, Nat.add_left_comm]

variable {E : Type*} [Fintype E] {R : Multigraph PetersenVertex E} {l : Layout R}

private structure Allocation (l : Layout R) (base : ℕ) (c : Row → ℕ) where
  label : E → Option (Row × ℕ)
  valid : ∀ e, label e ∈ alphabet base c (l.slot e)
  bundle : ∀ s a, a ∈ alphabet base c s → ∃! e, l.slot e = s ∧ label e = a

private theorem allocate {base : ℕ} {c : Row → ℕ} (limit : base ≤ 1)
    (counts : ∀ s, l.weight s = base + c (rows s).1 + c (rows s).2) :
    Nonempty (Allocation l base c) := by
  classical
  let number (s : Slot) : ↥(l.fiber s) ≃ ↥(alphabet base c s) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe]
      exact (counts s).trans (alphabet_size limit c s).symm)
  let atSlot (s : Slot) (e : E) (h : l.slot e = s) :=
    (number s ⟨e, mem_filter.mpr ⟨mem_univ _, h⟩⟩).val
  let label (e : E) := atSlot (l.slot e) e rfl
  have restrict {s : Slot} {e : E} (h : l.slot e = s) : label e = atSlot s e h := by
    subst s
    rfl
  refine ⟨⟨label, fun e => (number _ ⟨e, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩).property, ?_⟩⟩
  intro s a ha
  let edge := (number s).symm ⟨a, ha⟩
  have located : l.slot edge.val = s := (mem_filter.mp edge.property).2
  have value : atSlot s edge.val located = a :=
    congrArg Subtype.val ((number s).apply_symm_apply ⟨a, ha⟩)
  refine ⟨edge.val, ⟨located, (restrict located).trans value⟩, ?_⟩
  rintro f ⟨fs, fa⟩
  have same : atSlot s f fs = atSlot s edge.val located :=
    (restrict fs).symm.trans (fa.trans value.symm)
  exact congrArg Subtype.val ((number s).injective (Subtype.ext same))

omit [Fintype E] in
private theorem Allocation.perfect {base : ℕ} {c : Row → ℕ} (a : Allocation l base c)
    (j : Row) (k : ℕ) (hk : k < c j) (v : PetersenVertex) :
    ∃! e, R.Incident v e ∧ a.label e = some (j,k) := by
  obtain ⟨s, ⟨sj, sv⟩, uniqueSlot⟩ := unique_slot_at_row j v
  obtain ⟨e, ⟨es, el⟩, uniqueEdge⟩ := a.bundle s (some (j,k)) ((some_mem ..).mpr ⟨hk, sj⟩)
  refine ⟨e, ⟨(l.incident_iff e v).mpr (es ▸ sv), el⟩, ?_⟩
  rintro f ⟨fv, fl⟩
  have allowed := a.valid f
  rw [fl] at allowed
  have fs := uniqueSlot (l.slot f) ⟨((some_mem ..).mp allowed).2, (l.incident_iff f v).mp fv⟩
  exact uniqueEdge f ⟨fs, fl⟩

private theorem factor_of_zero {D : ℕ} {c : Row → ℕ} (a : Allocation l 0 c)
    (reg : R.Regular D) (size : D = ∑ j, c j) : R.OneFactorization D := by
  classical
  let colors := univ.biUnion (rowCopies c)
  have colorCount : colors.card = D := by
    rw [size]
    dsimp [colors]
    rw [card_biUnion (fun _ _ _ _ h => disjoint_rows c h)]
    simp [rowCopies]
  let number : ↥colors ≃ Fin D := Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans colorCount)
  have choice (e : E) : ∃ t : ↥colors, a.label e = some t.val := by
    have allowed := a.valid e
    cases h : a.label e with
    | none =>
      rw [h, none_mem] at allowed
      contradiction
    | some p =>
      rcases p with ⟨j,k⟩
      rw [h, some_mem] at allowed
      exact ⟨⟨(j,k), mem_biUnion.mpr ⟨j, mem_univ _, (mem_rowCopies c _ _ _).mpr
        ⟨rfl, allowed.1⟩⟩⟩, rfl⟩
  choose code meaning using choice
  apply (R.colorable_iff_oneFactorization_of_regular reg).mp
  refine ⟨fun e => number (code e), ?_⟩
  intro v e f he hf same
  have agree := congrArg Subtype.val (number.injective same)
  let j := (code e).val.1
  let k := (code e).val.2
  have et : a.label e = some (j,k) := meaning e
  have ft : a.label f = some (j,k) := (meaning f).trans (congrArg some agree.symm)
  have allowed := a.valid e
  rw [et, some_mem] at allowed
  obtain ⟨x, _, uniq⟩ := a.perfect j k allowed.1 v
  exact (uniq e ⟨he, et⟩).trans (uniq f ⟨hf, ft⟩).symm

/-- In the integral case the rows themselves give a factorization of all
the physical edge copies. -/
theorem factor_of_matching_weights {D : ℕ} {c : Row → ℕ} (reg : R.Regular D)
    (size : D = ∑ j, c j) (counts : ∀ s, l.weight s = c (rows s).1 + c (rows s).2) :
    R.OneFactorization D := by
  obtain ⟨a⟩ := allocate (l := l) (c := c) (base := 0) (by decide)
    (fun s => by simpa using counts s)
  exact factor_of_zero a reg size

/-- Three colors on both pentagons and a fourth on the spokes. -/
private def baseColor : Slot → Fin 4 := ![0,1,0,1,2, 0,1,1,2,0, 3,3,3,3,3]

/-- One simple Petersen graph takes four colors, with a separate palette
for the added perfect matchings. -/
theorem colorable_of_one_plus_matching_weights {c : Row → ℕ}
    (counts : ∀ s, l.weight s = 1 + c (rows s).1 + c (rows s).2) :
    R.Colorable (4 + ∑ j, c j) := by
  classical
  obtain ⟨a⟩ := allocate (l := l) (c := c) (base := 1) (by decide) counts
  let extra := univ.biUnion (rowCopies c)
  let palette := (univ : Finset (Fin 4)).disjSum extra
  have size : palette.card = 4 + ∑ j, c j := by
    rw [Finset.card_disjSum, card_univ, Fintype.card_fin]
    congr 1
    dsimp [extra]
    rw [card_biUnion (fun _ _ _ _ h => disjoint_rows c h)]
    simp [rowCopies]
  let number : ↥palette ≃ Fin (4 + ∑ j, c j) := Fintype.equivFinOfCardEq
    ((Fintype.card_coe _).trans size)
  let mark (e : E) : Fin 4 ⊕ (Row × ℕ) :=
    (a.label e).elim (Sum.inl (baseColor (l.slot e))) Sum.inr
  have inside (e) : mark e ∈ palette := by
    cases h : a.label e with
    | none => simp [mark, h, palette]
    | some p =>
      rcases p with ⟨j,k⟩
      have valid := a.valid e
      rw [h, some_mem] at valid
      simpa only [mark, h, Option.elim_some, palette, inr_mem_disjSum] using
        mem_biUnion.mpr ⟨j, mem_univ _, (mem_rowCopies c j j k).mpr ⟨rfl, valid.1⟩⟩
  refine ⟨fun e => number ⟨mark e, inside e⟩, ?_⟩
  intro v e f he hf same
  have eq : mark e = mark f := congrArg Subtype.val (number.injective same)
  cases ea : a.label e with
  | none =>
    cases fa : a.label f with
    | none =>
      have proper : ∀ (u : PetersenVertex) (s t : Slot), s ∈ vertexSlots u →
          t ∈ vertexSlots u → baseColor s = baseColor t → s = t := by decide +kernel
      have slotEq := proper v _ _ ((l.incident_iff _ _).mp he) ((l.incident_iff _ _).mp hf)
        (by simpa [mark, ea, fa] using eq)
      obtain ⟨x, _, uniq⟩ := a.bundle (l.slot e) none ((none_mem ..).mpr (by decide))
      exact (uniq e ⟨rfl, ea⟩).trans (uniq f ⟨slotEq.symm, fa⟩).symm
    | some x => simp [mark, ea, fa] at eq
  | some p =>
    rcases p with ⟨j,k⟩
    cases fa : a.label f with
    | none => simp [mark, ea, fa] at eq
    | some q =>
      have eqPair : (j,k) = q := by simpa [mark, ea, fa] using eq
      have valid := a.valid e
      rw [ea, some_mem] at valid
      obtain ⟨x, _, uniq⟩ := a.perfect j k valid.1 v
      exact (uniq e ⟨he, ea⟩).trans (uniq f ⟨hf, eqPair ▸ fa⟩).symm

/-- Every physical edge belongs either to the residual simple Petersen graph
or to a specified perfect matching. The residual contains exactly one copy
of each support edge, and the number of matching classes is D − 3. -/
theorem partition_of_nonfactorizable {D : ℕ} (support :
    ∀ u v, 0 < R.multiplicity u v ↔ PetersenAdjacent u v)
    (reg : R.Regular D) (odd : R.NoOverfull D) (bad : ¬ R.OneFactorization D) :
    ∃ (c : Row → ℕ) (label : E → Option (Row × ℕ)),
      D = 3 + ∑ j, c j ∧
      (∀ e j k, label e = some (j,k) → k < c j) ∧
      (∀ s : Slot, ∃! e, R.Joins (ends s).1 (ends s).2 e ∧ label e = none) ∧
      (∀ j k, k < c j → ∀ v, ∃! e, R.Incident v e ∧ label e = some (j,k)) := by
  let layout := layoutOfSupport support
  obtain ⟨base, c, limit, total, counts⟩ := layout.coefficient_data reg odd
  obtain ⟨a⟩ := allocate limit counts
  by_cases zero : base = 0
  · subst base
    exact (bad (factor_of_zero a reg (by simpa using total))).elim
  have one : base = 1 := by omega
  refine ⟨c, a.label, by simpa [one] using total, ?_, ?_, fun j k hk v => a.perfect j k hk v⟩
  · intro e j k he
    have allowed := a.valid e
    rw [he, some_mem] at allowed
    exact allowed.1
  · intro s
    simpa only [layout.slot_iff] using a.bundle s none ((none_mem ..).mpr zero)

end Overfull.V64.PetersenWeights
