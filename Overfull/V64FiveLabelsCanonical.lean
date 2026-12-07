import Overfull.V64FiveLabelsNotions
import Overfull.FiveWeights

/-! Pentagon coordinates on the five labels `Fin 5`. A cyclic order `perm` of
the labels gives the red–blue coloring of the label pairs in which the
consecutive pairs are red (lines 1943–1954 of the TeX). The file relates the
ten classes in pentagon order, used by the existing development, to the
notions of `Overfull.V64FiveLabelsNotions`. -/

namespace Overfull.V64.FiveLabels

open Finset ContractCircuit FiveCorners FiveActual
open RepairFive (Edge tail head red touches part)
open scoped Classical
open private mem_bank from Overfull.FiveActual
open private canon_exists from Overfull.FiveWeights

variable {P E : Type*}

/-- The coloring of the label pairs given by a cyclic order of the labels:
consecutive labels are joined by a red class, the others by a blue class. -/
def pentagonColor (perm : L ≃ L) (x y : L) : Bool :=
  decide (perm.symm y = perm.symm x + 1 ∨ perm.symm x = perm.symm y + 1)

theorem pentagonColor_coloring (perm : L ≃ L) : ClassColoring (pentagonColor perm) := by
  intro x y
  unfold pentagonColor
  exact decide_eq_decide.mpr or_comm

private theorem red_table : ∀ j : Edge,
    decide (head j = tail j + 1 ∨ tail j = head j + 1) = red j := by decide

private theorem ends_table : ∀ j : Edge, tail j ≠ head j := by decide

/-- The class with index `j` in pentagon order has the color `red j`. -/
theorem pentagonColor_class (perm : L ≃ L) (j : Edge) :
    pentagonColor perm (perm (tail j)) (perm (head j)) = red j := by
  unfold pentagonColor
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact red_table j

theorem edgeColor_of_joins (A : System L P E) (perm : L ≃ L) {f : E} {j : Edge}
    (h : joins A f (perm (tail j)) (perm (head j))) :
    edgeColor A (pentagonColor perm) f = red j := by
  unfold edgeColor
  rcases h with ⟨l, r⟩ | ⟨l, r⟩
  · rw [l, r]; exact pentagonColor_class perm j
  · rw [l, r, pentagonColor_coloring perm]; exact pentagonColor_class perm j

theorem touches_of_joins (A : System L P E) (perm : L ≃ L) {f : E} {j : Edge}
    (h : joins A f (perm (tail j)) (perm (head j))) {v : L}
    (hit : (A.left f).1 = perm v ∨ (A.right f).1 = perm v) : touches v j = true := by
  unfold touches
  rcases h with ⟨l, r⟩ | ⟨l, r⟩ <;> rcases hit with a | a
  · have eq : tail j = v := perm.injective (l.symm.trans a)
    simp [eq]
  · have eq : head j = v := perm.injective (r.symm.trans a)
    simp [eq]
  · have eq : head j = v := perm.injective (l.symm.trans a)
    simp [eq]
  · have eq : tail j = v := perm.injective (r.symm.trans a)
    simp [eq]

/-- An edge of the class `j` has one incidence of color `red j` at each of
the two labels of the class, and no other incidence. -/
theorem colorDegree_singleton_of_joins (A : System L P E) (perm : L ≃ L) {f : E} {j : Edge}
    (h : joins A f (perm (tail j)) (perm (head j))) (v : L) (b : Bool) :
    colorDegree A {f} (pentagonColor perm) b (perm v) = (if part v b j then 1 else 0 : ℕ) := by
  have ends := ends_table j
  rw [colorDegree, incidences_singleton, edgeColor_of_joins A perm h]
  rcases h with ⟨l, r⟩ | ⟨l, r⟩
  · rw [l, r]
    by_cases t : tail j = v
    · have nh : ¬head j = v := fun hh => ends (t.trans hh.symm)
      by_cases c : red j = b <;> simp [part, touches, t, nh, c]
    · by_cases hh : head j = v <;> by_cases c : red j = b <;> simp [part, touches, t, hh, c]
  · rw [l, r]
    by_cases t : tail j = v
    · have nh : ¬head j = v := fun hh => ends (t.trans hh.symm)
      by_cases c : red j = b <;> simp [part, touches, t, nh, c]
    · by_cases hh : head j = v <;> by_cases c : red j = b <;> simp [part, touches, t, hh, c]

theorem partAt_left (A : System L P E) (f : E) {w : L} (h : (A.left f).1 = w) :
    partAt A w f = (A.left f).2 := by
  simp [partAt, h]

theorem partAt_right (A : System L P E) (f : E) {w : L}
    (loop : (A.left f).1 ≠ (A.right f).1) (h : (A.right f).1 = w) :
    partAt A w f = (A.right f).2 := by
  have ne : (A.left f).1 ≠ w := fun x => loop (x.trans h.symm)
  simp [partAt, ne]

/-- Every loopless edge of the inventory lies in one of the ten classes. -/
theorem exists_bank (A : System L P E) (F : Finset E) (perm : L ≃ L) {e : E} (he : e ∈ F)
    (loop : (A.left e).1 ≠ (A.right e).1) :
    ∃ j : Edge, e ∈ (actual A F).bank (perm (tail j)) (perm (head j)) := by
  obtain ⟨j, hj⟩ := canon_exists (perm.symm (A.left e).1) (perm.symm (A.right e).1)
    (perm.symm.injective.ne loop)
  refine ⟨j, (mem_bank _ _ _ _ _).mpr ⟨he, perm.injective.ne (ends_table j), ?_⟩⟩
  rcases hj with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨by rw [a, Equiv.apply_symm_apply], by rw [b, Equiv.apply_symm_apply]⟩
  · exact Or.inr ⟨by rw [b, Equiv.apply_symm_apply], by rw [a, Equiv.apply_symm_apply]⟩

/-- If in pentagon order the incidences of the classes of color `b` at a
label are exactly those of the part `p`, then the color `b` forms the single
forbidden part `p` at this label. -/
theorem colorIsPart_of_banks (A : System L P E) (F : Finset E) (perm : L ≃ L)
    (loopless : ∀ e ∈ F, (A.left e).1 ≠ (A.right e).1) (v : L) (b : Bool) (p : P)
    (h : ∀ (j : Edge) (f : E), f ∈ (actual A F).bank (perm (tail j)) (perm (head j)) →
      touches v j = true → (partAt A (perm v) f = p ↔ red j = b)) :
    ColorIsPart A F.val (pentagonColor perm) (perm v) b p := by
  intro e he
  have loop := loopless e he
  obtain ⟨j, hj⟩ := exists_bank A F perm he loop
  have joined := ((mem_bank A F _ _ e).mp hj).2.2
  have col := edgeColor_of_joins A perm joined
  constructor
  · intro lab
    rw [← partAt_left A e lab, col]
    exact h j e hj (touches_of_joins A perm joined (Or.inl lab))
  · intro lab
    rw [← partAt_right A e loop lab, col]
    exact h j e hj (touches_of_joins A perm joined (Or.inr lab))

/-- The red pairs of a cyclic order form a pentagon. -/
theorem isPentagon_red (perm : L ≃ L) :
    IsPentagon (univ : Finset L) (pentagonColor perm) true := by
  refine ⟨perm.trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x)).symm, ?_⟩
  intro i j _
  change pentagonColor perm (perm i) (perm j) = true ↔ _
  unfold pentagonColor
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, decide_eq_true_iff]

private def double : L ≃ L where
  toFun i := 2 * i
  invFun i := 3 * i
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

private theorem blue_table : ∀ i j : L, i ≠ j →
    (decide (2 * j = 2 * i + 1 ∨ 2 * i = 2 * j + 1) = false ↔ (j = i + 1 ∨ i = j + 1)) := by
  decide

/-- The blue pairs of a cyclic order form the complementary pentagon. -/
theorem isPentagon_blue (perm : L ≃ L) :
    IsPentagon (univ : Finset L) (pentagonColor perm) false := by
  refine ⟨(double.trans perm).trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x)).symm, ?_⟩
  intro i j ne
  change pentagonColor perm (perm (2 * i)) (perm (2 * j)) = false ↔ _
  unfold pentagonColor
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact blue_table i j ne

end Overfull.V64.FiveLabels
