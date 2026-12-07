import Overfull.FiveLabelDecomposition

/-! The notions of the subsection "Compatible circuit decompositions"
(lines 1600–1746 of the TeX) for a forbidden system `A` in the sense of
`ContractCircuit.System` and an edge multiset `es`. An incidence is an edge
together with one of its two ends. The file defines the degree of a label,
the size of a forbidden part, parallel classes, red–blue colorings of the
parallel classes, the three conditions of Lemma 4.3, alternating edge sets,
and the exceptional systems of lines 1658–1662. -/

namespace Overfull.V64.FiveLabels

open ContractCircuit
open scoped Classical

variable {V P E : Type*}

/-- The number of incidences of `es`, with multiplicity, whose edge `e` and
port `q` satisfy `test e q`. Each edge has two incidences, one at its left
port and one at its right port. -/
noncomputable def incidences (A : System V P E) (es : Multiset E)
    (test : E → Port V P → Prop) : ℕ :=
  (es.map fun e =>
    (if test e (A.left e) then 1 else 0) + (if test e (A.right e) then 1 else 0)).sum

/-- The degree of the label `v` in `es`: the number of incidences at `v`. -/
noncomputable def labelDegree (A : System V P E) (es : Multiset E) (v : V) : ℕ :=
  incidences A es fun _ q => q.1 = v

/-- The size of the forbidden part named by the port `p`: the number of
incidences of `es` in that port. -/
noncomputable def partSize (A : System V P E) (es : Multiset E) (p : Port V P) : ℕ :=
  incidences A es fun _ q => q = p

/-- The edge `e` joins the labels `u` and `v`. -/
def Joins (A : System V P E) (e : E) (u v : V) : Prop :=
  ((A.left e).1 = u ∧ (A.right e).1 = v) ∨ ((A.left e).1 = v ∧ (A.right e).1 = u)

/-- The parallel class of `es` between the labels `u` and `v`. -/
noncomputable def parallelClass (A : System V P E) (es : Multiset E) (u v : V) : Multiset E :=
  es.filter fun e => Joins A e u v

/-- The multiplicity of the parallel class between `u` and `v`. -/
noncomputable def classSize (A : System V P E) (es : Multiset E) (u v : V) : ℕ :=
  es.countP fun e => Joins A e u v

/-- A red–blue coloring of the parallel classes is a symmetric Boolean
function of two labels. The value `true` stands for red. -/
def ClassColoring (col : V → V → Bool) : Prop := ∀ u v, col u v = col v u

/-- The color of an edge is the color of its parallel class. -/
def edgeColor (A : System V P E) (col : V → V → Bool) (e : E) : Bool :=
  col (A.left e).1 (A.right e).1

/-- The degree of the label `v` in color `b`, counted with multiplicity. -/
noncomputable def colorDegree (A : System V P E) (es : Multiset E) (col : V → V → Bool)
    (b : Bool) (v : V) : ℕ :=
  incidences A es fun e q => q.1 = v ∧ edgeColor A col e = b

/-- The pairs of distinct labels of `T` that have color `b` are the sides of
a pentagon: the five labels have a cyclic order in which exactly the
consecutive pairs have color `b`. -/
def IsPentagon (T : Finset V) (col : V → V → Bool) (b : Bool) : Prop :=
  ∃ σ : Fin 5 ≃ T, ∀ i j : Fin 5, i ≠ j →
    (col (σ i) (σ j) = b ↔ (j = i + 1 ∨ i = j + 1))

/-- Condition (1) of Lemma 4.3: the support is `K_5` on the labels `T`, and
the red and the blue support edges form two complementary pentagons. -/
def SupportPentagons (A : System V P E) (es : Multiset E) (T : Finset V)
    (col : V → V → Bool) : Prop :=
  T.card = 5 ∧ (∀ u ∈ T, ∀ v ∈ T, u ≠ v → ∃ e ∈ es, Joins A e u v) ∧
    IsPentagon T col true ∧ IsPentagon T col false

/-- The incidences of `es` at the label `v` that have color `b` are exactly
the incidences in the port `(v,p)`: they form a single forbidden part. -/
def ColorIsPart (A : System V P E) (es : Multiset E) (col : V → V → Bool)
    (v : V) (b : Bool) (p : P) : Prop :=
  ∀ e ∈ es, ((A.left e).1 = v → ((A.left e).2 = p ↔ edgeColor A col e = b)) ∧
    ((A.right e).1 = v → ((A.right e).2 = p ↔ edgeColor A col e = b))

/-- Condition (2) of Lemma 4.3: at each label the red and blue degrees,
counted with multiplicity, are equal, and the incidences of at least one of
the two colors form a single forbidden part. -/
def BalancedParts (A : System V P E) (es : Multiset E) (T : Finset V)
    (col : V → V → Bool) : Prop :=
  ∀ v ∈ T, colorDegree A es col true v = colorDegree A es col false v ∧
    ∃ (b : Bool) (p : P), ColorIsPart A es col v b p

/-- The three conditions of Lemma 4.3 for a red–blue coloring `col` of the
parallel classes of `es` on the label set `T`. -/
structure Conditions (A : System V P E) (es : Multiset E) (T : Finset V)
    (col : V → V → Bool) : Prop where
  /-- The coloring is a coloring of parallel classes. -/
  coloring : ClassColoring col
  /-- Condition (1). -/
  one : SupportPentagons A es T col
  /-- Condition (2). -/
  two : BalancedParts A es T col
  /-- Condition (3): the total number of edges is `2` modulo `4`. -/
  three : es.card % 4 = 2

/-- An edge set alternates in color if it has as many red as blue
incidences at every label. For a circuit this says that its two edges at
each visited label have different colors. -/
def Alternating (A : System V P E) (col : V → V → Bool) (X : Multiset E) : Prop :=
  ∀ v, colorDegree A X col true v = colorDegree A X col false v

/-- The exceptional systems of lines 1658–1662. The edge set `R` is a simple
`K_5` on the labels `T`. Its edges are colored red and blue in two Hamilton
cycles, every forbidden part lies in one of the two resulting incidence
pairs at its label, and at least one pair at each label is a whole
forbidden part. -/
def IsExceptional (A : System V P E) (R : Multiset E) (T : Finset V) : Prop :=
  ∃ col : V → V → Bool, ClassColoring col ∧ T.card = 5 ∧
    (∀ e ∈ R, (A.left e).1 ∈ T ∧ (A.right e).1 ∈ T ∧ (A.left e).1 ≠ (A.right e).1) ∧
    (∀ u ∈ T, ∀ v ∈ T, u ≠ v → classSize A R u v = 1) ∧
    IsPentagon T col true ∧ IsPentagon T col false ∧
    (∀ v ∈ T, ∀ p : P, ∃ b : Bool, ∀ e ∈ R,
      (A.left e = (v,p) → edgeColor A col e = b) ∧
      (A.right e = (v,p) → edgeColor A col e = b)) ∧
    ∀ v ∈ T, ∃ (b : Bool) (p : P), ColorIsPart A R col v b p

section Counting

variable (A : System V P E)

theorem incidences_zero (test : E → Port V P → Prop) : incidences A 0 test = 0 := by
  simp [incidences]

theorem incidences_cons (e : E) (es : Multiset E) (test : E → Port V P → Prop) :
    incidences A (e ::ₘ es) test =
      ((if test e (A.left e) then 1 else 0) + (if test e (A.right e) then 1 else 0)) +
        incidences A es test := by
  simp [incidences]

theorem incidences_add (es fs : Multiset E) (test : E → Port V P → Prop) :
    incidences A (es + fs) test = incidences A es test + incidences A fs test := by
  simp [incidences]

theorem incidences_singleton (e : E) (test : E → Port V P → Prop) :
    incidences A {e} test =
      (if test e (A.left e) then 1 else 0) + (if test e (A.right e) then 1 else 0) := by
  simp [incidences]

theorem incidences_sum {α : Type*} (f : α → Multiset E) (cs : List α)
    (test : E → Port V P → Prop) :
    incidences A (cs.map f).sum test = (cs.map fun c => incidences A (f c) test).sum := by
  induction cs with
  | nil => simp [incidences_zero]
  | cons c cs ih => simp [incidences_add, ih]

/-- The count of incidences is the number of edges whose left end passes the
test plus the number of edges whose right end passes it. -/
theorem incidences_eq_countP (es : Multiset E) (test : E → Port V P → Prop) :
    incidences A es test =
      es.countP (fun e => test e (A.left e)) + es.countP (fun e => test e (A.right e)) := by
  induction es using Multiset.induction_on with
  | empty => simp [incidences_zero]
  | cons e es ih =>
    rw [incidences_cons, ih, Multiset.countP_cons, Multiset.countP_cons]
    omega

/-- The count over a set of distinct edges is the sum of the counts of its
edges. -/
theorem incidences_finset (F : Finset E) (test : E → Port V P → Prop) :
    incidences A F.val test = ∑ e ∈ F, incidences A {e} test := by
  rw [Finset.sum_eq_multiset_sum]
  unfold incidences
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro e _
  simp

theorem colorDegree_add (es fs : Multiset E) (col : V → V → Bool) (b : Bool) (v : V) :
    colorDegree A (es + fs) col b v = colorDegree A es col b v + colorDegree A fs col b v :=
  incidences_add A es fs _

theorem colorDegree_finset (F : Finset E) (col : V → V → Bool) (b : Bool) (v : V) :
    colorDegree A F.val col b v = ∑ e ∈ F, colorDegree A {e} col b v :=
  incidences_finset A F _

/-- Two tests that agree on the incidences of `es` give the same count. -/
theorem incidences_congr (es : Multiset E) (s t : E → Port V P → Prop)
    (h : ∀ e ∈ es, (s e (A.left e) ↔ t e (A.left e)) ∧ (s e (A.right e) ↔ t e (A.right e))) :
    incidences A es s = incidences A es t := by
  induction es using Multiset.induction_on with
  | empty => simp [incidences_zero]
  | cons e es ih =>
    obtain ⟨l, r⟩ := h e (Multiset.mem_cons_self _ _)
    have hl : (if s e (A.left e) then 1 else 0 : ℕ) = if t e (A.left e) then 1 else 0 := by
      by_cases a : s e (A.left e)
      · rw [ite_eq_left a, ite_eq_left (l.mp a)]
      · rw [ite_eq_right a, ite_eq_right (fun x => a (l.mpr x))]
    have hr : (if s e (A.right e) then 1 else 0 : ℕ) = if t e (A.right e) then 1 else 0 := by
      by_cases a : s e (A.right e)
      · rw [ite_eq_left a, ite_eq_left (r.mp a)]
      · rw [ite_eq_right a, ite_eq_right (fun x => a (r.mpr x))]
    rw [incidences_cons, incidences_cons, hl, hr,
      ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))]

/-- Counts are preserved by a map of edge inventories that matches the
incidences passing the tests. -/
theorem incidences_map {W Q I : Type*} (B : System W Q I) (g : I → E) (s : Multiset I)
    (t : E → Port V P → Prop) (t' : I → Port W Q → Prop)
    (h : ∀ i ∈ s, (t (g i) (A.left (g i)) ↔ t' i (B.left i)) ∧
      (t (g i) (A.right (g i)) ↔ t' i (B.right i))) :
    incidences A (s.map g) t = incidences B s t' := by
  induction s using Multiset.induction_on with
  | empty => simp [incidences_zero]
  | cons i s ih =>
    obtain ⟨l, r⟩ := h i (Multiset.mem_cons_self _ _)
    have hl : (if t (g i) (A.left (g i)) then 1 else 0 : ℕ) = if t' i (B.left i) then 1 else 0 := by
      by_cases a : t (g i) (A.left (g i))
      · rw [ite_eq_left a, ite_eq_left (l.mp a)]
      · rw [ite_eq_right a, ite_eq_right (fun x => a (l.mpr x))]
    have hr : (if t (g i) (A.right (g i)) then 1 else 0 : ℕ) =
        if t' i (B.right i) then 1 else 0 := by
      by_cases a : t (g i) (A.right (g i))
      · rw [ite_eq_left a, ite_eq_left (r.mp a)]
      · rw [ite_eq_right a, ite_eq_right (fun x => a (r.mpr x))]
    rw [Multiset.map_cons, incidences_cons, incidences_cons, hl, hr,
      ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))]

/-- A stronger test counts fewer incidences. -/
theorem incidences_mono (es : Multiset E) (s t : E → Port V P → Prop)
    (h : ∀ e ∈ es, (s e (A.left e) → t e (A.left e)) ∧ (s e (A.right e) → t e (A.right e))) :
    incidences A es s ≤ incidences A es t := by
  induction es using Multiset.induction_on with
  | empty => simp [incidences_zero]
  | cons e es ih =>
    obtain ⟨l, r⟩ := h e (Multiset.mem_cons_self _ _)
    have hl : (if s e (A.left e) then 1 else 0 : ℕ) ≤ if t e (A.left e) then 1 else 0 := by
      by_cases a : s e (A.left e)
      · rw [ite_eq_left a, ite_eq_left (l a)]
      · rw [ite_eq_right a]; exact Nat.zero_le _
    have hr : (if s e (A.right e) then 1 else 0 : ℕ) ≤ if t e (A.right e) then 1 else 0 := by
      by_cases a : s e (A.right e)
      · rw [ite_eq_left a, ite_eq_left (r a)]
      · rw [ite_eq_right a]; exact Nat.zero_le _
    have rest := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    rw [incidences_cons, incidences_cons]
    omega

/-- A positive count is witnessed by an incidence. -/
theorem incidences_pos (es : Multiset E) (test : E → Port V P → Prop)
    (h : 0 < incidences A es test) : ∃ e ∈ es, test e (A.left e) ∨ test e (A.right e) := by
  induction es using Multiset.induction_on with
  | empty => simp [incidences_zero] at h
  | cons e es ih =>
    by_cases here : test e (A.left e) ∨ test e (A.right e)
    · exact ⟨e, Multiset.mem_cons_self _ _, here⟩
    · have nl : ¬test e (A.left e) := fun x => here (Or.inl x)
      have nr : ¬test e (A.right e) := fun x => here (Or.inr x)
      rw [incidences_cons, ite_eq_right nl, ite_eq_right nr] at h
      obtain ⟨f, hf, hit⟩ := ih (by omega)
      exact ⟨f, Multiset.mem_cons_of_mem hf, hit⟩

/-- A count is zero if no incidence passes the test. -/
theorem incidences_eq_zero (es : Multiset E) (test : E → Port V P → Prop)
    (h : ∀ e ∈ es, ¬test e (A.left e) ∧ ¬test e (A.right e)) : incidences A es test = 0 := by
  by_contra ne
  obtain ⟨e, he, hit⟩ := incidences_pos A es test (Nat.pos_of_ne_zero ne)
  exact hit.elim (h e he).1 (h e he).2

/-- The incidences split according to a Boolean attribute of the edge. -/
theorem incidences_split (es : Multiset E) (test : E → Port V P → Prop) (attr : E → Bool) :
    incidences A es test = incidences A es (fun e q => test e q ∧ attr e = true) +
      incidences A es (fun e q => test e q ∧ attr e = false) := by
  induction es using Multiset.induction_on with
  | empty => simp [incidences_zero]
  | cons e es ih =>
    rw [incidences_cons, incidences_cons, incidences_cons, ih]
    by_cases l : test e (A.left e) <;> by_cases r : test e (A.right e) <;>
      cases a : attr e <;> simp [l, r] <;> omega

/-- The degree of a label is its red degree plus its blue degree. -/
theorem labelDegree_eq (es : Multiset E) (col : V → V → Bool) (v : V) :
    labelDegree A es v = colorDegree A es col true v + colorDegree A es col false v :=
  incidences_split A es (fun _ q => q.1 = v) (edgeColor A col)

/-- If the incidences of color `b` at `v` form the part `p`, then the size of
this part is the degree of `v` in color `b`. -/
theorem partSize_of_colorIsPart (es : Multiset E) (col : V → V → Bool) (v : V) (b : Bool)
    (p : P) (h : ColorIsPart A es col v b p) :
    partSize A es (v,p) = colorDegree A es col b v := by
  apply incidences_congr
  intro e he
  obtain ⟨l, r⟩ := h e he
  constructor
  · constructor
    · intro eq
      exact ⟨congrArg Prod.fst eq, (l (congrArg Prod.fst eq)).mp (congrArg Prod.snd eq)⟩
    · rintro ⟨lab, c⟩
      exact Prod.ext lab ((l lab).mpr c)
  · constructor
    · intro eq
      exact ⟨congrArg Prod.fst eq, (r (congrArg Prod.fst eq)).mp (congrArg Prod.snd eq)⟩
    · rintro ⟨lab, c⟩
      exact Prod.ext lab ((r lab).mpr c)

theorem ColorIsPart.mono {es fs : Multiset E} {col : V → V → Bool} {v : V} {b : Bool} {p : P}
    (h : ColorIsPart A es col v b p) (sub : ∀ e ∈ fs, e ∈ es) : ColorIsPart A fs col v b p :=
  fun e he => h e (sub e he)

end Counting

end Overfull.V64.FiveLabels
