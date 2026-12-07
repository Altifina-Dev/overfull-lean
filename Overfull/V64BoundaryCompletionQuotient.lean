import Overfull.ContractCircuit
import Overfull.V64Multigraph
import Mathlib.Tactic.Ring

/-! The quotient on the labels in the completion of the proof of Theorem 4.1
(TeX lines 2433–2455), in the language of `Overfull.ContractCircuit`.

A forbidden system is a `ContractCircuit.System`: its ports are pairs of a
label and a forbidden part. For the quotient of a multigraph on the labels of
its vertices, the forbidden part of an incidence is the vertex before
contraction (`quotientSystem`). The graph `J⁺` adds the auxiliary vertices
and the auxiliary edges to the crossing subgraph of `J*` (`augment`).

The file also states the consequence of Lemma 4.3 that the proof of
Theorem 4.1 uses (`FiveLabelAlternative`), and relates the slack of a
singleton edge cut to the number of edges at a label and in a port. -/

namespace Overfull.V64

open Finset ContractCircuit
open scoped Classical

/-- The quotient of a multigraph on the labels of its vertices (TeX lines
1605–1611 and 2449–2451): "contract the set of vertices assigned to each
label, keeping the incidences at each vertex before contraction as one
forbidden part". The port of an incidence is the pair of the label and the
vertex before contraction. -/
def Multigraph.quotientSystem {W F L : Type*} (K : Multigraph W F) (lab : W → L) :
    System L W F where
  left f := (lab (K.ends f).1, (K.ends f).1)
  right f := (lab (K.ends f).2, (K.ends f).2)

/-- The graph `J⁺` (TeX lines 2436–2440): "Let `J⁺` be obtained from the
crossing subgraph of `J*` by adding one auxiliary vertex assigned to each
label `j` with `p_j = 1`, and the edges specified next. For each pair in `ℳ`,
give its two new vertices `Δ` parallel edges, called an auxiliary type."

`K` is the crossing subgraph of `J*`, the type `Ty` indexes the pairs of `ℳ`,
that is, the auxiliary types, and `D` stands for `Δ`. The two auxiliary
vertices of the type `t` are `(t,false)` and `(t,true)`, and its `D` parallel
edges are the pairs `(t,n)` with `n : Fin D`. -/
def Multigraph.augment {W F : Type*} (K : Multigraph W F) (Ty : Type*) (D : ℕ) :
    Multigraph (W ⊕ Ty × Bool) (F ⊕ Ty × Fin D) where
  ends e := match e with
    | .inl f => (.inl (K.ends f).1, .inl (K.ends f).2)
    | .inr a => (.inr (a.1, false), .inr (a.1, true))
  loopless e := by
    cases e with
    | inl f => exact fun h => K.loopless f (Sum.inl.inj h)
    | inr a => exact fun h => Bool.false_ne_true (congrArg Prod.snd (Sum.inr.inj h))

/-- The labels of the vertices of `J⁺`: a vertex of `J*` keeps its label, and
the two auxiliary vertices of the type `t` are assigned to the two labels of
the pair `pair t` of `ℳ`. -/
def augmentLabel {W L Ty : Type*} (lab : W → L) (pair : Ty → L × L) : W ⊕ Ty × Bool → L
  | .inl w => lab w
  | .inr (t, false) => (pair t).1
  | .inr (t, true) => (pair t).2

/-- The number of elements of a sum type with a property. -/
theorem card_filter_sumType {α β : Type*} [Fintype α] [Fintype β] (p : α ⊕ β → Prop)
    [DecidablePred p] :
    (univ.filter p).card =
      (univ.filter fun a => p (.inl a)).card + (univ.filter fun b => p (.inr b)).card := by
  rw [card_filter,card_filter,card_filter,Fintype.sum_sum_type]

namespace Forbidden

variable {X P E : Type*}

/-- The edge `e` has an incidence in the port `p`. -/
def Through (A : System X P E) (p : Port X P) (e : E) : Prop :=
  A.left e = p ∨ A.right e = p

/-- The edge `e` has an end at the label `v`. -/
def Meets (A : System X P E) (v : X) (e : E) : Prop :=
  (A.left e).1 = v ∨ (A.right e).1 = v

/-- Some edge of `es` has an incidence at the label `v` in a forbidden part
selected by `sel`, and its other end at the label `a`. -/
def Reaches (A : System X P E) (es : Multiset E) (v : X) (sel : P → Prop) (a : X) : Prop :=
  ∃ e ∈ es, ((A.left e).1 = v ∧ sel (A.left e).2 ∧ (A.right e).1 = a) ∨
    ((A.right e).1 = v ∧ sel (A.right e).2 ∧ (A.left e).1 = a)

theorem Reaches.mono {A : System X P E} {es fs : Multiset E} (sub : ∀ e ∈ es, e ∈ fs) {v : X}
    {sel : P → Prop} {a : X} (h : Reaches A es v sel a) : Reaches A fs v sel a := by
  obtain ⟨e,he,ends⟩ := h
  exact ⟨e,sub e he,ends⟩

/-- The consequence of Lemma 4.3 that is used in the proof of Theorem 4.1
(TeX lines 2523–2526): "If `H` has no compatible circuit decomposition,
Lemma 4.3 gives five labels. At each label it gives a half-degree forbidden
part and its complement, each meeting two distinct neighbors."

Lemma 4.3 belongs to another part of the formalization; this proposition is
its consequence for one system `A`, one edge multiset `es` and one label set
`T`. Under its hypotheses no edge of `es` is a loop, so an edge has at most
one incidence at a label, and the number of incidences of `es` in a port or
at a label is the number of edges through the port or meeting the label. -/
def FiveLabelAlternative (A : System X P E) (es : Multiset E) (T : Finset X) : Prop :=
  T.card ≤ 5 → (∀ e ∈ es, (A.left e).1 ∈ T ∧ (A.right e).1 ∈ T) →
    (∀ e ∈ es, (A.left e).1 ≠ (A.right e).1) → EvenCuts A es → Admissible A es →
    ¬ HasDecomposition A es →
    T.card = 5 ∧ ∀ v ∈ T, ∃ p : P,
      2 * (es.filter (Through A (v,p))).card = (es.filter (Meets A v)).card ∧
      (∃ a b, a ≠ b ∧ Reaches A es v (fun q => q = p) a ∧ Reaches A es v (fun q => q = p) b) ∧
      ∃ a b, a ≠ b ∧ Reaches A es v (fun q => q ≠ p) a ∧ Reaches A es v (fun q => q ≠ p) b

private theorem singleton_score (A : System X P E) (v : X) (p : P) (e : E)
    (ne : (A.left e).1 ≠ (A.right e).1) :
    score (atLabel v (A.left e).1) (atLabel v (A.right e).1) (portMark A (v,p) e) =
      (if Meets A v e then 1 else 0) - 2 * (if Through A (v,p) e then 1 else 0) := by
  have hl : atLabel v (A.left e).1 = true ↔ (A.left e).1 = v := by simp [atLabel]
  have hr : atLabel v (A.right e).1 = true ↔ (A.right e).1 = v := by simp [atLabel]
  have hm : portMark A (v,p) e = true ↔ Through A (v,p) e := by simp [portMark,Through]
  have leftOnly (h : (A.left e).1 = v) : atLabel v (A.left e).1 = true ∧
      atLabel v (A.right e).1 = false :=
    ⟨hl.mpr h,Bool.eq_false_iff.mpr fun x => ne (h.trans (hr.mp x).symm)⟩
  have rightOnly (h : (A.right e).1 = v) : atLabel v (A.left e).1 = false ∧
      atLabel v (A.right e).1 = true :=
    ⟨Bool.eq_false_iff.mpr fun x => ne ((hl.mp x).trans h.symm),hr.mpr h⟩
  by_cases t : Through A (v,p) e
  · have m : Meets A v e :=
      t.elim (fun h => Or.inl (congrArg Prod.fst h)) (fun h => Or.inr (congrArg Prod.fst h))
    rw [ite_eq_left t,ite_eq_left m,hm.mpr t]
    rcases m with h | h
    · rw [(leftOnly h).1,(leftOnly h).2]
      decide
    · rw [(rightOnly h).1,(rightOnly h).2]
      decide
  · rw [ite_eq_right t,Bool.eq_false_iff.mpr fun x => t (hm.mp x)]
    by_cases m : Meets A v e
    · rw [ite_eq_left m]
      rcases m with h | h
      · rw [(leftOnly h).1,(leftOnly h).2]
        decide
      · rw [(rightOnly h).1,(rightOnly h).2]
        decide
    · rw [ite_eq_right m,Bool.eq_false_iff.mpr fun x => m (Or.inl (hl.mp x)),
        Bool.eq_false_iff.mpr fun x => m (Or.inr (hr.mp x))]
      decide

/-- The slack of the singleton edge cut at a label `v` for the forbidden part
`p`: the number of edges at `v` minus twice the number of edges in the port
`(v,p)`. In particular the part has half the degree exactly when this slack
is zero. -/
theorem singleton_slack (A : System X P E) (es : Multiset E)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1) (v : X) (p : P) :
    slack A es (atLabel v) (portMark A (v,p)) =
      ((es.filter (Meets A v)).card : ℤ) - 2 * ((es.filter (Through A (v,p))).card : ℤ) := by
  induction es using Multiset.induction_on with
  | empty => simp [slack]
  | cons e es ih =>
    have rest := ih (fun x hx => loopless x (Multiset.mem_cons_of_mem hx))
    have one := singleton_score A v p e (loopless e (Multiset.mem_cons_self e es))
    have step : slack A (e ::ₘ es) (atLabel v) (portMark A (v,p)) =
        score (atLabel v (A.left e).1) (atLabel v (A.right e).1) (portMark A (v,p) e) +
          slack A es (atLabel v) (portMark A (v,p)) := by simp [slack]
    rw [step,one,rest]
    by_cases m : Meets A v e
    · by_cases t : Through A (v,p) e
      · rw [Multiset.filter_cons_of_pos _ m,Multiset.filter_cons_of_pos _ t,ite_eq_left m,
          ite_eq_left t,Multiset.card_cons,Multiset.card_cons]
        push_cast
        ring
      · rw [Multiset.filter_cons_of_pos _ m,Multiset.filter_cons_of_neg _ t,ite_eq_left m,
          ite_eq_right t,Multiset.card_cons]
        push_cast
        ring
    · have t : ¬ Through A (v,p) e := fun t => m
        (t.elim (fun h => Or.inl (congrArg Prod.fst h)) (fun h => Or.inr (congrArg Prod.fst h)))
      rw [Multiset.filter_cons_of_neg _ m,Multiset.filter_cons_of_neg _ t,ite_eq_right m,
        ite_eq_right t]
      ring

end Forbidden

end Overfull.V64
