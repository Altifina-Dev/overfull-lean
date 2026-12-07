import Overfull.V64FiveLabelsLemma

/-! The consequence of Lemma 4.3 used at the end of the proof of Theorem 4.1
(lines 2522–2526 of the TeX): "If `H` has no compatible circuit decomposition,
Lemma 4.3 gives five labels. At each label it gives a half-degree forbidden
part and its complement, each meeting two distinct neighbors." -/

namespace Overfull.V64

open Finset ContractCircuit FiveLabels
open scoped Classical

namespace FiveLabels

variable {V P E : Type*}

/-- The edge `e` passes through the port `p` and its other end is at the
label `u`. -/
def LeadsFrom (A : System V P E) (p : Port V P) (e : E) (u : V) : Prop :=
  (A.left e = p ∧ (A.right e).1 = u) ∨ (A.right e = p ∧ (A.left e).1 = u)

/-- The edge `e` has an end at the label `v` outside the part `p`, and its
other end is at the label `u`. -/
def LeadsAround (A : System V P E) (v : V) (p : P) (e : E) (u : V) : Prop :=
  ((A.left e).1 = v ∧ (A.left e).2 ≠ p ∧ (A.right e).1 = u) ∨
    ((A.right e).1 = v ∧ (A.right e).2 ≠ p ∧ (A.left e).1 = u)

/-- A label of a pentagon of color `b` has two distinct neighbors along
classes of color `b`. -/
theorem pentagon_neighbors (T : Finset V) (col : V → V → Bool) (b : Bool)
    (h : IsPentagon T col b) {v : V} (hv : v ∈ T) :
    ∃ u ∈ T, ∃ w ∈ T, u ≠ w ∧ u ≠ v ∧ w ≠ v ∧ col v u = b ∧ col v w = b := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨k, hk⟩ : ∃ k, σ k = ⟨v, hv⟩ := ⟨σ.symm ⟨v, hv⟩, σ.apply_symm_apply _⟩
  have facts : ∀ k : Fin 5, k ≠ k + 1 ∧ k ≠ k + 4 ∧ k + 1 ≠ k + 4 ∧
      (k + 4 = k + 1 ∨ k = k + 4 + 1) := by decide
  obtain ⟨n1, n4, n14, back⟩ := facts k
  have vk : (σ k : V) = v := congrArg Subtype.val hk
  refine ⟨σ (k + 1), (σ (k + 1)).property, σ (k + 4), (σ (k + 4)).property, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun eq => n14 (σ.injective (Subtype.ext eq))
  · exact fun eq => n1 (σ.injective (Subtype.ext (vk.trans eq.symm)))
  · exact fun eq => n4 (σ.injective (Subtype.ext (vk.trans eq.symm)))
  · rw [← vk]; exact (hσ k (k + 1) n1).mpr (Or.inl rfl)
  · rw [← vk]; exact (hσ k (k + 4) n4).mpr back

/-- Under conditions (1) and (2), the part formed by one color at a label has
half the degree, and both this part and its complement meet two distinct
other labels. -/
theorem half_parts_of_conditions (A : System V P E) (es : Multiset E) (T : Finset V)
    (col : V → V → Bool) (cond : Conditions A es T col) {v : V} (hv : v ∈ T) :
    ∃ p : P, 2 * partSize A es (v,p) = labelDegree A es v ∧
      (∃ u w : V, u ≠ w ∧ u ≠ v ∧ w ≠ v ∧
        (∃ e ∈ es, LeadsFrom A (v,p) e u) ∧ (∃ e ∈ es, LeadsFrom A (v,p) e w)) ∧
      (∃ u w : V, u ≠ w ∧ u ≠ v ∧ w ≠ v ∧
        (∃ e ∈ es, LeadsAround A v p e u) ∧ (∃ e ∈ es, LeadsAround A v p e w)) := by
  obtain ⟨coloring, ⟨_, support, red, blue⟩, two, _⟩ := cond
  obtain ⟨bal, b, p, part⟩ := two v hv
  have pent (c : Bool) : IsPentagon T col c := by
    cases c
    · exact blue
    · exact red
  have edge (u : V) (hu : u ∈ T) (ne : u ≠ v) : ∃ e ∈ es,
      (edgeColor A col e = b → LeadsFrom A (v,p) e u) ∧
      (edgeColor A col e ≠ b → LeadsAround A v p e u) ∧ edgeColor A col e = col v u := by
    obtain ⟨e, he, joined⟩ := support v hv u hu (Ne.symm ne)
    obtain ⟨pl, pr⟩ := part e he
    refine ⟨e, he, ?_⟩
    rcases joined with ⟨l, r⟩ | ⟨l, r⟩
    · refine ⟨fun c => Or.inl ⟨Prod.ext l ((pl l).mpr c), r⟩,
        fun c => Or.inl ⟨l, fun eq => c ((pl l).mp eq), r⟩, ?_⟩
      unfold edgeColor
      rw [l, r]
    · refine ⟨fun c => Or.inr ⟨Prod.ext r ((pr r).mpr c), l⟩,
        fun c => Or.inr ⟨r, fun eq => c ((pr r).mp eq), l⟩, ?_⟩
      unfold edgeColor
      rw [l, r]
      exact coloring u v
  refine ⟨p, ?_, ?_, ?_⟩
  · have size := partSize_of_colorIsPart A es col v b p part
    have deg := labelDegree_eq A es col v
    cases b <;> omega
  · obtain ⟨u, hu, w, hw, uw, uv, wv, cu, cw⟩ := pentagon_neighbors T col b (pent b) hv
    obtain ⟨e, he, from', _, ce⟩ := edge u hu uv
    obtain ⟨f, hf, from'', _, cf⟩ := edge w hw wv
    exact ⟨u, w, uw, uv, wv, ⟨e, he, from' (ce.trans cu)⟩, ⟨f, hf, from'' (cf.trans cw)⟩⟩
  · obtain ⟨u, hu, w, hw, uw, uv, wv, cu, cw⟩ := pentagon_neighbors T col (!b) (pent (!b)) hv
    obtain ⟨e, he, _, around, ce⟩ := edge u hu uv
    obtain ⟨f, hf, _, around', cf⟩ := edge w hw wv
    have other : ∀ b x : Bool, x = !b → x ≠ b := by decide
    exact ⟨u, w, uw, uv, wv, ⟨e, he, around (other b _ (ce.trans cu))⟩,
      ⟨f, hf, around' (other b _ (cf.trans cw))⟩⟩

end FiveLabels

/-- The consequence of Lemma 4.3 used in the completion of the proof of
Theorem 4.1 (lines 2522–2526). If an Eulerian admissible loopless system on at
most five labels has no compatible circuit decomposition, there are exactly
five labels, and at each label `v` there is a forbidden part `p` with half
the degree of `v` such that the edges through `(v,p)` lead to at least two
distinct other labels and the other edges at `v` also lead to at least two
distinct other labels. -/
theorem five_label_half_parts {V P E : Type} (A : ContractCircuit.System V P E)
    (es : Multiset E) (T : Finset V) (small : T.card ≤ 5)
    (supported : ∀ e ∈ es, (A.left e).1 ∈ T ∧ (A.right e).1 ∈ T)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1)
    (even : EvenCuts A es) (adm : Admissible A es) (none : ¬HasDecomposition A es) :
    T.card = 5 ∧ ∀ v ∈ T, ∃ p : P,
      2 * partSize A es (v,p) = labelDegree A es v ∧
      (∃ u w : V, u ≠ w ∧ u ≠ v ∧ w ≠ v ∧
        (∃ e ∈ es, LeadsFrom A (v,p) e u) ∧ (∃ e ∈ es, LeadsFrom A (v,p) e w)) ∧
      (∃ u w : V, u ≠ w ∧ u ≠ v ∧ w ≠ v ∧
        (∃ e ∈ es, LeadsAround A v p e u) ∧ (∃ e ∈ es, LeadsAround A v p e w)) := by
  obtain ⟨col, cond, _⟩ := five_labels_converse A es T small supported loopless even adm none
  exact ⟨cond.one.1, fun v hv => half_parts_of_conditions A es T col cond hv⟩

/-- The statement of `five_label_half_parts` with the counts written out:
the number of incidences in the port `(v,p)` and the degree of `v` are the
numbers of left ends plus the numbers of right ends. -/
theorem five_label_half_parts_counts {V P E : Type} (A : ContractCircuit.System V P E)
    (es : Multiset E) (T : Finset V) (small : T.card ≤ 5)
    (supported : ∀ e ∈ es, (A.left e).1 ∈ T ∧ (A.right e).1 ∈ T)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1)
    (even : EvenCuts A es) (adm : Admissible A es) (none : ¬HasDecomposition A es) :
    T.card = 5 ∧ ∀ v ∈ T, ∃ p : P,
      2 * (es.countP (fun e => A.left e = (v,p)) + es.countP (fun e => A.right e = (v,p))) =
        es.countP (fun e => (A.left e).1 = v) + es.countP (fun e => (A.right e).1 = v) ∧
      (∃ u w : V, u ≠ w ∧ u ≠ v ∧ w ≠ v ∧
        (∃ e ∈ es, (A.left e = (v,p) ∧ (A.right e).1 = u) ∨
          (A.right e = (v,p) ∧ (A.left e).1 = u)) ∧
        (∃ e ∈ es, (A.left e = (v,p) ∧ (A.right e).1 = w) ∨
          (A.right e = (v,p) ∧ (A.left e).1 = w))) ∧
      (∃ u w : V, u ≠ w ∧ u ≠ v ∧ w ≠ v ∧
        (∃ e ∈ es, ((A.left e).1 = v ∧ (A.left e).2 ≠ p ∧ (A.right e).1 = u) ∨
          ((A.right e).1 = v ∧ (A.right e).2 ≠ p ∧ (A.left e).1 = u)) ∧
        (∃ e ∈ es, ((A.left e).1 = v ∧ (A.left e).2 ≠ p ∧ (A.right e).1 = w) ∨
          ((A.right e).1 = v ∧ (A.right e).2 ≠ p ∧ (A.left e).1 = w))) := by
  obtain ⟨five, all⟩ := five_label_half_parts A es T small supported loopless even adm none
  refine ⟨five, fun v hv => ?_⟩
  obtain ⟨p, half, through, around⟩ := all v hv
  refine ⟨p, ?_, through, around⟩
  rw [partSize, labelDegree, incidences_eq_countP, incidences_eq_countP] at half
  convert half

end Overfull.V64
