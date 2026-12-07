import Overfull.V64FiveLabelsStructure
import Overfull.V64FiveLabelsTransport
import Overfull.V64FiveLabelsExceptionalSystem

/-! Lemma 4.3 of the manuscript (TeX label `lem:five-labels`, lines 1729–2035)
for a forbidden system `A`, an edge multiset `es` and a label set `T` with at
most five labels. "Eulerian" is `ContractCircuit.EvenCuts`, "admissible" is
`ContractCircuit.Admissible`, and a decomposition into compatible circuits is
`ContractCircuit.HasDecomposition`. The instances of the planar theorem of
Fleischner and Frank used by the paper (at most four labels, and five labels
with a missing adjacency) are the theorems `FourContract.four_label_decomposition`
and `FiveActual.missing_pair_decomposes` of the existing development. -/

namespace Overfull.V64

open Finset ContractCircuit FiveCorners FiveActual FiveLabels
open scoped Classical

variable {V P E : Type}

/-- Lemma 4.3, first sentence (lines 1730–1733): an Eulerian multigraph on at
most five labels with an admissible forbidden system decomposes into
compatible circuits and at most one exceptional system. This is the theorem
`FiveActual.five_label_occurrences` of the existing development, restated
with the paper's notion of an exceptional system. The same statement is
obtained again inside `five_labels` from the argument of the paper. -/
theorem five_labels_decomposition (A : System V P E) (es : Multiset E) (T : Finset V)
    (small : T.card ≤ 5)
    (supported : ∀ e ∈ es, (A.left e).1 ∈ T ∧ (A.right e).1 ∈ T)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1)
    (even : EvenCuts A es) (adm : Admissible A es) :
    ∃ (cs : List (Circuit A)) (R : Multiset E),
      (cs.map Circuit.edges).sum + R = es ∧ (R = 0 ∨ IsExceptional A R T) := by
  obtain ⟨cs, n, ident, R, cover, res⟩ :=
    five_label_occurrences A es T small supported loopless even adm
  refine ⟨cs, R.val.map ident, cover, ?_⟩
  rcases res with rfl | ⟨order, ⟨X⟩⟩
  · exact Or.inl (by simp)
  · right
    have inside (i : Fin n) (hi : i ∈ R) : ident i ∈ es :=
      cover ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem ident hi))
    have sup : ∀ i ∈ R.val, (A.left (ident i)).1 ∈ T ∧ (A.right (ident i)).1 ∈ T :=
      fun i hi => supported _ (inside i hi)
    apply exceptional_transport A order ident R.val sup
    apply isExceptional_of_exceptional _ R X
    intro i hi eq
    exact loopless _ (inside i hi) (coordinate_inj order (sup i hi).1 (sup i hi).2 eq)

/-- Lemma 4.3, converse direction and last sentence (lines 1759–2035). If
there is no decomposition into compatible circuits, the parallel classes have
a red–blue coloring with conditions (1)–(3), and the system is the sum of
alternating four-cycles and one exceptional system. -/
theorem five_labels_converse (A : System V P E) (es : Multiset E) (T : Finset V)
    (small : T.card ≤ 5)
    (supported : ∀ e ∈ es, (A.left e).1 ∈ T ∧ (A.right e).1 ∈ T)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1)
    (even : EvenCuts A es) (adm : Admissible A es) (none : ¬HasDecomposition A es) :
    ∃ col : V → V → Bool, Conditions A es T col ∧
      ∃ (cs : List (Circuit A)) (R : Multiset E), (cs.map Circuit.edges).sum + R = es ∧
        (∀ c ∈ cs, c.edges.card = 4 ∧ Alternating A col c.edges) ∧ IsExceptional A R T := by
  have five : T.card = 5 := by
    by_contra ne
    exact none (FourContract.four_label_decomposition A es T (by omega) supported loopless
      even adm)
  have size : Fintype.card T = 5 := by simpa using five
  obtain ⟨order⟩ : Nonempty (L ≃ T) := ⟨(Fintype.equivFinOfCardEq size).symm⟩
  obtain ⟨n, ident, map⟩ := occurrences es
  have hits (i : Fin n) : ident i ∈ es := map ▸ Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  have good := reindex_instance A ident es map T supported loopless even adm
  obtain ⟨bl, be, ba, lift⟩ := rename_instance (FourLabel.reindex A ident) univ T order good
  have bnone : ¬HasDecomposition (canonicalSystem A order ident) (univ : Finset (Fin n)).val := by
    intro h
    have back := FourLabel.forget_occurrences A ident univ.val (lift h)
    rw [map] at back
    exact none back
  obtain ⟨col', cond, cs, R, cover, fours, ⟨X⟩⟩ :=
    canonical_converse (canonicalSystem A order ident) univ bl be ba bnone
  have sup (i : Fin n) : (A.left (ident i)).1 ∈ T ∧ (A.right (ident i)).1 ∈ T :=
    supported _ (hits i)
  have condA := conditions_transport A order ident univ.val (fun i _ => sup i) col' cond
  rw [map] at condA
  refine ⟨_, condA, ?_⟩
  obtain ⟨ds, sum, all⟩ := circuits_transport A order ident cs (fun _ _ i _ => sup i)
    (fun X => X.card = 4 ∧
      Alternating A (fun u v => col' (coordinate order u) (coordinate order v)) X)
    (fun c hc => ⟨by rw [Multiset.card_map]; exact (fours c hc).1,
      alternating_transport A order ident c.edges (fun i _ => sup i) col' (fours c hc).2⟩)
  refine ⟨ds, R.val.map ident, ?_, all, ?_⟩
  · rw [sum, ← Multiset.map_add, cover, map]
  · apply exceptional_transport A order ident R.val (fun i _ => sup i)
    exact isExceptional_of_exceptional _ R X (fun i _ => bl i (mem_univ i))

/-- **Lemma 4.3** (lines 1729–1746). Let `es` be an Eulerian loopless edge
multiset on at most five labels `T` with an admissible forbidden system `A`.
Then `es` decomposes into compatible circuits and at most one exceptional
system. It has no decomposition entirely into compatible circuits if and only
if its parallel classes have a red–blue coloring with conditions (1)–(3).
In this case the compatible circuits outside the exception can all be taken
to be alternating four-cycles. -/
theorem five_labels (A : System V P E) (es : Multiset E) (T : Finset V)
    (small : T.card ≤ 5)
    (supported : ∀ e ∈ es, (A.left e).1 ∈ T ∧ (A.right e).1 ∈ T)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1)
    (even : EvenCuts A es) (adm : Admissible A es) :
    (∃ (cs : List (Circuit A)) (R : Multiset E),
      (cs.map Circuit.edges).sum + R = es ∧ (R = 0 ∨ IsExceptional A R T)) ∧
    (¬HasDecomposition A es ↔ ∃ col : V → V → Bool, Conditions A es T col) ∧
    (¬HasDecomposition A es → ∃ col : V → V → Bool, Conditions A es T col ∧
      ∃ (cs : List (Circuit A)) (R : Multiset E), (cs.map Circuit.edges).sum + R = es ∧
        (∀ c ∈ cs, c.edges.card = 4 ∧ Alternating A col c.edges) ∧ IsExceptional A R T) := by
  refine ⟨?_, ⟨?_, ?_⟩, five_labels_converse A es T small supported loopless even adm⟩
  · by_cases dec : HasDecomposition A es
    · obtain ⟨cs, cover⟩ := dec
      exact ⟨cs, 0, by rw [add_zero]; exact cover, Or.inl rfl⟩
    · obtain ⟨_, _, cs, R, cover, _, ex⟩ :=
        five_labels_converse A es T small supported loopless even adm dec
      exact ⟨cs, R, cover, Or.inr ex⟩
  · intro none
    obtain ⟨col, cond, _⟩ := five_labels_converse A es T small supported loopless even adm none
    exact ⟨col, cond⟩
  · rintro ⟨col, cond⟩
    exact no_decomposition_of_conditions A es T small supported loopless col cond.coloring
      cond.two cond.three

end Overfull.V64
