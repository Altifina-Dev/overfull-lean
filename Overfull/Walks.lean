import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Walk counts and degrees

At the start of Section 5, the manuscript counts walks of fixed length
between specified endpoints by exposing the first edge. The branching bound
`m` can be any upper bound for the degrees. In particular the same argument
applies with the order of a graph or the size of its larger bipartite side.
-/

namespace Overfull

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Extending a walk by one initial edge gives at most one family for each
neighbor of the initial vertex. -/
theorem walkCount_succ_le (n M : ℕ) (u v : V)
    (h : ∀ w ∈ G.neighborSet u, (G.finsetWalkLength n w v).card ≤ M) :
    (G.finsetWalkLength (n + 1) u v).card ≤ G.degree u * M := by
  rw [SimpleGraph.finsetWalkLength]
  refine Finset.card_biUnion_le_card_mul _ _ M ?_ |>.trans ?_
  · intro w _
    simpa using h w w.property
  · simp [G.card_neighborSet_eq_degree]

/-- With branching bounded by `m`, two fixed endpoints admit at most
`m ^ k` walks of length `k + 1`. The base case uses simplicity. -/
theorem walkCount_le_pow (m : ℕ) (hm : ∀ z, G.degree z ≤ m)
    (k : ℕ) (u v : V) : (G.finsetWalkLength (k + 1) u v).card ≤ m ^ k := by
  induction k generalizing u with
  | zero =>
    rw [pow_zero]
    apply Finset.card_le_one_iff.mpr
    intro p q hp hq
    exact SimpleGraph.Walk.eq_of_length_le_one
      (SimpleGraph.mem_finsetWalkLength_iff.mp hp).le
      (SimpleGraph.mem_finsetWalkLength_iff.mp hq).le
  | succ k ih =>
    calc
      _ ≤ G.degree u * m ^ k := walkCount_succ_le G _ _ u v (fun w _ => ih w)
      _ ≤ m * m ^ k := Nat.mul_le_mul_right _ (hm u)
      _ = _ := (pow_succ' m k).symm

/-- The manuscript's upper bound for walks with prescribed endpoints.
The first internal vertex has at most `G.degree u` choices. -/
theorem walkCount_le_degree_mul_pow (m : ℕ) (hm : ∀ z, G.degree z ≤ m)
    (k : ℕ) (u v : V) :
    (G.finsetWalkLength (k + 2) u v).card ≤ G.degree u * m ^ k :=
  walkCount_succ_le G _ _ u v (fun w _ => walkCount_le_pow G m hm k w v)

/-- Section 5, page 24. It suffices that each start vertex have even one
end vertex meeting the walk lower bound. The end may equal the start. -/
theorem degree_ge_of_many_walks (m : ℕ) (hm : 0 < m) (hdeg : ∀ z, G.degree z ≤ m)
    (k : ℕ) (b : ℝ)
    (hwalk : ∀ u, ∃ v, b * (m : ℝ) ^ (k + 1) ≤
      ((G.finsetWalkLength (k + 2) u v).card : ℝ)) (u : V) :
    b * m ≤ (G.degree u : ℝ) := by
  obtain ⟨v, hv⟩ := hwalk u
  have hupper : ((G.finsetWalkLength (k + 2) u v).card : ℝ) ≤
      (G.degree u : ℝ) * (m : ℝ) ^ k := by
    exact_mod_cast walkCount_le_degree_mul_pow G m hdeg k u v
  have hpower : 0 < (m : ℝ) ^ k := by positivity
  apply le_of_mul_le_mul_right _ hpower
  simpa [pow_succ', mul_assoc] using hv.trans hupper

/-- Lemma 3.4, forbidden internal vertices. Among the length-`k+2` walks
from `u` to `v`, at most `(k+1) * |Z| * m^k` meet `Z` at an internal
position. Equal endpoints and walks with repeated vertices are allowed. -/
theorem walkCount_meeting_internal_set_le (m : ℕ) (hm : ∀ z, G.degree z ≤ m)
    (k : ℕ) (u v : V) (Z : Finset V) :
    ((G.finsetWalkLength (k + 2) u v).filter
      (fun p => ∃ i : Fin (k + 1), p.getVert (i.val + 1) ∈ Z)).card ≤
      (k + 1) * Z.card * m ^ k := by
  classical
  -- Split a walk immediately after the marked position.
  let family (i : Fin (k + 1)) (z : V) : Finset (G.Walk u v) :=
    ((G.finsetWalkLength (i.val + 1) u z) ×ˢ
      (G.finsetWalkLength (k - i.val + 1) z v)).image
        (fun pair => pair.1.append pair.2)
  have hcount (i : Fin (k + 1)) (z : V) : (family i z).card ≤ m ^ k := by
    have hi : i.val ≤ k := by omega
    calc
      _ ≤ _ := Finset.card_image_le
      _ = _ := Finset.card_product _ _
      _ ≤ m ^ i.val * m ^ (k - i.val) :=
        Nat.mul_le_mul (walkCount_le_pow G m hm _ _ _) (walkCount_le_pow G m hm _ _ _)
      _ = m ^ k := by rw [← pow_add, Nat.add_sub_of_le hi]
  have hsubset : ((G.finsetWalkLength (k + 2) u v).filter
      (fun p => ∃ i : Fin (k + 1), p.getVert (i.val + 1) ∈ Z)) ⊆
      Finset.univ.biUnion (fun i => Z.biUnion (family i)) := by
    intro p hp
    obtain ⟨hp, i, hz⟩ := Finset.mem_filter.mp hp
    have hlen := SimpleGraph.mem_finsetWalkLength_iff.mp hp
    have hi : i.val ≤ k := by omega
    apply Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    apply Finset.mem_biUnion.mpr ⟨_, hz, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨(p.take (i.val + 1), p.drop (i.val + 1)), Finset.mem_product.mpr ⟨?_, ?_⟩,
      p.append_take_drop_eq _⟩
    · apply SimpleGraph.mem_finsetWalkLength_iff.mpr
      rw [SimpleGraph.Walk.take_length, hlen]
      exact inf_eq_left.mpr (by omega)
    · apply SimpleGraph.mem_finsetWalkLength_iff.mpr
      rw [SimpleGraph.Walk.drop_length, hlen]
      omega
  calc
    _ ≤ _ := Finset.card_le_card hsubset
    _ ≤ Finset.univ.card * (Z.card * m ^ k) :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun i _ =>
        Finset.card_biUnion_le_card_mul _ _ _ (fun z _ => hcount i z))
    _ = _ := by simp [Nat.mul_assoc]

/-- Walks destroyed by deleting the edges of `D` from `G`. -/
noncomputable def walksUsingEdge (D : SimpleGraph V) (n : ℕ) (u v : V) :
    Finset (G.Walk u v) := by
  classical
  exact (G.finsetWalkLength n u v).filter (fun p => ∃ e ∈ p.edges, e ∈ D.edgeSet)

private theorem mem_walksUsingEdge (D : SimpleGraph V) {n : ℕ} {u v : V} {p : G.Walk u v} :
    p ∈ walksUsingEdge G D n u v ↔ p.length = n ∧ ∃ e ∈ p.edges, e ∈ D.edgeSet := by
  classical
  simp [walksUsingEdge, SimpleGraph.mem_finsetWalkLength_iff]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem marked_length_two (D : SimpleGraph V) {u v : V} (p : G.Walk u v)
    (hlen : p.length = 2) (hbad : ∃ e ∈ p.edges, e ∈ D.edgeSet) :
    D.Adj u (p.getVert 1) ∨ D.Adj v (p.getVert 1) := by
  cases p with
  | nil => simp at hlen
  | cons huv q =>
    cases q with
    | nil => simp at hlen
    | cons hwr r =>
      cases r with
      | cons _ _ => simp [SimpleGraph.Walk.length_cons] at hlen
      | nil =>
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hbad
        obtain ⟨e, h | h, he⟩ := hbad
        · subst e
          exact Or.inl he
        · subst e
          exact Or.inr (D.adj_symm he)

/-- Lemma 3.4, deleted edges. At most `(k+2) * d * m^k` walks of length
`k+2` between two fixed vertices use a deleted edge, where `d` bounds
the deleted degree and `m` bounds the degree of the host graph. -/
theorem walkCount_using_deleted_edge_le (D : SimpleGraph V) [DecidableRel D.Adj]
    (m d : ℕ) (hm : ∀ z, G.degree z ≤ m) (hd : ∀ z, D.degree z ≤ d)
    (k : ℕ) (u v : V) :
    (walksUsingEdge G D (k + 2) u v).card ≤ (k + 2) * d * m ^ k := by
  classical
  induction k generalizing u with
  | zero =>
    let Z := D.neighborFinset u ∪ D.neighborFinset v
    have hsub : walksUsingEdge G D 2 u v ⊆ (G.finsetWalkLength 2 u v).filter
        (fun p => ∃ i : Fin 1, p.getVert (i.val + 1) ∈ Z) := by
      intro p hp
      obtain ⟨hlen, hbad⟩ := (mem_walksUsingEdge G D).mp hp
      apply Finset.mem_filter.mpr ⟨SimpleGraph.mem_finsetWalkLength_iff.mpr hlen, ?_⟩
      exact ⟨0, Finset.mem_union.mpr <| (marked_length_two G D p hlen hbad).imp
        (D.mem_neighborFinset _ _).mpr (D.mem_neighborFinset _ _).mpr⟩
    have hcard : Z.card ≤ d + d :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add (hd u) (hd v))
    calc
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := walkCount_meeting_internal_set_le G m hm 0 u v Z
      _ ≤ _ := by simpa [two_mul] using hcard
  | succ k ih =>
    let first := (Finset.univ : Finset (G.neighborSet u)).filter
      (fun w : G.neighborSet u => D.Adj u w.val)
    let lift (w : G.neighborSet u) (s : Finset (G.Walk w.val v)) :=
      s.image (SimpleGraph.Walk.cons w.property)
    let afterFirst := Finset.univ.biUnion (fun w : G.neighborSet u =>
      lift w (walksUsingEdge G D (k + 2) w v))
    let atFirst := first.biUnion (fun w => lift w (G.finsetWalkLength (k + 2) w v))
    have hsub : walksUsingEdge G D (k + 3) u v ⊆ afterFirst ∪ atFirst := by
      intro p hp
      obtain ⟨hlen, e, he, hD⟩ := (mem_walksUsingEdge G D).mp hp
      cases p with
      | nil => simp at hlen
      | @cons _ w _ h q =>
        have hq : q.length = k + 2 := by simp only [SimpleGraph.Walk.length_cons] at hlen; omega
        rcases List.mem_cons.mp he with rfl | he'
        · apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨⟨w, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hD⟩, ?_⟩
          exact Finset.mem_image.mpr ⟨q, SimpleGraph.mem_finsetWalkLength_iff.mpr hq, rfl⟩
        · apply Finset.mem_union_left
          refine Finset.mem_biUnion.mpr ⟨⟨w, h⟩, Finset.mem_univ _, ?_⟩
          exact Finset.mem_image.mpr ⟨q, (mem_walksUsingEdge G D).mpr ⟨hq, e, he', hD⟩, rfl⟩
    have hfirst : first.card ≤ d := by
      apply le_trans _ (hd u)
      change first.card ≤ (D.neighborFinset u).card
      apply Finset.card_le_card_of_injOn Subtype.val _ (fun _ _ _ _ h => Subtype.ext h)
      intro w hw
      exact (D.mem_neighborFinset u w.val).mpr (Finset.mem_filter.mp hw).2
    have hafter : afterFirst.card ≤ m * ((k + 2) * d * m ^ k) := by
      have h : afterFirst.card ≤ (Finset.univ : Finset (G.neighborSet u)).card *
          ((k + 2) * d * m ^ k) := by
        apply Finset.card_biUnion_le_card_mul
        intro w _
        exact Finset.card_image_le.trans (ih w.val)
      apply h.trans
      apply Nat.mul_le_mul_right
      simpa [G.card_neighborSet_eq_degree] using hm u
    have hat : atFirst.card ≤ d * m ^ (k + 1) := by
      have h : atFirst.card ≤ first.card * m ^ (k + 1) := by
        apply Finset.card_biUnion_le_card_mul
        intro w _
        exact Finset.card_image_le.trans (walkCount_le_pow G m hm (k + 1) w.val v)
      apply h.trans
      exact Nat.mul_le_mul_right _ hfirst
    calc
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add hafter hat
      _ = _ := by rw [pow_succ]; ring

/-- A repeated vertex other than a possible equality of the two prescribed
endpoints. Each occurrence is a position in the ordered vertex sequence. -/
def internalRepetition {u v : V} (p : G.Walk u v) : Prop :=
  ∃ i j : ℕ, i < j ∧ j ≤ p.length ∧ (0 < i ∨ j < p.length) ∧ p.getVert i = p.getVert j

noncomputable def walksWithRepetition (n : ℕ) (u v : V) : Finset (G.Walk u v) := by
  classical
  exact (G.finsetWalkLength n u v).filter (internalRepetition G)

private theorem mem_walksWithRepetition {n : ℕ} {u v : V} {p : G.Walk u v} :
    p ∈ walksWithRepetition G n u v ↔ p.length = n ∧ internalRepetition G p := by
  classical
  simp [walksWithRepetition, SimpleGraph.mem_finsetWalkLength_iff]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem repetition_cases {u v : V} (p : G.Walk u v) (k : ℕ)
    (hlen : p.length = k + 2) (hrep : internalRepetition G p) :
    (∃ i : Fin (k + 1), p.getVert (i.val + 1) ∈ ({u, v} : Finset V)) ∨
    ∃ i j : ℕ, 0 < i ∧ i < j ∧ j < p.length ∧ p.getVert i = p.getVert j := by
  obtain ⟨i, j, hij, hle, hor, heq⟩ := hrep
  by_cases hi : i = 0
  · subst i
    refine Or.inl ⟨⟨j - 1, by omega⟩, ?_⟩
    change p.getVert (j - 1 + 1) ∈ ({u, v} : Finset V)
    rw [show j - 1 + 1 = j by omega, ← heq]
    simp
  by_cases hj : j = p.length
  · subst j
    refine Or.inl ⟨⟨i - 1, by omega⟩, ?_⟩
    change p.getVert (i - 1 + 1) ∈ ({u, v} : Finset V)
    rw [show i - 1 + 1 = i by omega, heq]
    simp
  · exact Or.inr ⟨i, j, by omega, hij, by omega, heq⟩

/-- Lemma 3.4, repeated vertices. The constant in the manuscript's
`O_L(m^(L-2))` can be taken to be `L * (L-1)`. -/
theorem walkCount_with_repetition_le (m : ℕ) (hm : ∀ z, G.degree z ≤ m)
    (k : ℕ) (u v : V) :
    (walksWithRepetition G (k + 2) u v).card ≤ (k + 1) * (k + 2) * m ^ k := by
  classical
  have hend : ∀ (t : ℕ) (x : V), ((G.finsetWalkLength (t + 2) x v).filter
      (fun p => ∃ i : Fin (t + 1), p.getVert (i.val + 1) ∈ ({x, v} : Finset V))).card ≤
        (t + 1) * 2 * m ^ t := by
    intro t x
    apply (walkCount_meeting_internal_set_le G m hm t x v {x, v}).trans
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Finset.card_le_two))
  induction k generalizing u with
  | zero =>
    apply le_trans _ (hend 0 u)
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hlen, hrep⟩ := (mem_walksWithRepetition G).mp hp
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_finsetWalkLength_iff.mpr hlen, ?_⟩
    rcases repetition_cases G p 0 hlen hrep with h | ⟨i, j, hi, hij, hj, _⟩
    · exact h
    · omega
  | succ k ih =>
    let atEnd := (G.finsetWalkLength (k + 3) u v).filter
      (fun p => ∃ i : Fin (k + 2), p.getVert (i.val + 1) ∈ ({u, v} : Finset V))
    let tails := Finset.univ.biUnion (fun w : G.neighborSet u =>
      (walksWithRepetition G (k + 2) w v).image (SimpleGraph.Walk.cons w.property))
    have hsub : walksWithRepetition G (k + 3) u v ⊆ atEnd ∪ tails := by
      intro p hp
      obtain ⟨hlen, hrep⟩ := (mem_walksWithRepetition G).mp hp
      rcases repetition_cases G p (k + 1) hlen hrep with h | ⟨i, j, hi, hij, hj, heq⟩
      · exact Finset.mem_union_left _ <| Finset.mem_filter.mpr
          ⟨SimpleGraph.mem_finsetWalkLength_iff.mpr hlen, h⟩
      · cases p with
        | nil => simp at hlen
        | @cons _ w _ h q =>
          apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨⟨w, h⟩, Finset.mem_univ _, ?_⟩
          refine Finset.mem_image.mpr ⟨q, (mem_walksWithRepetition G).mpr ⟨?_, ?_⟩, rfl⟩
          · simp only [SimpleGraph.Walk.length_cons] at hlen
            omega
          · simp only [SimpleGraph.Walk.length_cons] at hj
            refine ⟨i - 1, j - 1, by omega, by omega, Or.inr (by omega), ?_⟩
            simpa only [q.getVert_cons h (by omega : i ≠ 0),
              q.getVert_cons h (by omega : j ≠ 0)] using heq
    have htails : tails.card ≤ m * ((k + 1) * (k + 2) * m ^ k) := by
      have h : tails.card ≤ (Finset.univ : Finset (G.neighborSet u)).card *
          ((k + 1) * (k + 2) * m ^ k) := by
        apply Finset.card_biUnion_le_card_mul
        intro w _
        exact Finset.card_image_le.trans (ih w.val)
      apply h.trans
      apply Nat.mul_le_mul_right
      simpa [G.card_neighborSet_eq_degree] using hm u
    calc
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add (hend (k + 1) u) htails
      _ = _ := by rw [pow_succ]; ring

end Overfull
