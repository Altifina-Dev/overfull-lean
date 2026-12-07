import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-! The matching lemma in the completion of the proof of Theorem 4.1
(Section 4, "Completing the boundary coloring"). A bipartite graph whose two
parts have the same size `g` and whose minimum degree is greater than `g/2`
has a perfect matching. The manuscript proves this from Hall's theorem when
it pairs the two families of circuits with one auxiliary edge, and uses "the
same Hall argument" when it restores a large link. Hall's theorem itself is
taken from Mathlib. -/

namespace Overfull.V64

open Finset
open scoped Classical

/-- The matching lemma of the completion step (TeX lines 2603–2609): "The
minimum degree of `Q₁` is greater than `g/2`. For a nonempty set `X` in one
part of `Q₁`, if `|X| ≤ g/2`, then `|N(X)| > g/2 ≥ |X|`; if `|X| > g/2`, every
vertex in the other part of `Q₁` has a neighbor in `X`, since it has more than
`g/2` neighbors and fewer than `g/2` vertices lie outside `X`. Thus Hall's
theorem pairs the two families".

The two parts are the types `A` and `B`, both of size `g`, and `adj` is the
adjacency between them. Minimum degree greater than `g/2` is written
`g < 2 * degree`. The conclusion is a perfect matching, given as a bijection
whose pairs are adjacent. -/
theorem perfect_matching_of_minDegree {A B : Type*} [Fintype A] [Fintype B]
    (adj : A → B → Prop) (g : ℕ) (cardA : Fintype.card A = g) (cardB : Fintype.card B = g)
    (degA : ∀ a, g < 2 * (univ.filter fun b => adj a b).card)
    (degB : ∀ b, g < 2 * (univ.filter fun a => adj a b).card) :
    ∃ f : A ≃ B, ∀ a, adj a (f a) := by
  obtain ⟨nbr,hnbr⟩ : ∃ nbr : A → Finset B, nbr = fun a => univ.filter fun b => adj a b :=
    ⟨_,rfl⟩
  have memNbr (a : A) (b : B) : b ∈ nbr a ↔ adj a b := by
    rw [hnbr]
    simp only [mem_filter,mem_univ,true_and]
  have cardNbr (a : A) : (nbr a).card = (univ.filter fun b => adj a b).card := by
    rw [hnbr]
  have hall : ∀ X : Finset A, X.card ≤ (X.biUnion nbr).card := by
    intro X
    by_cases empty : X = ∅
    · rw [empty,card_empty]
      exact Nat.zero_le _
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr empty
    by_cases small : 2 * X.card ≤ g
    · -- `|N(X)| > g/2 ≥ |X|`
      have sub : nbr a ⊆ X.biUnion nbr := subset_biUnion_of_mem nbr ha
      have size := card_le_card sub
      have deg := degA a
      rw [← cardNbr a] at deg
      omega
    · -- every vertex of the other part has a neighbor in `X`
      have all : X.biUnion nbr = univ := by
        apply eq_univ_of_forall
        intro b
        by_contra absent
        have sub : (univ.filter fun a' => adj a' b) ⊆ univ \ X := by
          intro a' ha'
          rw [mem_sdiff]
          refine ⟨mem_univ _,fun inX => absent (mem_biUnion.mpr ⟨a',inX,?_⟩)⟩
          exact (memNbr a' b).mpr (mem_filter.mp ha').2
        have size := card_le_card sub
        rw [card_sdiff_of_subset (subset_univ X),card_univ,cardA] at size
        have deg := degB b
        omega
      rw [all,card_univ,cardB,← cardA]
      exact card_le_univ X
  obtain ⟨f,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hall
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,cardA.trans cardB.symm⟩
  exact ⟨Equiv.ofBijective f bij,fun a => (memNbr a (f a)).mp (mem a)⟩

end Overfull.V64
