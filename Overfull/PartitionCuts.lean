import Overfull.Expansion
import Overfull.Refinement

/-! Cut estimates for the symmetric refinement and the final deletion. -/

namespace Overfull.Partition

open Overfull.Refinement Overfull.Expansion

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def balanced (W : Finset V) (m a : ℝ) : Prop :=
  ∀ S ⊆ W, m/40 ≤ (S.card : ℝ) → m/40 ≤ ((W \ S).card : ℝ) →
    a ≤ between G S (W \ S)

theorem balanced_sdiff (W D : Finset V) {m r a : ℝ} (hm : 0 ≤ m)
    (degrees : ∀ v, (G.degree v : ℝ) ≤ m) (budget : (D.card : ℝ) ≤ r)
    (old : balanced G W m a) : balanced G (W \ D) m (a-r*m) := by
  intro S hS hs hsc
  let C := W \ S
  let B := (W \ D) \ S
  have sub : B ⊆ C := by intro v; simp [B, C]; tauto
  have removed : C \ B ⊆ D := by intro v; simp [C,B]; tauto
  have size : m/40 ≤ (C.card : ℝ) := hsc.trans (by exact_mod_cast Finset.card_le_card sub)
  have h := old S (hS.trans Finset.sdiff_subset) hs size
  change a ≤ between G S C at h
  rw [between_comm G S C] at h
  change a-r*m ≤ between G S B
  rw [between_comm G S B]
  have split : between G (C \ B) S + between G B S = between G C S := Finset.sum_sdiff sub
  have extra : between G (C \ B) S ≤ r*m := by
    calc
      _ ≤ ∑ _v ∈ C \ B, m := Finset.sum_le_sum fun v _ => by
        apply le_trans _ (degrees v)
        exact_mod_cast (show into G S v ≤ G.degree v by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_le_card fun y hy => (G.mem_neighborFinset v y).mpr (Finset.mem_filter.mp hy).2)
      _ = ((C \ B).card : ℝ)*m := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((show ((C \ B).card : ℝ) ≤ D.card by exact_mod_cast Finset.card_le_card removed).trans budget) hm
  linarith

def crossing (A B : Finset V) : Finset (V × V) :=
  (A ×ˢ B).filter fun p => G.Adj p.1 p.2

omit [Fintype V] in
theorem card_crossing (A B : Finset V) : ((crossing G A B).card : ℝ) = between G A B := by
  let star (x : V) := ({x} : Finset V) ×ˢ B.filter (G.Adj x)
  have partition : crossing G A B = A.biUnion star := by
    ext ⟨x,y⟩
    simp [crossing, star, and_assoc]
  have disj : (↑A : Set V).PairwiseDisjoint star := by
    intro i _ j _ hn
    apply Finset.disjoint_left.mpr
    rintro ⟨u,v⟩ ha hb
    have hi : u = i := Finset.mem_singleton.mp (Finset.mem_product.mp ha).1
    have hj : u = j := Finset.mem_singleton.mp (Finset.mem_product.mp hb).1
    exact hn (hi.symm.trans hj)
  rw [partition, Finset.card_biUnion disj, Nat.cast_sum]
  simp [star, between, into]

theorem split_budget (c : V → I) (i : I) (S : Finset V)
    (sub : ∀ x ∈ S, c x = i) :
    ((splitEdges G c (bit S)).card : ℝ) ≤ 2 * between G S ((Finset.univ.filter fun v => c v = i) \ S) := by
  let C := (Finset.univ.filter fun v => c v = i) \ S
  have incl : splitEdges G c (bit S) ⊆ crossing G S C ∪ crossing G C S := by
    rintro ⟨x,y⟩ h
    obtain ⟨keep, diff⟩ := Finset.mem_filter.mp h
    obtain ⟨adj, same⟩ := (Finset.mem_filter.mp keep).2
    by_cases hx : x ∈ S
    · have hy : y ∉ S := fun h => diff (by simp [bit,hx,h])
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, same.symm.trans (sub x hx)⟩,hy⟩⟩,adj⟩)
    · have hy : y ∈ S := by by_contra h; exact diff (by simp [bit,hx,h])
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,same.trans (sub y hy)⟩,hx⟩,hy⟩,adj⟩)
  have count := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
  have bound : ((splitEdges G c (bit S)).card : ℝ) ≤
      ((crossing G S C).card : ℝ) + ((crossing G C S).card : ℝ) := by exact_mod_cast count
  rw [card_crossing, card_crossing, between_comm G C S] at bound
  change _ ≤ 2 * between G S C
  linarith

end Overfull.Partition
