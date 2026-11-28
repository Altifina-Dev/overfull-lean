import Overfull.CriticalTwoEdgePresence

/-! Intersection patterns of two pairs of available colours. -/

namespace Overfull.CaoChen
open SimpleGraph Finset LeanPool.Vizing
open scoped Classical

theorem choose_spare_pairs {C : Type*} [DecidableEq C] (W T : Finset C)
    (manyW : 2≤W.card) (manyT : 2≤T.card) :
    (∃ p q r s, [p,q,r,s].Nodup ∧ p∈W ∧ q∈W ∧ r∈T ∧ s∈T) ∨
    (∃ p q r, [p,q,r].Nodup ∧ p∈W ∧ p∈T ∧ q∈W ∧ r∈T) ∨
    (∃ p q, p≠q ∧ p∈W ∧ p∈T ∧ q∈W ∧ q∈T) := by
  classical
  by_cases two : 1<(W∩T).card
  · obtain ⟨p,q,hp,hq,ne⟩ := one_lt_card_iff.mp two
    exact Or.inr (Or.inr ⟨p,q,ne,(mem_inter.mp hp).1,(mem_inter.mp hp).2,
      (mem_inter.mp hq).1,(mem_inter.mp hq).2⟩)
  obtain ⟨p,q,hp,hq,pq⟩ := one_lt_card_iff.mp (show 1<W.card by omega)
  obtain ⟨r,s,hr,hs,rs⟩ := one_lt_card_iff.mp (show 1<T.card by omega)
  by_cases shared : (W∩T).Nonempty
  · obtain ⟨i,hi⟩ := shared
    have other {A : Finset C} {a b : C} (ha : a∈A) (hb : b∈A) (ab : a≠b) :
        ∃ j, j∈A ∧ i≠j := by
      by_cases ia : i=a
      · exact ⟨b,hb,ia ▸ ab⟩
      · exact ⟨a,ha,ia⟩
    obtain ⟨j,jw,ij⟩ := other hp hq pq
    obtain ⟨l,lt',il⟩ := other hr hs rs
    have ne : j≠l := fun eq => two (one_lt_card_iff.mpr
      ⟨i,j,hi,mem_inter.mpr ⟨jw,eq ▸ lt'⟩,ij⟩)
    exact Or.inr (Or.inl ⟨i,j,l,by simp [ij,il,ne],(mem_inter.mp hi).1,
      (mem_inter.mp hi).2,jw,lt'⟩)
  · have apart {i j : C} (hi : i∈W) (hj : j∈T) : i≠j :=
      fun eq => shared ⟨i,mem_inter.mpr ⟨hi,eq ▸ hj⟩⟩
    exact Or.inl ⟨p,q,r,s,by simp [pq,rs,apart hp hr,apart hp hs,apart hq hr,apart hq hs],
      hp,hq,hr,hs⟩

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (c : PEC G (Fin D))

theorem hole_degree_sum {x y : V} (hole : Hole c x y) (nc : ¬G.lineGraph.Colorable D) :
    D+2≤G.degree x+G.degree y := by
  have px := missing_exact_at c hole
  have py := missing_exact_at c (hole.reverse c)
  have dis : Disjoint (missing c x) (missing c y) := Finset.disjoint_left.mpr (fun _ fx fy =>
    center_tip_disjoint hole nc (first_tip hole) ((mem_missing ..).mp fx) ((mem_missing ..).mp fy))
  have cap := (card_le_univ (missing c x ∪ missing c y)).trans_eq (Fintype.card_fin _)
  rw [card_union_of_disjoint dis] at cap
  omega

end Overfull.CaoChen
