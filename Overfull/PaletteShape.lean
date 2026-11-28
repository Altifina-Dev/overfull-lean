import Overfull.Completion
import Overfull.PaletteHostBounds

/-! Uniform order, degree and list estimates at the beginning of the
proof of Theorem 2.3. The smaller bipartite shore can have arbitrary size
subject to the manuscript's column hypotheses. -/
namespace Overfull.PaletteShape
open Finset SimpleGraph CoreShape
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {d : ℕ} (P : V → Finset (Fin d))

omit [DecidableRel G.Adj] in
theorem shore_orders (s : CoreShape V) (h : s.fits G) :
    s.size≤Fintype.card V ∧ Fintype.card V≤2*s.size := by
  cases s with
  | ordinary => change Fintype.card V≤Fintype.card V ∧ Fintype.card V≤2*Fintype.card V; omega
  | bipartite A B =>
    obtain ⟨dis,all,_⟩ := h
    change max A.card B.card≤_ ∧ _≤2*max A.card B.card
    have sum : Fintype.card V=A.card+B.card := by rw [←card_univ,←all,card_union_of_disjoint dis]
    exact ⟨max_le (card_le_univ _) (card_le_univ _),by rw [sum]; omega⟩

theorem max_degree (s : CoreShape V) (h : s.fits G) (v : V) : G.degree v≤s.size := by
  rw [←G.card_neighborFinset_eq_degree]
  cases s with
  | ordinary => exact card_le_univ _
  | bipartite A B =>
    obtain ⟨dis,all,across⟩ := h
    have sides (w : V) : w∈A ∨ w∈B := mem_union.mp (all ▸ mem_univ _)
    rcases sides v with va|vb
    · apply le_trans (card_le_card (t:=B) ?_) (le_max_right _ _)
      intro w hw
      rcases across _ _ ((G.mem_neighborFinset _ _).mp hw) with ⟨_,wb⟩|⟨vb,_⟩
      · exact wb
      · exact (Finset.disjoint_left.mp dis va vb).elim
    · apply le_trans (card_le_card (t:=A) ?_) (le_max_left _ _)
      intro w hw
      rcases across _ _ ((G.mem_neighborFinset _ _).mp hw) with ⟨va,_⟩|⟨_,wa⟩
      · exact (Finset.disjoint_left.mp dis va vb).elim
      · exact wa

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem nonempty_shores {η : ℝ} (A B : Finset V) (large : 0<max A.card B.card)
    (holes : (CoreShape.bipartite A B).columnConditions P η) (small : η<1) (dpos : 0<d) :
    A.Nonempty ∧ B.Nonempty := by
  let c : Fin d := ⟨0,dpos⟩
  obtain ⟨eq,la,lb⟩ := holes c
  change _≤η*(max A.card B.card:ℕ) at la lb
  constructor
  · by_contra h
    have e : A=∅ := not_nonempty_iff_eq_empty.mp h
    subst A
    rw [show requests P ∅ c=0 by simp [requests]] at eq
    simp [←eq] at lb
    simp at large
    nlinarith [mul_lt_mul_of_pos_right small (by exact_mod_cast card_pos.mpr large : (0:ℝ)<B.card)]
  · by_contra h
    have e : B=∅ := not_nonempty_iff_eq_empty.mp h
    subst B
    rw [show requests P ∅ c=0 by simp [requests]] at eq
    simp [eq] at la
    simp at large
    nlinarith [mul_lt_mul_of_pos_right small (by exact_mod_cast card_pos.mpr large : (0:ℝ)<A.card)]

private theorem reverse_count (k : ℕ) (v w : V) :
    (G.finsetWalkLength k v w).card=(G.finsetWalkLength k w v).card := by
  rw [←G.card_set_walk_length_eq,←G.card_set_walk_length_eq]
  apply Fintype.card_congr
  exact {toFun := fun p => ⟨p.val.reverse,p.val.length_reverse.trans p.property⟩
         invFun := fun p => ⟨p.val.reverse,p.val.length_reverse.trans p.property⟩
         left_inv := fun p => Subtype.ext p.val.reverse_reverse
         right_inv := fun p => Subtype.ext p.val.reverse_reverse}

theorem limits {b η : ℝ} {L m₀ : ℕ} (s : CoreShape V)
    (H : CompletionHypotheses b η L m₀ d G s P) (ηlt : η<1)
    (long : 2≤L) (large : 0<s.size) :
    (∀ v, b*s.size≤G.degree v) ∧ b*s.size≤d ∧ d≤2*s.size := by
  have endpoints : ∀ u, ∃ v, b*(s.size:ℝ)^(L-1)≤((G.finsetWalkLength L u v).card:ℝ) := by
    cases s with
    | ordinary => intro u; exact ⟨u,H.walks u u trivial⟩
    | bipartite A B =>
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := nonempty_shores P A B large H.columns ηlt H.positive
      intro u
      have inPart : u∈A∪B := H.shape.2.1 ▸ mem_univ _
      rcases mem_union.mp inPart with hu|hu
      · exact ⟨b,H.walks u b ⟨hu,hb⟩⟩
      · exact ⟨a,(H.walks a u ⟨ha,hu⟩).trans_eq (by rw [reverse_count])⟩
  have de (v : V) : b*s.size≤(G.degree v:ℝ) := by
    apply degree_ge_of_many_walks G s.size large (max_degree G s H.shape) (L-2) b _ v
    simpa only [show L-2+2=L by omega,show L-2+1=L-1 by omega] using endpoints
  have NV := large.trans_le (shore_orders G s H.shape).1
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp NV
  have up := card_le_univ (P v)
  rw [Fintype.card_fin] at up
  have miss := H.rowMissing v
  rw [Nat.cast_sub up] at miss
  have small := (mul_le_mul_of_nonneg_right ηlt.le (s.size.cast_nonneg (α:=ℝ)))
  have deg := max_degree G s H.shape v
  rw [←H.rowSize v] at deg
  refine ⟨de,(de v).trans (by rw [←H.rowSize]; exact_mod_cast up),?_⟩
  exact_mod_cast (show (d:ℝ)≤2*(s.size:ℝ) by
    have deg' : ((P v).card:ℝ)≤s.size := by exact_mod_cast deg
    linarith)

end Overfull.PaletteShape
