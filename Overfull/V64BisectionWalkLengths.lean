import Overfull.PaletteShape
import Overfull.ExpansionWalks

/-! From the odd-length walk hypothesis in the ordinary and bipartite
settings to both lengths needed for alternating degree corrections. -/

namespace Overfull.V64.Marking

open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

def properShores : CoreShape V → Prop
  | .ordinary => True
  | .bipartite A B => A.Nonempty ∧ B.Nonempty

def correctionEndpoints (s : CoreShape V) (odd : Bool) (x y : V) : Prop :=
  match s with
  | .ordinary => True
  | .bipartite A B => if odd then (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)
    else (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)

theorem walkCount_symm (D : SimpleGraph V) [DecidableRel D.Adj] (n : ℕ) (u v : V) :
    (D.finsetWalkLength n u v).card = (D.finsetWalkLength n v u).card := by
  rw [← D.card_set_walk_length_eq, ← D.card_set_walk_length_eq]
  apply Fintype.card_congr
  exact { toFun := fun p => ⟨p.val.reverse, p.val.length_reverse.trans p.property⟩
          invFun := fun p => ⟨p.val.reverse, p.val.length_reverse.trans p.property⟩
          left_inv := fun p => Subtype.ext p.val.reverse_reverse
          right_inv := fun p => Subtype.ext p.val.reverse_reverse }

theorem both_walk_lengths (D : SimpleGraph V) [DecidableRel D.Adj] (s : CoreShape V)
    (fits : s.fits D) (shores : properShores s) (k : ℕ) (a : ℝ) (pos : 0 < a) (hm : 0 < s.size)
    (many : ∀ u v, s.admissible u v →
      a*(s.size:ℝ)^(k+1) ≤ (D.finsetWalkLength (k+2) u v).card) :
    (∀ u v, correctionEndpoints s true u v →
      a*(s.size:ℝ)^(k+1) ≤ (D.finsetWalkLength (k+2) u v).card) ∧
    ∀ u v, correctionEndpoints s false u v →
      a^2*(s.size:ℝ)^(k+2) ≤ (D.finsetWalkLength (k+3) u v).card := by
  have odd (u v : V) (h : correctionEndpoints s true u v) :
      a*(s.size:ℝ)^(k+1) ≤ (D.finsetWalkLength (k+2) u v).card := by
    cases s with
    | ordinary => exact many u v trivial
    | bipartite A B =>
      rcases h with huv | hvu
      · exact many u v huv
      · rw [walkCount_symm D _ u v]
        exact many v u ⟨hvu.2, hvu.1⟩
  have terminal (u : V) : ∃ v, correctionEndpoints s true u v := by
    cases s with
    | ordinary => exact ⟨u, trivial⟩
    | bipartite A B =>
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := shores
      rcases mem_union.mp (fits.2.1 ▸ mem_univ u) with ha | hb
      · exact ⟨y, Or.inl ⟨ha, hy⟩⟩
      · exact ⟨x, Or.inr ⟨hb, hx⟩⟩
  have degrees := Overfull.degree_ge_of_many_walks D s.size hm
    (Overfull.PaletteShape.max_degree D s fits) k a (fun u => (terminal u).imp (fun _ h => odd u _ h))
  refine ⟨odd, fun x y xy => ?_⟩
  have neighbor (w : V) (hw : w ∈ D.neighborFinset x) : correctionEndpoints s true w y := by
    cases s with
    | ordinary => trivial
    | bipartite A B =>
      obtain ⟨dis, _, cross⟩ := fits
      rcases cross x w ((D.mem_neighborFinset x w).mp hw) with ⟨hx, hw⟩ | ⟨hx, hw⟩
      · rcases xy with ⟨_, hy⟩ | ⟨hb, _⟩
        · exact Or.inr ⟨hw, hy⟩
        · exact (Finset.disjoint_left.mp dis hx hb).elim
      · rcases xy with ⟨ha, _⟩ | ⟨_, hy⟩
        · exact (Finset.disjoint_left.mp dis ha hx).elim
        · exact Or.inl ⟨hw, hy⟩
  rw [Overfull.Expansion.walk_count_rec, Nat.cast_sum]
  calc
    _ = (a*(s.size:ℝ))*(a*(s.size:ℝ)^(k+1)) := by ring
    _ ≤ (D.degree x:ℝ)*(a*(s.size:ℝ)^(k+1)) :=
      mul_le_mul_of_nonneg_right (degrees x) (by positivity)
    _ = ∑ _w ∈ D.neighborFinset x, a*(s.size:ℝ)^(k+1) := by simp
    _ ≤ _ := sum_le_sum (fun w hw => odd w y (neighbor w hw))

end Overfull.V64.Marking
