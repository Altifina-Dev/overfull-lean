import Overfull.V69QuotientColorPaint
import Overfull.V69QuotientColorErasures

/-! Every nonerased tentative assignment contributes one copy of its
pair, independently of other tentative assignments in the same round. -/

namespace Overfull.V69.QuotientColor

open Finset Cover Intervals

variable {n s : ℕ}

theorem init_match (L : Runs (Row n)) (μ : Pair n → ℕ) (U : Finset (Fin n)) (r : ℕ)
    (pos : Fin n → Fin s) (inj : Set.InjOn pos U) (cap : ∀ a ∈ U, ∀ b ∈ U, μ s(a,b) ≤ r)
    (fits : s*r ≤ width L) {i : ℕ} (hi : i < width L) (old : matching (atColor L i)) :
    matching (atColor (initial L r pos (innerWeights μ U)) i) := by
  let ν := innerWeights μ U
  have E := initial_at L r pos ν (inner_le μ U cap) fits hi
  intro p hp q hq v vp vq
  rcases (E p).mp hp with h|h <;> rcases (E q).mp hq with k|k
  · exact old p h q k v vp vq
  · exact ((free_iff ..).mp k.2 p h v vq vp).elim
  · exact ((free_iff ..).mp h.2 q k v vp vq).elim
  · exact assigned_matching μ U r pos inj cap i p (mem_filter.mpr ⟨mem_univ _,h.1⟩) q
      (mem_filter.mpr ⟨mem_univ _,k.1⟩) v vp vq

theorem init_copies (L : Runs (Row n)) (r : ℕ) (pos : Fin n → Fin s) (ν : Pair n → ℕ)
    (cap : ∀ p, ν p ≤ r) (fits : s*r ≤ width L) (p : Pair n) :
    copies p (initial L r pos ν)+lost L r pos ν p = copies p L+ν p := by
  let X := assigned r pos ν p
  let hit (R : Runs (Row n)) (i : ℕ) := if p ∈ atColor R i then 1 else 0
  let gone (i : ℕ) := if free p (atColor L i) then 0 else 1
  let P := initial L r pos ν
  let D := width L
  have w : width P = D := (initial_size ..).1
  have counted (R : Runs (Row n)) : copies p R = ∑ i ∈ range (width R), hit R i := mass_as_sum _ _
  have sub : X ⊆ range D := by
    intro i hi
    exact mem_range.mpr ((mem_Ico.mp hi).2.trans_le ((assigned_bounds r pos ν p (cap p)).trans fits))
  have filter : (range D).filter (fun i => i ∈ X) = X := filter_mem_eq_inter.trans (inter_eq_right.mpr sub)
  have losses : lost L r pos ν p = ∑ i ∈ range D, if i ∈ X then gone i else 0 := by
    rw [←sum_filter,filter]
    rfl
  have size : (∑ i ∈ range D, if i ∈ X then 1 else 0) = ν p := by
    rw [←sum_filter,filter]
    simp [X,assigned]
  have at_i (i : ℕ) (hi : i ∈ range D) :
      hit P i+(if i ∈ X then gone i else 0) = hit L i+(if i ∈ X then 1 else 0) := by
    have entry := initial_at L r pos ν cap fits (mem_range.mp hi) p
    have safe := @absent_when_free n p (atColor L i)
    unfold hit gone
    change p ∈ atColor P i ↔ p ∈ atColor L i ∨ i ∈ X ∧ free p (atColor L i) at entry
    by_cases active : i ∈ X <;> cases f : free p (atColor L i) <;> by_cases orig : p ∈ atColor L i <;>
      simp_all
  rw [counted P,w,counted L,losses,←size,←sum_add_distrib,←sum_add_distrib]
  exact sum_congr rfl at_i

end Overfull.V69.QuotientColor
