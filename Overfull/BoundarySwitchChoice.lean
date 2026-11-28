import Overfull.BoundaryRecords

/-! Counting the two successful centres used to prepare a local switch
in §4.2, Step 1. -/

namespace Overfull.BoundarySwitchChoice

open Finset
open scoped Classical

variable {U H L : Type*} [DecidableEq U] [DecidableEq H] [Fintype L] [DecidableEq L]

omit [DecidableEq H] in
/-- The same ordered pair of helper colours works at two centres with
identical other endpoint labels. Neither chosen centre lies on either of the
other centre's two alternating paths. Each of those paths contains at most
two exceptional vertices. -/
theorem select_centres (hubs : Finset U) (helpers : Finset H) (success : U → H → Prop)
    (labels : H → U → L×L) (left right : H → U → Finset U)
    (room : 3*(Fintype.card L)^2*helpers.card <
      ∑ u ∈ hubs, (helpers.filter (fun h => success u h)).card)
    (paths : ∀ h ∈ helpers, ∀ u ∈ hubs, success u h →
      u∈left h u ∧ u∈right h u ∧ (left h u).card≤2 ∧ (right h u).card≤2) :
    ∃ h ∈ helpers, ∃ u ∈ hubs, ∃ v ∈ hubs, success u h ∧ success v h ∧ labels h u=labels h v ∧
      u≠v ∧ v∉left h u ∧ v∉right h u := by
  classical
  let wins (h : H) := hubs.filter (fun u => success u h)
  have count : ∑ u ∈ hubs, (helpers.filter (fun h => success u h)).card =
      ∑ h ∈ helpers, (wins h).card := by
    simp only [wins,card_filter]
    rw [sum_comm]
  rw [count] at room
  obtain ⟨h,hh,large⟩ : ∃ h∈helpers, 3*(Fintype.card L)^2 < (wins h).card := by
    by_contra! low
    have upper := sum_le_sum (s := helpers) low
    simp only [sum_const,nsmul_eq_mul] at upper
    change ∑ h∈helpers, (wins h).card ≤ helpers.card*(3*(Fintype.card L)^2) at upper
    rw [mul_comm (helpers.card)] at upper
    omega
  let A := wins h
  let bucket (l : L×L) := A.filter (fun u => labels h u=l)
  have countB : (∑ l, (bucket l).card)=A.card := by
    have eq := sum_fiberwise A (labels h) (fun _ => (1:ℕ))
    simpa [bucket] using eq
  obtain ⟨l,live⟩ : ∃ l, 3<(bucket l).card := by
    by_contra! low
    have upper := sum_le_sum (s := (univ : Finset (L×L))) (fun l _ => low l)
    simp only [countB,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod] at upper
    change A.card ≤ (Fintype.card L * Fintype.card L) * 3 at upper
    change 3*(Fintype.card L)^2 < A.card at large
    rw [pow_two,mul_comm 3] at large
    omega
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0<(bucket l).card)
  obtain ⟨uh,good⟩ := mem_filter.mp (mem_filter.mp hu).1
  obtain ⟨ul,ur,sl,sr⟩ := paths h hh u uh good
  have pos : 0<((left h u)∩(right h u)).card := card_pos.mpr ⟨u,mem_inter.mpr ⟨ul,ur⟩⟩
  have union := card_union_add_card_inter (left h u) (right h u)
  obtain ⟨v,hv,free⟩ : ∃ v∈bucket l, v∉left h u ∪ right h u := by
    by_contra! all
    have smaller := card_le_card all
    omega
  obtain ⟨vh,good'⟩ := mem_filter.mp (mem_filter.mp hv).1
  obtain ⟨avoidL,avoidR⟩ := not_or.mp (mt mem_union.mpr free)
  exact ⟨h,hh,u,uh,v,vh,good,good',(mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm,
    fun eq => avoidL (eq ▸ ul),avoidL,avoidR⟩

end Overfull.BoundarySwitchChoice
