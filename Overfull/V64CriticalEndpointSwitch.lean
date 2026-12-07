import Overfull.V64CriticalDeletionClasses
import Overfull.V64CriticalAlternating

/-! The exceptional color in a feasible critical deletion can be made
near-perfect when it is the only missing color at one end. Switch outside
the alternating component containing the deleted edge's two ends. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E) (e : E)
local notation "F" => (Finset.erase (Finset.univ : Finset E) e)
local notation "J" => G.onEdges F

theorem no_common_missing {d : ℕ} (bad : ¬ G.Colorable d) {x y : V} (ends : G.Joins x y e)
    {c : F → Fin d} (hc : (J).Proper c) (i : Fin d)
    (hx : x ∈ G.uncoveredBy (deletionClass e c i)) (hy : y ∈ G.uncoveredBy (deletionClass e c i)) : False := by
  rcases ends with h | h
  · exact G.disjoint_missing_at_ends e hc bad i (congrArg Prod.fst h ▸ hx) (congrArg Prod.snd h ▸ hy)
  · exact G.disjoint_missing_at_ends e hc bad i (congrArg Prod.fst h ▸ hy) (congrArg Prod.snd h ▸ hx)

theorem switch_near_perfect {d : ℕ} (bad : ¬ G.Colorable d) {x y : V} (xy : x ≠ y)
    (ends : G.Joins x y e) {c : F → Fin d} (hc : (J).Proper c) {a b g : Fin d}
    (ab : a ≠ b) (ga : g ≠ a) (gb : g ≠ b)
    (ma : G.uncoveredBy (deletionClass e c a) = {y})
    (mb : x ∈ G.uncoveredBy (deletionClass e c b))
    (mg : G.uncoveredBy (deletionClass e c g) = {y}) :
    ∃ c' : F → Fin d, (J).Proper c' ∧ G.uncoveredBy (deletionClass e c' b) = {x} ∧
      G.uncoveredBy (deletionClass e c' g) = {y} := by
  let K := (J).onEdges (alternatingEdges c a b)
  let C := K.bundleSupport.connectedComponentMk x
  let U := C.supp.toFinset
  let c' := (J).switchedOutside c a b U
  have closed := (J).alternating_component_closed c a b C
  have proper := (J).switchedOutside_proper hc a b U closed
  have xu : x ∈ U := Set.mem_toFinset.mpr rfl
  have before (i : Fin d) (v : V) := G.absent_deletionClass e c i v
  have after (i : Fin d) (v : V) := G.absent_deletionClass e c' i v
  have inside (i : Fin d) (v : V) (hv : v ∈ U) :
      v ∈ G.uncoveredBy (deletionClass e c' i) ↔ v ∈ G.uncoveredBy (deletionClass e c i) := by
    rw [after,before]
    apply not_congr
    apply exists_congr
    intro f
    apply and_congr_right
    intro inc
    have eq := (J).switchedOutside_at c a b U closed inc
    simpa only [hv,ite_true,c'] using congrArg (· = i) eq |>.to_iff
  have outside (i : Fin d) (v : V) (hv : v ∉ U) :
      v ∈ G.uncoveredBy (deletionClass e c' i) ↔ v ∈ G.uncoveredBy (deletionClass e c (Equiv.swap a b i)) := by
    rw [after,before]
    apply not_congr
    apply exists_congr
    intro f
    apply and_congr_right
    intro inc
    dsimp only [c']
    rw [(J).switchedOutside_at c a b U closed inc,ite_eq_right hv]
    simp only [Equiv.swap_apply_def]
    split_ifs <;> grind
  have yu : y ∈ U := by
    by_contra no
    apply G.no_common_missing e bad ends proper b ((inside b x xu).mpr mb)
    rw [outside b y no,Equiv.swap_apply_right,ma]
    exact mem_singleton_self _
  have yb : y ∉ G.uncoveredBy (deletionClass e c b) := fun h =>
    G.no_common_missing e bad ends hc b mb h
  have cap (v : V) : K.degree v ≤ 2 := by
    rw [(J).degree_alternatingEdges hc ab]
    split_ifs <;> omega
  have terminal (v : V) {i : Fin d} (which : i = a ∨ i = b)
      (miss : v ∈ G.uncoveredBy (deletionClass e c i)) : 1 ≤ 2-K.degree v := by
    rw [(J).degree_alternatingEdges hc ab]
    have no := (before i v).mp miss
    rcases which with rfl | rfl <;> split_ifs <;> first | contradiction | omega
  have alone (v : V) (hv : v ∈ U) (hole : v ∈ G.uncoveredBy (deletionClass e c b)) : v = x := by
    by_contra vx
    have vy : v ≠ y := fun eq => yb (eq ▸ hole)
    have sub : ({x,y,v} : Finset V) ⊆ U := insert_subset xu (insert_subset yu (singleton_subset_iff.mpr hv))
    have bound := K.component_at_most_two_ends cap C
    change ∑ w ∈ U, (2-K.degree w) ≤ 2 at bound
    have small := (sum_le_sum_of_subset_of_nonneg (f := fun w => 2-K.degree w) sub
      (fun _ _ _ => Nat.zero_le _)).trans bound
    have xnot : x ∉ ({y,v} : Finset V) := by
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨xy,Ne.symm vx⟩
    have ynot : y ∉ ({v} : Finset V) := fun h => vy (mem_singleton.mp h).symm
    rw [sum_insert xnot,sum_insert ynot,sum_singleton] at small
    have tx := terminal x (Or.inr rfl) mb
    have ty := terminal y (Or.inl rfl) (ma ▸ mem_singleton_self y)
    have tv := terminal v (Or.inr rfl) hole
    omega
  refine ⟨c',proper,?_,?_⟩
  · ext v
    rw [mem_singleton]
    by_cases hv : v ∈ U
    · rw [inside b v hv]
      exact ⟨alone v hv,fun eq => eq ▸ mb⟩
    · rw [outside b v hv,Equiv.swap_apply_right,ma,mem_singleton]
      exact ⟨fun eq => (hv (eq ▸ yu)).elim,fun eq => (hv (eq ▸ xu)).elim⟩
  · ext v
    by_cases hv : v ∈ U
    · rw [inside g v hv,mg]
    · rw [outside g v hv,Equiv.swap_apply_of_ne_of_ne ga gb,mg]

end Overfull.V64.Multigraph
