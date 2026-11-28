import Overfull.CriticalSelectedRows
import Overfull.CriticalLargeDegrees
import Overfull.CaoChenLow

/-! The part of Claim 3.1 which turns the switching obstruction of Lemma 8
into an actual first-round charge. All exceptional-set bounds are chosen
before the graph. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing CriticalDischarging
open scoped Classical

def BoundedIntersections : Prop :=
  ∀ e : ℝ, 0<e → e<1 → ∃ h t N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], N≤G.maxDegree → Critical G →
    ∀ x y (c : PEC G (Fin G.maxDegree)), Hole c y x →
    e*G.maxDegree≤G.degree x → (G.degree x:ℝ)<(1-e)*G.maxDegree →
    let q := (1-e)*G.maxDegree
    ∀ z⊆selectedRows c q x y, h<z.card → ∀ u : Finset (Fin G.maxDegree), u.card=t →
      ¬∀ i∈z, u⊆badColours c q i

theorem large_charge_of_intersections (bound : BoundedIntersections)
    {e : ℝ} (ep : 0<e) (e1 : e<1) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N≤G.maxDegree → Critical G → ∀ x, e*G.maxDegree≤G.degree x →
      (G.degree x:ℝ)<(1-e)*G.maxDegree →
      (1-e)*(G.maxDegree:ℝ)≤firstCharge G ((1-e)*G.maxDegree) x := by
  obtain ⟨h,t,N,inc⟩ := bound e ep e1
  let r := e^3/4
  obtain ⟨M,K,exception⟩ := sparse_bad_rows (r:=r) (by dsimp [r]; positivity) h t
  obtain ⟨T,ht⟩ := exists_nat_gt (2*(1/e+K)/e^2)
  refine ⟨max (max N M) T,?_⟩
  intro V _ _ G _ large crit x dx low
  classical
  let D := G.maxDegree
  let q := (1-e)*D
  let cost (v : V) : ℝ := (D:ℝ) - G.degree v + (lowerNeighbors G q v).card
  have good (z : V) {a : ℝ} (cb : cost z≤a*D) :
      (1-a)*D ≤ G.degree z ∧ ((lowerNeighbors G q z).card:ℝ) ≤ a*D := by
    have deg : (G.degree z:ℝ)≤D := by exact_mod_cast G.degree_le_maxDegree z
    dsimp only [cost] at cb
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (lowerNeighbors G q z).card]
  by_cases tiny : ∀ y∈G.neighborFinset x, cost y≤e^2*D
  · exact all_neighbors_supply G ep e1.le x dx low (fun z hz => good z (tiny z hz))
  push Not at tiny
  obtain ⟨y,hy,big⟩ := tiny
  obtain ⟨c,hole⟩ := exists_hole G crit ((G.mem_neighborFinset ..).mp hy).symm
  let S := selectedRows c q x y
  let R := S.filter fun i => ¬r*D≤((badColours c q i).card:ℝ)
  have neig : R⊆G.neighborFinset x := (filter_subset ..).trans (filter_subset ..)
  have few := exception G c q S (by omega) (inc V G (by omega) crit x y c hole dx low)
  have parts := card_filter_add_card_filter_not (s:=S) (fun i => r*D≤((badColours c q i).card:ℝ))
  change (S.filter (fun i => r*D≤((badColours c q i).card:ℝ))).card ≤ K at few
  change (S.filter (fun i => r*D≤((badColours c q i).card:ℝ))).card+R.card=S.card at parts
  have leftover : (S.card:ℝ) ≤ R.card+K := by
    have split : S.card ≤ R.card+K := by omega
    exact_mod_cast split
  have cardY := bad_card_at_hole c hole low
  have eq : ((badColours c q y).card:ℝ) = cost y := by
    have h' : ((badColours c q y).card:ℝ)+G.degree y = D+(lowerNeighbors G q y).card := by exact_mod_cast cardY
    dsimp only [cost]
    linarith
  have size := rows_lower c hole (no_coloring G crit) le_rfl ep
  change ((badColours c q y).card:ℝ)-1/e ≤ S.card at size
  rw [eq] at size
  have cut := (div_lt_iff₀ (sq_pos_of_pos ep)).mp (ht.trans_le (by
    exact_mod_cast (show T ≤ G.maxDegree by omega) : (T:ℝ)≤D))
  have enough : e^2*D/2≤R.card := by nlinarith
  apply many_neighbors_supply G ep e1.le x low R neig enough
  intro z hz
  obtain ⟨hs,sm⟩ := mem_filter.mp hz
  have zx : z≠x := ((G.mem_neighborFinset ..).mp (mem_filter.mp hs).1).ne.symm
  have zy : z≠y := by
    rintro rfl
    obtain ⟨b,_,hb⟩ := (mem_filter.mp hs).2
    rw [c.col_symm x z,hole.2.1] at hb
    contradiction
  have native := bad_colours_card c hole zy zx q
  have nh : ((badColours c q z).card:ℝ)+G.degree z = D+(lowerNeighbors G q z).card := by exact_mod_cast native
  have cg : cost z ≤ r*D := by dsimp only [cost]; linarith [lt_of_not_ge sm]
  have gz := good z cg
  exact ⟨gz.1,by convert gz.2 using 1; dsimp only [r]; ring⟩

end Overfull.CaoChen
