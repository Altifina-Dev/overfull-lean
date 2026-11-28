import Overfull.ReserveTriangles
import Overfull.ReserveSizes

namespace Overfull.Reserve
open Finset
open scoped Classical

universe u

/-- A single reserve is a union of disjoint allowed triangles, has
sublinear degree, and supplies order p²m completions at every edge.
The constants are independent of the graph and of the list of tips. -/
theorem integral_reserve {b α : ℝ} (hb : 0<b) (hb' : b≤1) (ha : 0<α) (ha' : α≤1/4) :
    ∃ K : ℝ, 0<K ∧ ∃ m₀ : ℕ, 1≤m₀ ∧ ∀ m : ℕ, m₀≤m →
    ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (tips : Sym2 V → Finset V),
      (Fintype.card V:ℝ)≤4*m → (∀ v, (G.degree v:ℝ)≤2*m) →
      (∀ e ∈ G.edgeFinset, b*m≤(tips e).card) →
      (∀ e ∈ G.edgeFinset, ∀ z ∈ tips e, z∉e.toFinset ∧ sides Sym2.toFinset e z ⊆ G.edgeFinset) →
      let p := (m:ℝ)^(-α)
      ∃ (S : Finset (Sym2 V)) (tip : Sym2 V → V),
        let D := S.biUnion (triangleAt tip)
        D ⊆ G.edgeFinset ∧ (∀ e ∈ S, tip e ∈ tips e ∧ (triangleAt tip e).card=3) ∧
        (S : Set (Sym2 V)).PairwiseDisjoint (triangleAt tip) ∧
        (∀ v, ((atVertex D v).card:ℝ)≤K*p*m) ∧
        ∀ e ∈ G.edgeFinset, p^2*(b*m)/2 ≤
          (((tips e).filter (fun z => sides Sym2.toFinset e z ⊆ D)).card:ℝ) := by
  classical
  obtain ⟨K,kp,m₁,one,qlemma⟩ := initial_quota hb ha ha'
  obtain ⟨m₂,pick⟩ := RandomReserve.preliminary_reserve.{u} b α hb hb' ha.le ha'
  refine ⟨K,kp,max m₁ m₂,one.trans (le_max_left _ _),?_⟩
  intro m hm V _ _ G _ tips order degrees many legal p
  obtain ⟨S,sub,deg,rich⟩ := pick m ((le_max_right _ _).trans hm) V G tips order degrees many legal
  let r := ⌊4*p*m⌋₊
  have rp : (r:ℝ)≤4*p*m := Nat.floor_le (by dsimp [p]; positivity)
  have sr v : (atVertex S v).card≤r := Nat.le_floor (deg v)
  have edgeNum : (S.card:ℝ)≤4*m*(4*p*m) := by
    calc
      _ ≤ (Fintype.card V:ℝ)*r := by exact_mod_cast total_edges_le S r sr
      _ ≤ _ := mul_le_mul order rp (by positivity) (by positivity)
  obtain ⟨q,qp,room,bd⟩ := qlemma m ((le_max_left _ _).trans hm) _ _ edgeNum rp
  obtain ⟨tip,ok,apart,contains,host,bound⟩ := enlarge G S tips r q qp sub sr legal (by
    intro e he
    exact_mod_cast room.trans_le (many e (sub he)))
  refine ⟨S,tip,host,ok,apart,fun v => (by exact_mod_cast bound v : ((atVertex _ v).card:ℝ)≤((3*(r+q):ℕ):ℝ)).trans bd,?_⟩
  intro e he
  have inc : (tips e).filter (fun z => sides Sym2.toFinset e z ⊆ S) ⊆
      (tips e).filter (fun z => sides Sym2.toFinset e z ⊆ S.biUnion (triangleAt tip)) := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans contains⟩
  exact (rich e he).trans (by exact_mod_cast card_le_card inc)

end Overfull.Reserve
