import Overfull.CriticalMiddleRows
import Overfull.CriticalRowIdentity

namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing CriticalDischarging
open scoped Classical

/-- The two incidence conclusions of Corollary 15 in the first paper.
The colour of xz is omitted from the set at z. -/
def RowDisjointness : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (_hc : Critical G) (e : ℝ), 0<e → e<1 →
    ∀ x y (c : PEC G (Fin G.maxDegree)), Hole c y x → (G.degree x:ℝ)≤e*G.maxDegree →
    (G.degree x:ℝ)<(1-e)*G.maxDegree →
    let q := (1-e)*G.maxDegree
    let S := selectedRows c q x y
    (∀ z∈S, otherBad c q x z ⊆ (badColours c q y ∪ missing c x)ᶜ) ∧
    (S : Set V).PairwiseDisjoint (otherBad c q x)

theorem middle_charge_of_rows
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : Critical G) {e : ℝ} (ep : 0<e) (x : V) (d1 : 1<G.degree x)
    (small : (G.degree x:ℝ)≤e*G.maxDegree) (low : (G.degree x:ℝ)<(1-e)*G.maxDegree)
    (cutoff : 1≤e^3*G.degree x)
    (dis : ∀ y (c : PEC G (Fin G.maxDegree)), Hole c y x →
      let q := (1-e)*G.maxDegree
      let S := selectedRows c q x y
      (∀ z∈S, otherBad c q x z ⊆ (badColours c q y ∪ missing c x)ᶜ) ∧
      (S : Set V).PairwiseDisjoint (otherBad c q x)) :
    (1-e)*(G.maxDegree:ℝ) ≤ firstCharge G ((1-e)*G.maxDegree) x := by
  classical
  let D := G.maxDegree
  let q := (1-e)*D
  let K (v : V) := D-G.degree v+(lowerNeighbors G q v).card
  have nb : (G.neighborFinset x).Nonempty := card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; omega)
  obtain ⟨y,yn,maximal⟩ := exists_max_image (G.neighborFinset x) K nb
  obtain ⟨c,hole⟩ := exists_hole G hc ((G.mem_neighborFinset ..).mp yn).symm
  let S := selectedRows c q x y
  let U := (badColours c q y ∪ missing c x)ᶜ
  let M := missing c
  let A (z) := otherBad c q x z \ M z
  have ns : S⊆G.neighborFinset x := filter_subset ..
  have sz : S.card=(badColours c q y).card := all_bad_selected c hole (no_coloring G hc) le_rfl small
  have ky : K y=S.card := by
    have h := bad_card_at_hole c hole low
    have le := G.degree_le_maxDegree y
    change (badColours c q y).card+G.degree y=D+(lowerNeighbors G q y).card at h
    change G.degree y≤D at le
    dsimp only [K]; omega
  have nonempty : S.Nonempty := by
    have h := hole.endpoint c
    have le := G.degree_le_maxDegree y
    have mis : missing c y⊆badColours c q y := fun b hb =>
      mem_filter.mpr ⟨mem_univ _,Or.inl ((mem_missing ..).mp hb)⟩
    have m := card_le_card mis
    apply card_pos.mp; omega
  have overlap := selected_count c q x y
  have sep : Disjoint (badColours c q y) (missing c x) := by
    apply Finset.disjoint_iff_inter_eq_empty.mpr
    apply card_eq_zero.mp
    change S.card+_=_ at overlap
    omega
  have cnt : S.card+U.card+1=G.degree x := by
    have dx := missing_exact_at c (hole.reverse c)
    have cap := card_le_univ (badColours c q y ∪ missing c x)
    dsimp only [U]
    rw [card_compl,card_union_of_disjoint sep,Fintype.card_fin]
    rw [card_union_of_disjoint sep,Fintype.card_fin] at cap
    omega
  have info (z) (hz : z∈S) : M z⊆otherBad c q x z ∧ (A z).card+1=(lowerNeighbors G q z).card ∧
      (M z).card+G.degree z=D := by
    obtain ⟨hn,b,_,col⟩ := mem_filter.mp hz
    have zx : z≠x := ((G.mem_neighborFinset ..).mp hn).ne.symm
    have zy : z≠y := fun h => by rw [h,c.col_symm x y,hole.2.1] at col; contradiction
    obtain ⟨m,sz'⟩ := other_rows_count c hole zx zy low col
    exact ⟨m,sz',missing_exact_off c hole zy zx⟩
  have un (z) (hz : z∈S) : M z ∪ A z=otherBad c q x z := by
    ext b; simp only [A,mem_union,mem_sdiff]; have sub := info z hz; exact ⟨fun h => h.elim (fun u => sub.1 u) And.left,fun h => by tauto⟩
  obtain ⟨inside,apart⟩ := dis y c hole
  obtain ⟨t,tu,total,fits⟩ := disjoint_rows_count S U M A
    (fun z hz => (un z hz) ▸ inside z hz)
    (fun z _ => Finset.disjoint_left.mpr (fun _ h a => (mem_sdiff.mp a).2 h))
    (by
      intro i hi j hj neq
      change Disjoint (M i ∪ A i) (M j ∪ A j)
      rw [un i hi,un j hj]
      exact apart hi hj neq)
  apply intermediate_graph G ep x d1 small low cutoff S ns nonempty U.card t cnt tu
  · intro z hz
    have smaller := maximal z hz
    rw [ky] at smaller
    have rr : (K z:ℝ) ≤ S.card := by exact_mod_cast smaller
    simpa [K,q,D,Nat.cast_sub (G.degree_le_maxDegree z)] using rr
  · intro z hz
    have m := (info z hz).2.2
    have d := fits z hz
    have m' : ((M z).card:ℝ)+G.degree z=D := by exact_mod_cast m
    have d' : ((M z).card:ℝ)+t ≤ U.card := by exact_mod_cast d
    linarith
  · have h : (∑ z∈S,(lowerNeighbors G q z).card)=∑ z∈S,((A z).card+1) :=
      sum_congr rfl (fun z hz => (info z hz).2.1.symm)
    rw [sum_add_distrib,total] at h
    simpa [q,D,add_comm] using h.le

theorem middle_charge_of_disjointness (dis : RowDisjointness)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : Critical G) {e : ℝ} (ep : 0<e) (e1 : e<1) (x : V) (d1 : 1<G.degree x)
    (small : (G.degree x:ℝ)≤e*G.maxDegree) (low : (G.degree x:ℝ)<(1-e)*G.maxDegree)
    (cutoff : 1≤e^3*G.degree x) : (1-e)*(G.maxDegree:ℝ) ≤ firstCharge G ((1-e)*G.maxDegree) x :=
  middle_charge_of_rows G hc ep x d1 small low cutoff
    (fun y c hole => dis V G hc e ep e1 x y c hole small low)

end Overfull.CaoChen
