import Overfull.CaoChenLowConclusion

/-! An explicit congestion cap on every vertex selected by a missing color. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing CriticalDischarging
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem selected_local_bound {k : ℕ} (two : 2≤k) (large : max (3*k+13) (sizeThreshold k)≤G.maxDegree)
    (crit : Critical G) {c : PEC G (Fin G.maxDegree)} {x y z : V} {α : Fin G.maxDegree}
    (hole : Hole c y x) (low : G.degree x≤k) (colored : c.col y z=some α) (free : c.IsFree x α) :
    (localLow G k z).card≤congestionCap k := by
  by_contra! many
  obtain ⟨f,gap,edge,missing,⟨fork⟩⟩ :=
    rainbow_of_congestion G crit two ((le_max_right ..).trans large) c hole low colored free many
  obtain ⟨L,real⟩ := realize_fork G ((le_max_left ..).trans large) crit low gap edge missing fork
  exact ForkCertificate.exclusion V L (no_coloring G crit) f real

theorem selected_donor_count {k : ℕ} (two : 2≤k) (large : max (3*k+13) (sizeThreshold k)≤G.maxDegree)
    (crit : Critical G) {x : V} (low : G.degree x<k) :
    G.maxDegree+1-G.degree x≤(donors G k (congestionCap k) x).card := by
  classical
  obtain ⟨y,xy⟩ := has_neighbor G crit x
  obtain ⟨c,hole⟩ := exists_hole G crit xy.symm
  obtain ⟨f,spec⟩ := high_neighbors hole (no_coloring G crit) le_rfl
  have threshold := (le_max_right ..).trans large
  have big : 2*k≤G.maxDegree := (le_max_left ..).trans (show sizeThreshold k≤G.maxDegree from threshold)
  have inj := card_le_card_of_injOn f (s:=univ) (t:=donors G k (congestionCap k) x) (by
    intro a _
    obtain ⟨edge,ne,degree⟩ := spec a
    have count := selected_local_bound G two large crit hole low.le edge ((mem_missing c _ _).mp a.property)
    exact mem_filter.mpr ⟨mem_univ _,by omega,count,mem_filter.mpr
      ⟨mem_univ _,low,ne,Or.inr ⟨y,(c.col_adj edge).symm,xy.symm⟩⟩⟩) f.injective.injOn
  simp only [card_univ,Fintype.card_coe] at inj
  have endpoint := (hole.reverse c).endpoint c
  omega

end Overfull.CaoChen
