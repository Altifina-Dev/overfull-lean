import Overfull.CaoChenRepeated
import Overfull.CriticalDonorCap

/-! Reduce the qualitative low-degree estimate to a rainbow fork in a
critical coloring. The numerical cap is uniform in the graph order. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing CriticalDischarging
open scoped Classical

def armCount (k : ℕ) := 8*(3*k+3)+1
def congestionCap (k : ℕ) := (2*k+armCount k)*k
def sizeThreshold (k : ℕ) := max (2*k) ((armCount k+1)*k+armCount k+4)

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem rainbow_of_congestion (crit : Critical G) {k : ℕ} (two : 2≤k) (large : sizeThreshold k≤G.maxDegree)
    {x y z : V} (c : PEC G (Fin G.maxDegree)) (hole : Hole c y x) (low : G.degree x≤k)
    {α : Fin G.maxDegree} (yz : c.col y z=some α) (free : c.IsFree x α)
    (many : congestionCap k<(localLow G k z).card) :
    ∃ f : PEC G (Fin G.maxDegree), Hole f y x ∧ f.col y z=some α ∧ f.IsFree x α ∧
      Nonempty (Rainbow G k f x y z α) := by
  classical
  let q := armCount k
  obtain ⟨P⟩ := many_arms G crit two ((le_max_left ..).trans large) c hole low yz many
  let R := univ.image P.terminal
  by_cases diverse : 3*k+3<R.card
  · exact ⟨c,hole,yz,free,rainbow_of_distinct G P α low diverse⟩
  · have repeated : ∃ γ∈R, 8<(univ.filter (fun i => P.terminal i=γ)).card := by
      by_contra! small
      let B (γ : Fin G.maxDegree) := univ.filter (fun i => P.terminal i=γ)
      have eq : (univ : Finset (Fin q))=R.biUnion B := by
        ext i
        simp only [mem_univ,true_iff,mem_biUnion]
        exact ⟨P.terminal i,mem_image_of_mem _ (mem_univ i),mem_filter.mpr ⟨mem_univ i,rfl⟩⟩
      have count : q≤R.card*8 := by
        rw [←Fintype.card_fin q,←card_univ,eq]
        exact card_biUnion_le_card_mul R B 8 small
      dsimp only [q,armCount] at count
      omega
    obtain ⟨γ,_,rep⟩ := repeated
    have room := (le_max_right (2*k) ((q+1)*k+q+4)).trans large
    exact rainbow_of_repeated G P hole α γ yz free low (by change (q+1)*k+(q+3)<G.maxDegree; omega) rep

/-- The only remaining local assertion is the exclusion of the marked
rainbow fork. Even its threshold may depend on the fixed cutoff. -/
def ForbidRainbow : Prop := ∀ k : ℕ, 2≤k → ∃ n : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W]
  (H : SimpleGraph W) [DecidableRel H.Adj], n≤H.maxDegree → Critical H →
  ∀ (x y z : W) (f : PEC H (Fin H.maxDegree)) (α : Fin H.maxDegree), H.degree x≤k → Hole f y x →
  f.col y z=some α → f.IsFree x α → Nonempty (Rainbow H k f x y z α) → False

theorem donors_of_no_rainbow (forbid : ForbidRainbow) : BoundedLowDegrees := by
  intro k k2
  obtain ⟨n,exc⟩ := forbid k k2
  refine ⟨congestionCap k,max n (sizeThreshold k),?_⟩
  intro W _ _ H _ hN crit x low
  obtain ⟨y,xy⟩ := has_neighbor H crit x
  obtain ⟨c,hole⟩ := exists_hole H crit xy.symm
  obtain ⟨f,spec⟩ := high_neighbors hole (no_coloring H crit) le_rfl
  have large := (le_max_right n (sizeThreshold k)).trans hN
  have minD := (le_max_left (2*k) ((armCount k+1)*k+armCount k+4)).trans large
  have inj := card_le_card_of_injOn f (s:=univ) (t:=donors H k (congestionCap k) x) (by
    intro b _
    obtain ⟨edge,ne,hi⟩ := spec b
    have count : (localLow H k (f b)).card≤congestionCap k := by
      by_contra! many
      obtain ⟨ψ,hψ,eψ,mψ,R⟩ := rainbow_of_congestion H crit k2 large c hole low.le edge
        ((mem_missing c _ _).mp b.property) many
      exact exc W H ((le_max_left ..).trans hN) crit _ _ _ ψ _ low.le hψ eψ mψ R
    exact mem_filter.mpr ⟨mem_univ _,by omega,count,mem_filter.mpr
      ⟨mem_univ _,low,ne,Or.inr ⟨y,(c.col_adj edge).symm,xy.symm⟩⟩⟩) f.injective.injOn
  simp only [card_univ,Fintype.card_coe] at inj
  have dx := (hole.reverse c).endpoint c
  omega

end Overfull.CaoChen
