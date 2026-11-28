import Overfull.PalettePackReturn

/-! The exponent of the approximate packing is chosen before the reserve.
One threshold then suffices to complete every such residual packing. -/
namespace Overfull.PalettePackReturn
open Finset SimpleGraph PalettePacking PaletteFinish PaletteResidual PhysicalPieces Reserve
open scoped Classical

theorem physical_packing_schedule (a lam δ : ℝ) (apos : 0<a) (lp : 0≤lam) (δpos : 0<δ) :
    ∃ κ : ℝ, 0<κ ∧ ∀ α : ℝ, 0<α → 4*α<κ → α≤1/4 → ∃ m₀ : ℕ, 0<m₀ ∧
    ∀ m : ℕ, m₀≤m → ∀ (V C : Type) [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Finset C) (D R : Finset (Sym2 (V ⊕ C))),
    let H := remainder G (D∪R)
    let Q := remainingPalette P (D∪R)
    let p := (m:ℝ)^(-α)
    (Fintype.card (V ⊕ C):ℝ)≤4*m → a*(m:ℝ)^2≤(host H Q).edgeFinset.card →
    2/(Fintype.card C:ℝ)≤lam/m → SparsePaletteWeights.OrdinaryFractional H Q →
    D⊆(host G P).edgeFinset → Disjoint D R →
    (∀ e∈(host G P).edgeFinset, δ*p^2*m≤(((tips G P e).filter
        (fun z => sides Sym2.toFinset e z ⊆ D)).card:ℝ)) →
    ∃ T, T⊆(host G P).edgeFinset ∧ Disjoint T R ∧ (host G P).edgeFinset \ (T∪R)⊆D ∧
      Tiled G P (resources G T) := by
  obtain ⟨κ,kpos,m₁,one,pack⟩ := near_full_palette a lam 4 apos lp (by norm_num)
  refine ⟨κ,kpos,?_⟩
  intro α ap gap tiny
  obtain ⟨m₂,_,cleanup⟩ := clean_remainder (K:=12) δpos (by norm_num) ap gap tiny
  refine ⟨max m₁ m₂,one.trans_le (le_max_left _ _),?_⟩
  intro m hm V C _ _ _ _ G _ P D R H Q p order dense weight frac Dsub dis rich
  classical
  obtain ⟨S,apart,loss⟩ := pack m ((le_max_left _ _).trans hm) V C H Q order dense weight frac
  let T := S.biUnion (pairs H Q)
  let J := (host H Q).edgeFinset \ T
  let good (e : Sym2 (V ⊕ C)) := (tips G P e).filter (fun z => sides Sym2.toFinset e z⊆D)
  have graph : (host H Q).edgeFinset = (host G P).edgeFinset \ (D∪R) := by
    ext e
    rw [SimpleGraph.mem_edgeFinset,mem_sdiff,SimpleGraph.mem_edgeFinset]
    change e∈(host (remainder G (D∪R)) (remainingPalette P (D∪R))).edgeSet ↔ _
    rw [residual_host,SimpleGraph.edgeSet_deleteEdges]
    rfl
  have sub (e) (he : e∈J) : e∈(host G P).edgeFinset := by
    have h := (mem_sdiff.mp he).1
    rw [graph] at h
    exact (mem_sdiff.mp h).1
  have jd : Disjoint J D := Finset.disjoint_left.mpr (by
    intro e he hd
    have h := (mem_sdiff.mp he).1
    rw [graph] at h
    exact (mem_sdiff.mp h).2 (mem_union_left _ hd))
  obtain ⟨f,ok,ad,_,_⟩ := cleanup m ((le_max_right _ _).trans hm) (V ⊕ C) J D good order jd
    (fun e h => (host G P).not_isDiag_of_mem_edgeSet ((host G P).mem_edgeFinset.mp (sub e h)))
    (fun v => by simpa only [show (3:ℝ)*4=12 by norm_num] using loss v)
    (fun e he => rich e (sub e he)) (fun e _ z hz =>
      ⟨(tips_sides G P e z (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩)
  have js : J=(((host G P).edgeFinset \ (D∪R)) \ T) := congrArg (fun s => s \ T) graph
  apply recombine G P D R Dsub dis S apart f
  · change ∀ e∈((host G P).edgeFinset \ (D∪R)) \ T, f e∈tips G P e ∧ sides Sym2.toFinset e (f e)⊆D
    intro e he
    exact mem_filter.mp (ok e (js ▸ he)).1
  · exact (congrArg (fun j : Finset (Sym2 (V ⊕ C)) => (j:Set _).PairwiseDisjoint (triangleAt f)) js).mp ad

end Overfull.PalettePackReturn
