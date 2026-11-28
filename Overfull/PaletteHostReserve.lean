import Overfull.PaletteHostBounds
import Overfull.PaletteFinish
import Overfull.IntegralReserve

namespace Overfull.PaletteFinish
open Finset SimpleGraph PalettePacking PhysicalPieces Reserve
open scoped Classical

/-- The sparse reserve is tiled with legal original edges and colours and
has enough legal completions for every edge in the physical palette host. -/
theorem host_reserve {b α : ℝ} (hb : 0<b) (small : b≤1) (ha : 0<α) (ha' : α≤1/4) :
    ∃ K : ℝ, 0<K ∧ ∃ m₀ : ℕ, 0<m₀ ∧ ∀ m : ℕ, m₀≤m →
    ∀ (V C : Type) [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Finset C),
    Fintype.card V≤2*m → Fintype.card C≤2*m → (∀ v, (P v).card=G.degree v) →
    (∀ v, G.degree v≤m) → (∀ v, b*m≤G.degree v) → b*m≤Fintype.card C →
    (∀ v, ((P v)ᶜ.card:ℝ)≤b/8*m) →
    (∀ c, ((univ.filter (fun v => c∉P v)).card:ℝ)≤b/8*m) →
    ∃ D : Finset (Sym2 (V ⊕ C)), D⊆(host G P).edgeFinset ∧ Tiled G P (resources G D) ∧
      (∀ v, ((atVertex D v).card:ℝ)≤K*(m:ℝ)^(1-α)) ∧
      ∀ e∈(host G P).edgeFinset, (b/4)*((m:ℝ)^(-α))^2*m≤
         (((tips G P e).filter (fun z => sides Sym2.toFinset e z⊆D)).card:ℝ) := by
  obtain ⟨K,kp,n₁,one,pick⟩ := integral_reserve (show 0<b/2 by positivity)
    (show b/2≤1 by linarith) ha ha'
  refine ⟨K,kp,max n₁ ⌈4/b⌉₊,one.trans (le_max_left _ _),?_⟩
  intro m hm V C _ _ _ _ G _ P order colors sizes deg upper large row column
  classical
  have mp : (0:ℝ)<m := by exact_mod_cast one.trans (le_trans (le_max_left _ _) hm)
  have minM := (Nat.le_ceil (4/b)).trans (show (⌈4/b⌉₊:ℝ)≤m by exact_mod_cast (le_max_right _ _).trans hm)
  have big := (div_le_iff₀ hb).mp minM
  let s := ⌈b/2*(m:ℝ)⌉₊
  let t := ⌊b/8*(m:ℝ)⌋₊
  have rs : (s:ℝ)<b/2*m+1 := Nat.ceil_lt_add_one (by positivity)
  have rt : (t:ℝ)≤b/8*m := Nat.floor_le (by positivity)
  have sz : ((s+2*t:ℕ):ℝ)≤b*m := by push_cast; linarith
  have lz : ((s+t:ℕ):ℝ)≤b*m := by push_cast; linarith
  obtain ⟨total,cap,tipsMany⟩ := reserve_input G P m t s order colors sizes deg
    (fun v => by exact_mod_cast lz.trans (upper v)) (by exact_mod_cast sz.trans large)
    (fun v => Nat.le_floor (row v)) (fun c => Nat.le_floor (column c))
  obtain ⟨S,tip,data⟩ := pick m ((le_max_left _ _).trans hm)
    (V ⊕ C) (host G P) (tips G P) (by exact_mod_cast total) (fun v => by exact_mod_cast cap v)
    (fun e he => (Nat.le_ceil (b/2*(m:ℝ))).trans (by exact_mod_cast tipsMany e he))
    (fun e _ z hz => tips_sides G P e z hz)
  let D := S.biUnion (triangleAt tip)
  obtain ⟨ds,ok,dis,bound,rich⟩ := data
  refine ⟨D,ds,?_,?_,?_⟩
  · apply physical_packing G P S (triangleAt tip) dis
    intro e he
    exact tip_to_tile G P e (ds (mem_biUnion.mpr ⟨e,he,mem_insert_self _ _⟩)) _ (ok e he).1
  · intro v
    calc
      _ ≤ K*(m:ℝ)^(-α)*m := bound v
      _ = K*(m:ℝ)^(1-α) := by rw [show 1-α=-α+1 by ring,Real.rpow_add mp,Real.rpow_one]; ring
  · intro e he
    exact (le_of_eq (by ring)).trans (rich e he)

end Overfull.PaletteFinish
