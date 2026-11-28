import Overfull.PaletteNativeAbsorber
import Overfull.PaletteAfterDeletion
import Overfull.PaletteHostReserve
import Overfull.PalettePackingSchedule

/-! Fix the constants before taking the graph. Both geometries use the
same physical reserve, the fixed absorber, and the final greedy packing. -/
namespace Overfull.PaletteFinish
open Finset SimpleGraph PalettePacking PalettePackReturn PaletteRequests PaletteResidual PaletteShape
open PhysicalPieces PhysicalAbsorber Reserve
open scoped Classical

/-- Fractional weights required for one odd length and walk density. -/
def WeightsAt (j : ℕ) (β ε : ℝ) : Prop :=
  ∀ (V C : Type) [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [Nonempty V] [Nonempty C]
    (H : SimpleGraph V) [DecidableRel H.Adj] (P : V → Finset C) (s : CoreShape V),
    s.fits H → (∀ A B, s = .bipartite A B → A.Nonempty ∧ B.Nonempty) →
    (∀ x y, s.admissible x y → β*(s.size:ℝ)^(2*j)≤(H.finsetWalkLength (2*j+1) x y).card) →
    (∀ x, (P x).card=H.degree x) → (∀ x, ((P x)ᶜ.card:ℝ)≤ε*s.size) →
    (∀ c, ((univ.filter fun x => c∉P x).card:ℝ)≤ε*s.size) → validColors s P →
    SparsePaletteWeights.OrdinaryFractional H P

theorem completion_cycle {b ε : ℝ} (hb : 0<b) (small : b≤1) (j : ℕ) (hj : 1≤j)
    (epos : 0<ε) (weights : WeightsAt j (b/2) ε) :
    ∃ η : ℝ, 0<η ∧ ∃ m₀ : ℕ, 0<m₀ ∧
    ∀ (n d : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : CoreShape (Fin n)) (P : Fin n → Finset (Fin d)),
      CompletionHypotheses b η (2*j+1) m₀ d G s P → ∃ f : G.lineGraph.Coloring (Fin d), Realizes G (fun v => P v) f := by
  let L := 2*j+1
  have odd : Odd L := ⟨j,rfl⟩
  have long : 3≤L := by dsimp [L]; omega
  have lr : (0:ℝ)<L := by exact_mod_cast (by omega : 0<L)
  obtain ⟨κ,kp,schedule⟩ := physical_packing_schedule (b/4) (2/b) (b/4) (by positivity) (by positivity) (by positivity)
  let α := min (κ/8) (1/8)
  have ap : 0<α := lt_min (by positivity) (by norm_num)
  have low : α≤1/8 := min_le_right _ _
  have gap : 4*α<κ := by have := min_le_left (κ/8) (1/8); change α≤κ/8 at this; linarith
  obtain ⟨mpack,pp,pack⟩ := schedule α ap gap (by linarith)
  obtain ⟨K,kpos,mres,rpos,reserve⟩ := host_reserve hb small ap (by linarith)
  obtain ⟨η₀,up,rate,slow,mabs,apos,absorb⟩ := physical_absorber hb ap (by linarith : α<1) kpos L odd long
  let η := min η₀ (min (b/32) (min (ε/4) (b/(4*(L:ℝ)))))
  have ep : 0<η := lt_min up (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have eabs : η≤η₀ := min_le_left _ _
  have e1 : η≤b/32 := (min_le_right _ _).trans (min_le_left _ _)
  have e2 : η≤ε/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : η≤b/(4*(L:ℝ)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨mloss,lpos,estimate⟩ := union_budget ap kpos ep rate slow
  let M := max mpack (max mres (max mabs (max mloss ⌈4/b⌉₊)))
  refine ⟨η,ep,M,pp.trans_le (le_max_left _ _),?_⟩
  intro n d G _ s P h
  classical
  let m := s.size
  have hm : M≤m := h.large
  have pm : mpack≤m := (le_max_left _ _).trans hm
  have rm : mres≤m := by dsimp only [M] at hm; omega
  have am : mabs≤m := by dsimp only [M] at hm; omega
  have lm : mloss≤m := by dsimp only [M] at hm; omega
  have cm : ⌈4/b⌉₊≤m := by dsimp only [M] at hm; omega
  have mpos := pp.trans_le pm
  have mr : (0:ℝ)<m := by exact_mod_cast mpos
  have four := (div_le_iff₀ hb).mp ((Nat.le_ceil (4/b)).trans (by exact_mod_cast cm : (⌈4/b⌉₊:ℝ)≤m))
  have hA : CompletionHypotheses b η L mabs d G s P := {h with large := am}
  obtain ⟨gain,t,fr⟩ := frame G P h hb hj ep.le (le_min (by linarith) (by linarith)) mpos (by change 1≤b/4*m; linarith)
  obtain ⟨minDeg,palette,_⟩ := limits G P s h (by linarith) (by omega) mpos
  have sizes := shore_orders G s h.shape
  let _ : Nonempty (Fin n) := Fintype.card_pos_iff.mp (mpos.trans_le sizes.1)
  let _ : Nonempty (Fin d) := ⟨⟨0,h.positive⟩⟩
  have initialRow (v) : ((P v)ᶜ.card:ℝ)≤2*η*m :=
    (show ((P v)ᶜ.card:ℝ)≤t by exact_mod_cast fr.row v).trans fr.h_small
  have initialCol (c) : ((univ.filter fun v => c∉P v).card:ℝ)≤2*η*m :=
    (show ((univ.filter fun v => c∉P v).card:ℝ)≤t by exact_mod_cast fr.column c).trans fr.h_small
  have cut : 2*η*(m:ℝ)≤b/8*m := mul_le_mul_of_nonneg_right (by linarith) mr.le
  obtain ⟨D,ds,dt,db,rich⟩ := reserve m rm (Fin n) (Fin d) G P fr.order
    (by simpa using fr.d_bound) h.rowSize fr.maxdeg minDeg (by simpa using palette)
    (fun v => (initialRow v).trans cut) (fun c => (initialCol c).trans cut)
  obtain ⟨R,rs,dis,rb,rt,use⟩ := absorb G P s η ep eabs hA D ds db
  let F := D∪R
  let H := remainder G F
  let Q := remainingPalette P F
  have loss := estimate m lm (Fin n ⊕ Fin d) D R db rb
  have start := original_balanced G P s h
  obtain ⟨rows,cols⟩ := subtract_balance G P s h.shape D R ds rs dis dt rt start
  have survive := walks_after G s L (by omega) m F fr.maxdeg loss
    (show (L:ℝ)*η≤b/2 by have := (le_div_iff₀ (by positivity)).mp e3; linarith) h.walks
  have shores (A B) (eq : s=.bipartite A B) : A.Nonempty ∧ B.Nonempty := by
    subst s
    have g : 0<gain := by exact_mod_cast (mul_pos (show 0<b/4 by positivity) mr).trans_le fr.gain_big
    have left := fr.den.left
    have right := fr.den.right
    change gain+t≤(A.image (Sum.inl (β:=Fin d))).card at left
    change gain+t≤(B.image (Sum.inl (β:=Fin d))).card at right
    rw [card_image_of_injective _ Sum.inl_injective] at left right
    exact ⟨card_pos.mp (by omega),card_pos.mp (by omega)⟩
  have room : 2*η*m+η*m≤ε*m := by
    have eh : 3*η≤ε := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right eh mr.le]
  have holes (v) : ((Q v)ᶜ.card:ℝ)≤ε*m := by
    have rr : ((Q v)ᶜ.card:ℝ)≤(P v)ᶜ.card+(atVertex F (.inl v)).card := by exact_mod_cast row_omissions P F v
    exact rr.trans ((add_le_add (initialRow v) (loss (.inl v))).trans room)
  have lack (c) : ((univ.filter fun v => c∉Q v).card:ℝ)≤ε*m := by
    have rr : ((univ.filter fun v => c∉Q v).card:ℝ)≤(univ.filter fun v => c∉P v).card+(atVertex F (.inr c)).card := by
      exact_mod_cast column_omissions P F univ c
    exact rr.trans ((add_le_add (initialCol c) (loss (.inr c))).trans room)
  have frac := weights (Fin n) (Fin d) H Q s (fits_after G s h.shape F) shores
    (by simpa only [L,Nat.add_sub_cancel] using survive) rows holes lack cols
  have enough (v) : (b/2)*m≤(H.degree v:ℝ) := by
    have l : (G.degree v:ℝ)≤(H.degree v:ℝ)+(atVertex F (.inl v)).card := by exact_mod_cast degree_loss G F v
    have x := minDeg v
    change b*m≤_ at x
    have y := loss (.inl v)
    have el : η≤b/2 := by linarith
    linarith only [x,l,y,mul_le_mul_of_nonneg_right el mr.le]
  have dense := dense_edges H Q (show 0≤b/2 by positivity) sizes.1 enough
  have order : (Fintype.card (Fin n ⊕ Fin d):ℝ)≤4*m := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    have ns := fr.order
    rw [Fintype.card_fin] at ns
    have ds := fr.d_bound
    exact_mod_cast (show n+d≤4*m by dsimp only [m]; omega)
  have weight : 2/(Fintype.card (Fin d):ℝ) ≤ (2/b)/m := by
    rw [Fintype.card_fin,div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hb mr) palette
  obtain ⟨T,ts,tr,cover,tiles⟩ := pack m pm (Fin n) (Fin d) G P D R order
    (by convert dense using 1; ring) weight frac ds dis rich
  apply finish G P (shore s) _ (resources G D) (resources G R) (resources G T) (crossing G s h.shape)
    (resources_host G P) start (res_subset G rs) (res_subset G ts) (res_disjoint G tr) tiles
    (resource_gap G cover) use

end Overfull.PaletteFinish
