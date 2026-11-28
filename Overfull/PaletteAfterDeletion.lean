import Overfull.PaletteShape
import Overfull.PaletteNativeBalance
import Overfull.PalettePackReturn
import Overfull.ReserveSizes
import Overfull.PhysicalUniform

namespace Overfull.PaletteResidual
open SimpleGraph Finset Reserve PhysicalPieces PalettePacking PaletteRequests PaletteFinish
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
 (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Finset C)

omit [Fintype C] [DecidableEq C] [DecidableRel G.Adj] in
theorem fits_after (s : CoreShape V) (fits : s.fits G) (F : Finset (Sym2 (V ⊕ C))) :
    s.fits (remainder G F) := by
  cases s with
  | ordinary => trivial
  | bipartite A B => exact ⟨fits.1,fits.2.1,fun x y xy => fits.2.2 x y xy.1⟩

theorem subtract_balance (s : CoreShape V) (fits : s.fits G) (D R : Finset (Sym2 (V ⊕ C)))
    (ds : D⊆(host G P).edgeFinset) (rs : R⊆(host G P).edgeFinset) (dis : Disjoint D R)
    (dt : Tiled G P (resources G D)) (rt : Tiled G P (resources G R))
    (whole : PaletteBalance.Balanced G (shore s) (resources G (host G P).edgeFinset)) :
    (∀ v, (remainingPalette P (D∪R) v).card=(remainder G (D∪R)).degree v) ∧
      validColors s (remainingPalette P (D∪R)) := by
  apply (residual_conditions G P s fits _).mp
  have eq : resources G ((host G P).edgeFinset \ (D∪R)) =
      resources G (host G P).edgeFinset \ (resources G D∪resources G R) := by
    ext e
    simp [resources]
  rw [eq]
  apply PaletteBalance.difference G (union_subset (PalettePackReturn.res_subset G ds) (PalettePackReturn.res_subset G rs)) whole
  exact PaletteBalance.union G (PalettePackReturn.res_disjoint G dis)
    (PaletteBalance.of_decomposable G _ _ _ dt (crossing G s fits))
    (PaletteBalance.of_decomposable G _ _ _ rt (crossing G s fits))

omit [Fintype C] in
theorem degree_loss (F : Finset (Sym2 (V ⊕ C))) (v : V) :
    G.degree v≤(remainder G F).degree v+(atVertex F (.inl v)).card := by
  classical
  have split : G.neighborFinset v ⊆ (remainder G F).neighborFinset v ∪ (missingGraph G F).neighborFinset v := by
    intro w hw
    have edge := (G.mem_neighborFinset v w).mp hw
    by_cases miss : (missingGraph G F).Adj v w
    · exact mem_union_right _ (((missingGraph G F).mem_neighborFinset _ _).mpr miss)
    · apply mem_union_left _ (((remainder G F).mem_neighborFinset _ _).mpr ?_)
      rw [remainder,SimpleGraph.deleteEdges_adj]
      exact ⟨edge,fun h => miss ((missingGraph G F).mem_edgeSet.mp h)⟩
  have sum := (card_le_card split).trans (card_union_le _ _)
  simp only [card_neighborFinset_eq_degree] at sum
  exact sum.trans (Nat.add_le_add_left (removed_degree G F v) _)

theorem union_budget {α K η : ℝ} (hα : 0<α) (hk : 0<K) (he : 0<η) (r : ℕ→ℕ)
    (sub : PhysicalAbsorber.Sublinear r) :
    ∃ m₀ : ℕ, 0<m₀ ∧ ∀ m : ℕ, m₀≤m → ∀ (W : Type) [Fintype W] [DecidableEq W]
    (D R : Finset (Sym2 W)), (∀ v, ((atVertex D v).card:ℝ)≤K*(m:ℝ)^(1-α)) →
    (∀ v, (atVertex R v).card≤r m) → ∀ v, ((atVertex (D∪R) v).card:ℝ)≤η*m := by
  obtain ⟨n,one,pow⟩ := eventually_small_power hα (show 0<η/(2*K) by positivity)
  obtain ⟨n',small⟩ := sub (η/2) (by positivity)
  refine ⟨max n n',one.trans (le_max_left _ _),?_⟩
  intro m hm W _ _ D R ddeg rdeg v
  have mpos : (0:ℝ)<m := by exact_mod_cast one.trans ((le_max_left _ _).trans hm)
  have rat := (le_div_iff₀ (by positivity : 0<2*K)).mp (pow m ((le_max_left _ _).trans hm))
  have onePow : (m:ℝ)^(1-α) = (m:ℝ)^(-α)*m := by
    rw [show 1-α=-α+1 by ring,Real.rpow_add mpos,Real.rpow_one]
  have dd := ddeg v
  rw [onePow] at dd
  have rr := (show ((atVertex R v).card:ℝ)≤r m by exact_mod_cast rdeg v).trans (small m ((le_max_right _ _).trans hm))
  have eq : atVertex (D∪R) v=atVertex D v∪atVertex R v := filter_union _ _ _
  rw [eq]
  have card : (((atVertex D v∪atVertex R v).card):ℝ)≤(atVertex D v).card+(atVertex R v).card := by
    exact_mod_cast card_union_le (atVertex D v) (atVertex R v)
  nlinarith only [card,dd,rr,mul_le_mul_of_nonneg_right rat mpos.le]

omit [Fintype C] in
theorem walks_after {b η : ℝ} (s : CoreShape V) (L : ℕ) (hl : 2≤L) (m : ℕ)
    (F : Finset (Sym2 (V ⊕ C))) (maxdeg : ∀ v, G.degree v≤m)
    (deg : ∀ z, ((atVertex F z).card:ℝ)≤η*m) (small : (L:ℝ)*η≤b/2)
    (walks : ∀ v w, s.admissible v w → b*(m:ℝ)^(L-1)≤((G.finsetWalkLength L v w).card:ℝ)) :
    ∀ v w, s.admissible v w → (b/2)*(m:ℝ)^(L-1)≤(((remainder G F).finsetWalkLength L v w).card:ℝ) := by
  intro v w adm
  let t := ⌊η*(m:ℝ)⌋₊
  have bound (v : V) : (atVertex F (.inl v)).card≤t := Nat.le_floor (deg (.inl v))
  have nonneg : 0≤η*(m:ℝ) := (Nat.cast_nonneg _).trans (deg (.inl v))
  have upper : (t:ℝ)≤η*m := Nat.floor_le nonneg
  have loss := remaining_walks G F m t (L-2) maxdeg bound v w
  rw [show L-2+2=L by omega] at loss
  have loss' : ((G.finsetWalkLength L v w).card:ℝ) ≤ (( (remainder G F).finsetWalkLength L v w).card:ℝ) +
      L*(t:ℝ)*(m:ℝ)^(L-2) := by exact_mod_cast loss
  have pow : (m:ℝ)^(L-1)=(m:ℝ)*(m:ℝ)^(L-2) := by rw [show L-1=(L-2)+1 by omega,pow_succ']
  have diff : (L:ℝ)*t*(m:ℝ)^(L-2)≤(b/2)*(m:ℝ)^(L-1) := by
    rw [pow]
    calc
      _ ≤ (L:ℝ)*(η*m)*(m:ℝ)^(L-2) := by gcongr
      _ = (L*η)*((m:ℝ)*(m:ℝ)^(L-2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right small (by positivity)
  linarith only [loss',diff,walks v w adm]

end Overfull.PaletteResidual
