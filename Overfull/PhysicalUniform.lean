import Overfull.PhysicalOldDegree
import Overfull.PhysicalBudgets

/-! Uniform choice of the fixed absorber, its degree rate, and its palette
tolerance. Only the elementary translation of each concrete host to the
directed input and the original shore/walk inequalities precedes this step. -/
namespace Overfull.PhysicalAbsorber
open Finset SimpleGraph Overfull.Cube Overfull.FormalCirculation Overfull.FormalCirculation.Endpoints
open PhysicalPieces CirculationPieces SwitchAssembly
open scoped Classical

private theorem input_power {a c : ℝ} (ha : 0<a) (hc : 0<c) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀≤m → 4*c*(m:ℝ)^(1-a)≤(m:ℝ)^(1-a/2) := by
  let t := a/2
  have ht : 0<t := half_pos ha
  let y := (4*c)^(1/t)
  refine ⟨max 1 ⌈y⌉₊,?_⟩
  intro m hm
  have mp : (0:ℝ)<m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hm))
  have ysmall := (Nat.le_ceil y).trans (show (⌈y⌉₊:ℝ)≤m by exact_mod_cast (le_max_right _ _).trans hm)
  have slope := Real.rpow_le_rpow (by dsimp [y]; positivity : 0≤y) ysmall ht.le
  rw [show y^t=4*c from by dsimp only [y]; rw [←Real.rpow_mul (by positivity),one_div_mul_cancel ht.ne',Real.rpow_one]] at slope
  calc
    _ ≤ (m:ℝ)^t*(m:ℝ)^(1-a) := mul_le_mul_of_nonneg_right slope (Real.rpow_nonneg mp.le _)
    _ = _ := by rw [←Real.rpow_add mp]; congr 1; dsimp only [t]; ring

/-- A fixed graph-order rate tends to zero relative to the order. -/
def Sublinear (rate : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀≤m → (rate m:ℝ)≤ε*m

/-- A single tolerance, threshold and sublinear degree function suffice for
all sparse reserves and both shore geometries. The extension, new color
injection, trail choices, switches and universal absorber are all constructed. -/
theorem uniform (l : ℕ) (hl : 1≤l) {b α oldScale : ℝ} (hb : 0<b) (hα : 0<α) (hα' : α<1)
    (hOld : 0<oldScale) :
    ∃ η : ℝ, 0<η ∧ ∃ rate : ℕ → ℕ, Sublinear rate ∧ ∃ m₀ : ℕ, 0<m₀ ∧
    ∀ (m : ℕ), m₀≤m → ∀ (V C E U : Type) [Fintype V] [Fintype C] [Fintype E] [Fintype U]
      [DecidableEq V] [DecidableEq C] (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Finset C)
      (tail head : E → U) (oldMark : U ↪ Mark V C) (id : E ↪ Resource G C × Bool)
      (base : Finset (Resource G C)) (A B : Finset V) (gain gap h : ℕ),
      Fintype.card U≤4*m → (∀ e, tail e≠head e) →
      (∀ e, Step G P (oldMark (tail e)) (oldMark (head e))) →
      (∀ e, (id e).1∈base) →
      (∀ e, s((oldMark (tail e)).physical,(oldMark (head e)).physical)=physical G (id e).1) →
      (∀ u, available A B univ (oldMark u)) →
      HostTrails.Density (host G P) (A.image Sum.inl) (B.image Sum.inl) ((univ : Finset C).image Sum.inr) gain gap →
      (∀ x, ((HostTrails.forbiddenNeighbors (base.image (physical G)) x).card:ℝ)≤oldScale*(m:ℝ)^(1-α)) →
      b*m ≤ (gain:ℝ) → b*m ≤ (Fintype.card C:ℝ) → (h:ℝ)≤η*m →
      (∀ v, (P v)ᶜ.card≤h) → (∀ c, (univ.filter (fun v => c∉P v)).card≤h) →
      (∀ v, G.degree v≤m) →
      (∀ a∈A, ∀ b'∈B, a≠b' → b*(m:ℝ)^(2*l)≤((G.finsetWalkLength (2*l+1) a b').card:ℝ)) →
      ∃ R : Set (Resource G C), ∃ blocked : Finset (Sym2 (V ⊕ C)),
        Disjoint R ↑base ∧ (∀ e∈R, physical G e∈blocked) ∧
        (∀ z, (HostTrails.forbiddenNeighbors blocked z).card≤rate m) ∧
        Decomposable (triangleSupport G) (allowedTriangle G (fun v => P v)) R ∧
        ∀ Y⊆(base : Set _), projects G tail head oldMark Y →
          Decomposable (triangleSupport G) (allowedTriangle G (fun v => P v)) (R∪Y) := by
  let β := α/2
  have hβ : 0<β := half_pos hα
  have hβ' : β<1 := by dsimp only [β]; linarith
  obtain ⟨K,hK,extend⟩ := circulation_extension hβ hβ'
  let fraction := min 1 b
  have fractionPos : 0<fraction := lt_min zero_lt_one hb
  obtain ⟨mExt,mExtPos,pick⟩ := extend fraction fractionPos
  obtain ⟨mPow,power⟩ := input_power hα hOld
  obtain ⟨η,hη,slack⟩ := uniform_slack l hl hb hOld hK hα (show 0<β/4 by positivity)
  let d (m : ℕ) := ⌈K*(m:ℝ)^(1-β/4)⌉₊
  let o (m : ℕ) := ⌊oldScale*(m:ℝ)^(1-α)⌋₊
  let q (m : ℕ) := loadCap (5*m) (d m) (o m)
  let rate (m : ℕ) := finalDegree l (o m) (d m) (q m) (q m)
  have oldCap (m : ℕ) : (o m:ℝ)≤oldScale*(m:ℝ)^(1-α) := Nat.floor_le (by positivity)
  have newCap (m : ℕ) : (d m:ℝ)≤K*(m:ℝ)^(1-β/4)+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have sublinear : Sublinear rate := by
    intro ε he
    obtain ⟨M,_,Mbig⟩ := slack ε he
    refine ⟨M,fun m hm => ?_⟩
    exact (Mbig m (5*m) (d m) (o m) 0 hm le_rfl (newCap m) (oldCap m) (by simp; positivity)).2.2.2
  obtain ⟨mBud,mBudPos,budgets⟩ := slack 1 zero_lt_one
  let M := max mBud (max mExt mPow)
  refine ⟨η,hη,rate,sublinear,M,lt_of_lt_of_le (by omega : 0<mBud) (le_max_left _ _),?_⟩
  intro m hm V C E U _ _ _ _ _ _ G _ P tail head oldMark id base A B gain gap h
    nsmall loop valid ids edge oldAvailable density reserve gainBig colorsBig missLim rowMiss colMiss maxdeg paths
  let F := base.image (physical G)
  have nBudget := (le_max_left mBud _).trans hm
  have nr := (le_max_right mBud _).trans hm
  have nExt := (le_max_left mExt _).trans nr
  have nPower := (le_max_right mExt _).trans nr
  have initial (x) : (HostTrails.forbiddenNeighbors F x).card≤o m := Nat.le_floor (reserve x)
  have keep (e) (he : e∈base) : physical G e∈F := mem_image_of_mem _ he
  have degrees (x) : (Parameters.originalDegree tail head x:ℝ)≤(m:ℝ)^(1-β) := by
    have D := projected_degree G tail head oldMark id base ids edge F keep (o m) initial x
    have a : (Parameters.originalDegree tail head x:ℝ)≤4*(o m:ℝ) := by exact_mod_cast D
    calc
      _ ≤ 4*(o m:ℝ) := a
      _ ≤ 4*oldScale*(m:ℝ)^(1-α) := by nlinarith [oldCap m]
      _ ≤ _ := power m nPower
  obtain ⟨k,r,g,c,ex⟩ := pick m nExt E U tail head loop nsmall degrees
  have fresh := ex.order.trans (min_le_left _ _)
  have newOrder : Fintype.card (Point k ⊕ Label r)≤m := by
    have hh := fresh.trans (mul_le_mul_of_nonneg_right (min_le_left 1 b) (Nat.cast_nonneg m))
    exact_mod_cast (by simpa using hh : (Fintype.card (Point k ⊕ Label r):ℝ)≤m)
  have colorCount : Fintype.card (Point k ⊕ Label r)≤(univ : Finset C).card := by
    have hh := (fresh.trans (mul_le_mul_of_nonneg_right (min_le_right 1 b) (Nat.cast_nonneg m))).trans colorsBig
    rw [card_univ]
    exact_mod_cast hh
  obtain ⟨newColor,injective,allowed⟩ := assign_colors (univ : Finset C) colorCount
  let N := Fintype.card (Vertex U k r)
  have nle : N≤5*m := by
    dsimp only [N,Vertex]
    rw [Fintype.card_sum]
    omega
  have counts := budgets m (5*m) (d m) (o m) h nBudget le_rfl (newCap m) (oldCap m) missLim
  obtain ⟨hs,hc,hw,_⟩ := counts
  have nn : 4*(N*d m) ≤ 4*(5*m*d m) := by gcongr
  have bp : busy l N (d m) (q m)≤busy l (5*m) (d m) (q m) := by
    unfold busy
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ nn)
  have wp : walkLoss l m (rate m) h (busy l N (d m) (q m))≤walkLoss l m (rate m) h (busy l (5*m) (d m) (q m)) := by
    unfold walkLoss
    gcongr
  have space : 4*(N*d m)/q m+72+6+2*trailDegree (o m) (d m) (q m)<gain := by
    apply lt_of_le_of_lt _ (show 4*(5*m*d m)/q m+72+6+2*trailDegree (o m) (d m) (q m)<gain by exact_mod_cast hs.trans_le gainBig)
    gcongr
  have colors : busy l N (d m) (q m)+5+10*(h+rate m)<Fintype.card C := by
    apply lt_of_le_of_lt _ (show busy l (5*m) (d m) (q m)+5+10*(h+rate m)<Fintype.card C by exact_mod_cast hc.trans_le colorsBig)
    gcongr
  exact universal G P tail head g c oldMark newColor ex valid A B univ oldMark.injective injective
    oldAvailable allowed F base initial keep density (Nat.le_ceil _) (loadCap_pos _ _ _) (loadCap_pos _ _ _) hl
    rowMiss colMiss maxdeg space colors (fun a ha b' hb' ne => wp.trans_lt (by exact_mod_cast hw.trans_le (paths a ha b' hb' ne)))

end Overfull.PhysicalAbsorber
