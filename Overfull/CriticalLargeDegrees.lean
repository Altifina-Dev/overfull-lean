import Overfull.CriticalDegreeInputs

/-! Charge supplied by the two families of neighbours in the proof of
Claim 3.1 of Cao and Chen's first paper. The two tests below are on the
original graph and also apply when a donor has no charge to spare. -/
namespace Overfull.CriticalDischarging
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem charge_from_neighbors {q a cap : ℝ} (ha : 0≤a) (x : V) (dx : (G.degree x:ℝ)<q)
    (s : Finset V) (ns : s ⊆ G.neighborFinset x)
    (pay : ∀ z∈s, q+a*cap ≤ G.degree z ∧ ((lowerNeighbors G q z).card:ℝ) ≤ cap) :
    (G.degree x:ℝ) + s.card*a ≤ firstCharge G q x := by
  classical
  have out (v) : firstPayment G q x v=0 := by
    simp [firstPayment,max_eq_right (sub_nonpos.mpr dx.le)]
  have pos (v) : 0 ≤ firstPayment G q v x := by unfold firstPayment; split <;> positivity
  have point (z) (hz : z∈s) : a ≤ firstPayment G q z x := by
    have mem : x∈lowerNeighbors G q z := mem_filter.mpr
      ⟨(G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp (ns hz)).symm,dx⟩
    have one : (0:ℝ)<(lowerNeighbors G q z).card := by
      exact_mod_cast card_pos.mpr ⟨x,mem⟩
    rw [firstPayment,ite_eq_left mem,le_div_iff₀ one]
    refine (mul_le_mul_of_nonneg_left (pay z hz).2 ha).trans ?_
    exact (le_sub_iff_add_le'.mpr (pay z hz).1).trans (le_max_left _ _)
  have mass : s.card*a ≤ ∑ z, firstPayment G q z x := calc
    _ = ∑ _z∈s,a := by simp
    _ ≤ ∑ z∈s,firstPayment G q z x := sum_le_sum point
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => pos z)
  simpa [firstCharge,nextCharge,out] using add_le_add_left mass (G.degree x:ℝ)

/-- If every neighbour of x has at most e²D defects (counting both lost
degree and low neighbours), its share alone reaches the required charge. -/
theorem all_neighbors_supply {e : ℝ} (ep : 0<e) (e1 : e≤1) (x : V)
    (large : e*G.maxDegree ≤ G.degree x) (small : (G.degree x:ℝ)<(1-e)*G.maxDegree)
    (good : ∀ z∈G.neighborFinset x,
      (1-e^2)*G.maxDegree ≤ G.degree z ∧
      ((lowerNeighbors G ((1-e)*G.maxDegree) z).card:ℝ) ≤ e^2*G.maxDegree) :
    (1-e)*(G.maxDegree:ℝ) ≤ firstCharge G ((1-e)*G.maxDegree) x := by
  let a := (1-e)/e
  have ap : 0≤a := div_nonneg (sub_nonneg.mpr e1) ep.le
  have share := charge_from_neighbors G ap x small (G.neighborFinset x) Subset.rfl
    (cap:=e^2*G.maxDegree) (fun z hz => ⟨le_trans (le_of_eq (by
      dsimp [a]; field_simp; ring)) (good z hz).1,(good z hz).2⟩)
  rw [G.card_neighborFinset_eq_degree] at share
  have lower := mul_le_mul_of_nonneg_right large ap
  have eq : (e*G.maxDegree)*a=(1-e)*G.maxDegree := by dsimp [a]; field_simp
  rw [eq] at lower
  linarith [Nat.cast_nonneg (α:=ℝ) (G.degree x)]

/-- In the other case it suffices to find e²D/2 neighbours, each with at
most e³D/4 defects. The constants need no integrality convention. -/
theorem many_neighbors_supply {e : ℝ} (ep : 0<e) (e1 : e≤1) (x : V)
    (small : (G.degree x:ℝ)<(1-e)*G.maxDegree) (s : Finset V) (ns : s⊆G.neighborFinset x)
    (many : e^2*G.maxDegree/2 ≤ s.card)
    (good : ∀ z∈s, (1-e^3/4)*G.maxDegree ≤ G.degree z ∧
      ((lowerNeighbors G ((1-e)*G.maxDegree) z).card:ℝ) ≤ e^3*G.maxDegree/4) :
    (1-e)*(G.maxDegree:ℝ) ≤ firstCharge G ((1-e)*G.maxDegree) x := by
  let a := 2/e^2
  have ap : 0≤a := by dsimp [a]; positivity
  have e2 : e^2≤1 := by nlinarith [mul_nonneg ep.le (sub_nonneg.mpr e1)]
  have e3 : e^3≤e := by nlinarith [mul_nonneg ep.le (sub_nonneg.mpr e2)]
  have fits : (1-e)*G.maxDegree+a*(e^3*G.maxDegree/4) ≤ (1-e^3/4)*G.maxDegree := by
    have eq : a*(e^3*G.maxDegree/4)=e*G.maxDegree/2 := by dsimp [a]; field_simp; ring
    rw [eq]
    nlinarith [mul_le_mul_of_nonneg_right e3 (Nat.cast_nonneg (α:=ℝ) G.maxDegree),
      mul_nonneg ep.le (Nat.cast_nonneg (α:=ℝ) G.maxDegree)]
  have share := charge_from_neighbors G ap x small s ns
    (fun z hz => ⟨fits.trans (good z hz).1,(good z hz).2⟩)
  have lower := mul_le_mul_of_nonneg_right many ap
  have eq : (e^2*G.maxDegree/2)*a=G.maxDegree := by dsimp [a]; field_simp
  rw [eq] at lower
  nlinarith [Nat.cast_nonneg (α:=ℝ) (G.degree x),
    mul_nonneg ep.le (Nat.cast_nonneg (α:=ℝ) G.maxDegree)]

end Overfull.CriticalDischarging
