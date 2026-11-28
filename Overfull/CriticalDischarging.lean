import Overfull.GeneralAssembly

/-! The two discharging steps for the critical average-degree estimate.
The second step may pay adjacent low-degree vertices as well as vertices
at distance two. Both sets count towards the donor bound in Theorem 2 of
Cao and Chen, J. Combin. Theory Ser. B 145 (2020), 470–486. -/
namespace Overfull.CriticalDischarging
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def lowerNeighbors (q : ℝ) (x : V) := (G.neighborFinset x).filter (fun y => (G.degree y:ℝ)<q)

noncomputable def firstPayment (q : ℝ) (x y : V) : ℝ :=
  if y∈lowerNeighbors G q x then max ((G.degree x:ℝ)-q) 0/(lowerNeighbors G q x).card else 0

noncomputable def nextCharge (m : V → ℝ) (pay : V → V → ℝ) (v : V) : ℝ :=
  m v - (∑ u, pay v u) + ∑ u, pay u v

omit [DecidableEq V] in
theorem total_preserved (m : V → ℝ) (pay : V → V → ℝ) :
    ∑ v, nextCharge m pay v=∑ v, m v := by
  simp only [nextCharge,sum_add_distrib,sum_sub_distrib]
  rw [Finset.sum_comm (f:=fun v u => pay u v)]
  ring

noncomputable def firstCharge (q : ℝ) := nextCharge (fun v => (G.degree v:ℝ)) (firstPayment G q)

theorem first_nonnegative (q : ℝ) (hq : 0≤q) (v : V) : 0≤firstCharge G q v := by
  have bound : (∑ u, firstPayment G q v u)≤max ((G.degree v:ℝ)-q) 0 := by
    rw [show (∑ u, firstPayment G q v u) =
        ∑ _ ∈ lowerNeighbors G q v, max ((G.degree v:ℝ)-q) 0/(lowerNeighbors G q v).card by
      simp [firstPayment]]
    rw [sum_const,nsmul_eq_mul]
    by_cases hz : (lowerNeighbors G q v).card=0
    · simp [hz]
    · exact le_of_eq (by field_simp [show ((lowerNeighbors G q v).card:ℝ)≠0 by exact_mod_cast hz])
  have pos (u : V) : 0≤firstPayment G q u v := by unfold firstPayment; split <;> positivity
  have orig : max ((G.degree v:ℝ)-q) 0≤G.degree v := max_le (by linarith) (Nat.cast_nonneg _)
  exact add_nonneg (sub_nonneg.mpr (bound.trans orig)) (sum_nonneg (fun u _ => pos u))

/-- Open neighbourhood and the vertices at distance exactly two. -/
def Near (v x : V) := v≠x ∧ (G.Adj v x ∨ ∃ w, G.Adj v w ∧ G.Adj w x)

noncomputable def localLow (k : ℕ) (v : V) := univ.filter fun x => G.degree x<k ∧ Near G v x

noncomputable def donors (k cap : ℕ) (x : V) :=
  univ.filter fun v => k≤G.degree v ∧ (localLow G k v).card≤cap ∧ x∈localLow G k v

/-- Every eligible donor sends one unit to every low vertex within distance
two. There is no loss of mass and no donor sends more than its allowance. -/
theorem average_from_donors (k cap : ℕ) {q target : ℝ} (hq : 0≤q)
    (room : target+cap≤q)
    (high : ∀ v, k≤G.degree v → q≤firstCharge G q v)
    (low : ∀ x, G.degree x<k → target≤(donors G k cap x).card) :
    target*(Fintype.card V:ℝ)≤∑ v, (G.degree v:ℝ) := by
  classical
  let pay (v x : V) : ℝ := if v∈donors G k cap x then 1 else 0
  have incoming (v) : (∑ u, pay u v)=((donors G k cap v).card:ℝ) := by
    simp [pay]
  have small (v) : (∑ x, pay v x)≤(cap:ℝ) := by
    by_cases hv : k≤G.degree v ∧ (localLow G k v).card≤cap
    · have eq (x : V) : pay v x=(if x∈localLow G k v then 1 else 0) := by simp [pay,donors,hv.1,hv.2]
      simp_rw [eq]
      simpa [←sum_filter] using (show ((localLow G k v).card:ℝ)≤cap by exact_mod_cast hv.2)
    · have eq (x : V) : pay v x=0 := by
        have off : v∉donors G k cap x := fun h => hv ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩
        simp [pay,off]
      simp [eq]
  have final (v) : target≤nextCharge (firstCharge G q) pay v := by
    rw [nextCharge,incoming]
    by_cases hv : k≤G.degree v
    · have mass := high v hv
      have spent := small v
      linarith [Nat.cast_nonneg (α:=ℝ) (donors G k cap v).card]
    · have eq (x) : pay v x=0 := by simp [pay,donors,hv]
      simp only [eq,sum_const_zero,sub_zero]
      linarith only [low v (by omega),first_nonnegative G q hq v]
  have sum := sum_le_sum (s:=univ) (fun v _ => final v)
  rw [sum_const,card_univ,nsmul_eq_mul,total_preserved,firstCharge,total_preserved,mul_comm] at sum
  exact sum

end Overfull.CriticalDischarging
