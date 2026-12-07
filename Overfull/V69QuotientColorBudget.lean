import Overfull.V69QuotientColorPositions
import Overfull.V69QuotientColorErasures
import Overfull.V69QuotientColorReserve
import Overfull.V69QuotientColorAlgorithmBounds

/-! Sufficient reserve capacity for every positive deficit after the
initial placements. All inequalities refer to the actual color rows. -/

namespace Overfull.V69.QuotientColor

open Finset Cover Intervals

variable {n : ℕ}

theorem enough_reserve (μ : Pair n → ℕ) (D r k : ℕ) (S : Finset (Fin n)) (front reserve : Runs (Row n))
    (pD : 0 < D) (pk : 0 < k) (B : ExtensionBounds μ D r k S)
    (wf : slots k S*r ≤ width front) (wr : width reserve = D-slots k S*r)
    (copies_eq : ∀ p, copies p front+copies p reserve = starWeights μ S p) :
    let pos := positions k D r S front
    let need := lost front r pos (innerWeights μ Sᶜ)
    ∀ a b, 0 < need s(a,b) → need s(a,b)+budget reserve need a+budget reserve need b ≤ width reserve := by
  let U := Sᶜ
  let s := slots k S
  let pos := positions k D r S front
  let ν := innerWeights μ U
  let need := lost front r pos ν
  let own (u : Fin n) := mass (fun M => if touches u M then 1 else 0) front
  have full (u : Fin n) (hu : u ∈ U) :
      (∑ v, copies s(u,v) front)+(∑ v, copies s(u,v) reserve) = toSet μ u S := by
    rw [←sum_add_distrib,sum_congr rfl fun v _ => copies_eq s(u,v)]
    exact star_degree_outside μ S u (mem_compl.mp hu)
  have fbound (u) (hu : u ∈ U) : own u ≤ toSet μ u S :=
    (touch_mass_le_sum u front).trans ((Nat.le_add_right _ _).trans_eq (full u hu))
  have T : ∑ u ∈ U, own u ≤ S.card*D := (sum_le_sum fun u hu => fbound u hu).trans B.total
  have degree (a) (ha : a ∈ U) : k*budget reserve need a ≤ 4*D := by
    have d := loss_degree front μ U r pos (positions_inj k D r S front) B.cap wf a
    have loadbound := positions_load k D r S front pD wf T B.moves a ha
    have old := B.point a ha
    have ownbound := (Nat.mul_le_mul_left k (fbound a ha)).trans old
    have rbound := (Nat.mul_le_mul_left k ((Nat.le_add_left _ _).trans_eq (full a ha))).trans old
    have lower := Nat.mul_le_mul_left k d
    rw [Nat.mul_add] at lower
    change k*toSet need a univ ≤ k*own a+
      k*load (fun b : Outside S => roundLoads front r s b.val) (fun b : Outside S => pos b.val) (pos a) at lower
    change k*load (fun b : Outside S => roundLoads front r s b.val) (fun b : Outside S => pos b.val) (pos a) ≤ 2*D at loadbound
    change k*(∑ v, (copies s(a,v) reserve+need s(a,v))) ≤ 4*D
    rw [sum_add_distrib,Nat.mul_add]
    change k*(∑ v, copies s(a,v) reserve)+k*toSet need a univ ≤ 4*D
    omega
  change ∀ a b, 0 < need s(a,b) → need s(a,b)+budget reserve need a+budget reserve need b ≤ width reserve
  intro a b positive
  have cap : need s(a,b) ≤ ν s(a,b) := lost_le front pos ν _
  have both : a ∈ U ∧ b ∈ U := by
    by_contra absent
    change need s(a,b) ≤ innerWeights μ U s(a,b) at cap
    rw [inner_mk,ite_eq_right absent] at cap
    omega
  have amount := Nat.mul_le_mul_left k (cap.trans (inner_le μ U B.cap _))
  have left := degree a both.1
  have right := degree b both.2
  have total : k*r+8*D ≤ k*width reserve := wr ▸ B.reserve
  apply Nat.le_of_mul_le_mul_left _ pk
  rw [Nat.mul_add,Nat.mul_add]
  omega

end Overfull.V69.QuotientColor
