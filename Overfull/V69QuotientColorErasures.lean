import Overfull.V69QuotientColorRounds
import Overfull.V69IntervalCapacity

/-! Initial erasures in the binary coloring procedure. At a fixed vertex
the distinct partners use distinct rounds. The other endpoint's forbidden
colors contribute exactly the partner load estimated by relocation. -/

namespace Overfull.V69.QuotientColor

open Finset Cover Intervals

variable {n s : ℕ} (L : Runs (Row n))

def lost (r : ℕ) (pos : Fin n → Fin s) (ν : Pair n → ℕ) (p : Pair n) :=
  ∑ i ∈ assigned r pos ν p, if free p (atColor L i) then 0 else 1

theorem lost_le {r : ℕ} (pos : Fin n → Fin s) (ν : Pair n → ℕ) (p : Pair n) :
    lost L r pos ν p ≤ ν p := calc
  _ ≤ ∑ _i ∈ assigned r pos ν p, 1 := sum_le_sum fun _ _ => by split <;> omega
  _ = _ := by simp [assigned]

theorem loss_windows {r : ℕ} (pos : Fin n → Fin s) (ν : Pair n → ℕ)
    (fits : s*r ≤ width L) (a b : Fin n) (cap : ν s(a,b) ≤ r) :
    lost L r pos ν s(a,b) ≤
      roundLoads L r s a (pos a+pos b) + roundLoads L r s b (pos a+pos b) := by
  let j := pos a+pos b
  let lo := j.val*r
  let f (u : Fin n) (i : ℕ) := if touches u (atColor L i) then 1 else 0
  have inside : lo+r ≤ width L := (Nat.succ_mul j.val r ▸ Nat.mul_le_mul_right r j.isLt).trans fits
  have win (u : Fin n) : roundLoads L r s u j = ∑ i ∈ Ico lo (lo+r), f u i := window_sum L _ inside
  rw [win a,win b,←sum_add_distrib]
  calc
    _ ≤ ∑ i ∈ Ico lo (lo+ν s(a,b)), (f a i+f b i) := by
      apply sum_le_sum
      intro i _
      have h := free_pair a b (atColor L i)
      cases ha : touches a (atColor L i) <;> cases hb : touches b (atColor L i) <;> simp_all [f]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega)) (by simp)

theorem loss_degree (μ : Pair n → ℕ) (U : Finset (Fin n)) (r : ℕ)
    (pos : Fin n → Fin s) (inj : Set.InjOn pos U)
    (cap : ∀ a ∈ U, ∀ b ∈ U, μ s(a,b) ≤ r) (fits : s*r ≤ width L) (a : Fin n) :
    toSet (lost L r pos (innerWeights μ U)) a univ ≤
      mass (fun M => if touches a M then 1 else 0) L +
        load (fun b : U => roundLoads L r s b.val) (fun b : U => pos b.val) (pos a) := by
  let ν := innerWeights μ U
  have drop : (∑ b ∈ U, lost L r pos ν s(a,b)) = toSet (lost L r pos ν) a univ := by
    apply sum_subset (subset_univ _)
    intro b _ hb
    exact Nat.eq_zero_of_le_zero ((lost_le L pos ν s(a,b)).trans (by simp [ν,inner_mk,hb]))
  have inj' : Set.InjOn (fun b => pos a+pos b) U := fun _ h _ h' eq => inj h h' (add_left_cancel eq)
  have own : (∑ b ∈ U, roundLoads L r s a (pos a+pos b)) ≤ mass (fun M => if touches a M then 1 else 0) L := calc
    _ = ∑ j ∈ U.image (fun b => pos a+pos b), roundLoads L r s a j := (sum_image inj').symm
    _ ≤ ∑ j, roundLoads L r s a j := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
    _ ≤ _ := rounds_le_total L fits a
  have partner : (∑ b ∈ U, roundLoads L r s b (pos a+pos b)) =
      load (fun b : U => roundLoads L r s b.val) (fun b : U => pos b.val) (pos a) :=
    (sum_attach U _).symm.trans (by simp [load])
  rw [←drop]
  calc
    _ ≤ ∑ b ∈ U, (roundLoads L r s a (pos a+pos b)+roundLoads L r s b (pos a+pos b)) :=
      sum_le_sum fun b _ => loss_windows L pos ν fits a b (inner_le μ U cap _)
    _ ≤ _ := by rw [sum_add_distrib,partner]; omega

end Overfull.V69.QuotientColor
