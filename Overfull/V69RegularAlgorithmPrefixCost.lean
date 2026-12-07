import Overfull.V69RegularAlgorithmLabelings

/-! Bound all prefixes in the executed backtracking search for Petersen
labels, including candidates that fail before reaching a full labeling. -/

namespace Overfull.V69.RegularAlgorithm

open Finset Overfull.V64 Overfull.V64.Multigraph Algorithm
variable {n : ℕ}

private instance (u v : PetersenVertex) : Decidable (PetersenAdjacent u v) := by
  unfold PetersenAdjacent
  split <;> infer_instance

def extendNames (μ : Sym2 (Fin n) → ℕ) (pool : Finset (Shore n)) (a : PetersenVertex)
    (rest : List PetersenVertex) (B : Parts n) := (pool.filter
      (fun T => ∀ b ∈ rest, T ≠ B b ∧ (0 < weightBetween μ T (B b) ↔ PetersenAdjacent a b))).image
        (fun T => Function.update B a T)

def countedNames (μ : Sym2 (Fin n) → ℕ) (pool : Finset (Shore n)) :
    List PetersenVertex → Finset (Parts n) × ℕ
  | [] => ({fun _ => ∅},0)
  | a :: rest =>
    let t := countedNames μ pool rest
    (t.1.biUnion (extendNames μ pool a rest),t.2+t.1.card*pool.card)

theorem countedNames_spec (μ : Sym2 (Fin n) → ℕ) (pool : Finset (Shore n)) {h : ℕ}
    (positive : 0 < h) (bound : pool.card ≤ h) (ws : List PetersenVertex) :
    (countedNames μ pool ws).1 = partialNames μ pool ws ∧
    (countedNames μ pool ws).1.card ≤ h^ws.length ∧
    (countedNames μ pool ws).2 ≤ ws.length*h^ws.length := by
  induction ws with
  | nil => simp [countedNames,partialNames]
  | cons a t ih =>
    let z := countedNames μ pool t
    have cap (P : Parts n) : (extendNames μ pool a t P).card ≤ pool.card :=
      card_image_le.trans (card_filter_le ..)
    have one : z.1.card*pool.card ≤ h^(t.length+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul ih.2.1 bound
    have branches : (z.1.biUnion (extendNames μ pool a t)).card ≤ z.1.card*pool.card := calc
      _ ≤ ∑ P ∈ z.1, (extendNames μ pool a t P).card := card_biUnion_le
      _ ≤ ∑ _P ∈ z.1, pool.card := sum_le_sum fun P _ => cap P
      _ = _ := by simp
    have mono : h^t.length ≤ h^(t.length+1) := Nat.pow_le_pow_right positive (by omega)
    refine ⟨?_,branches.trans one,?_⟩
    · change z.1.biUnion _ = (partialNames μ pool t).biUnion _
      rw [show z.1 = _ from ih.1]
      rfl
    · change z.2+z.1.card*pool.card ≤ (t.length+1)*h^(t.length+1)
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add (ih.2.2.trans (Nat.mul_le_mul_left _ mono)) one

theorem regular_prefix_tests (μ : Sym2 (Fin n) → ℕ) (X : Five n) (five : (outside X).card=5) :
    (countedNames μ (cells X) positions).1 = partialNames μ (cells X) positions ∧
    (countedNames μ (cells X) positions).2 ≤ 10*10^10 := by
  have cap := card_union_le (univ.image X) ((outside X).image (fun u => ({u} : Shore n)))
  have a : (univ.image X).card ≤ 5 := card_image_le.trans (by simp)
  have b : ((outside X).image (fun u => ({u} : Shore n))).card ≤ 5 := card_image_le.trans_eq five
  have bound : (cells X).card ≤ 10 := by unfold cells; omega
  have H := countedNames_spec μ (cells X) (by decide : 0 < 10) bound positions
  have len : positions.length = 10 := by decide
  exact ⟨H.1,len ▸ H.2.2⟩

end Overfull.V69.RegularAlgorithm
