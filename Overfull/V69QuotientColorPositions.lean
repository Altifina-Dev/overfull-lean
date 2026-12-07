import Overfull.V69QuotientColorWindows

/-! Initial and improved positions for the vertices outside the enlarged
cover. Each position and load can be computed without expanding a color. -/

namespace Overfull.V69.QuotientColor

open Finset Cover Intervals

variable {n : ℕ}

def slots (k : ℕ) (S : Finset (Fin n)) := Sᶜ.card+(k*S.card+1)

instance (k : ℕ) (S : Finset (Fin n)) : NeZero (slots k S) := ⟨by unfold slots; omega⟩

abbrev Outside (S : Finset (Fin n)) := ↥(Sᶜ : Finset (Fin n))

def firstPos (k : ℕ) (S : Finset (Fin n)) (u : Outside S) : Fin (slots k S) :=
  Fin.castLE (Nat.le_add_right ..) ((Sᶜ.orderIsoOfFin rfl).symm u)

theorem first_inj (k : ℕ) (S : Finset (Fin n)) : Function.Injective (firstPos k S) := by
  intro u v eq
  apply (Sᶜ.orderIsoOfFin rfl).symm.injective
  apply Fin.ext
  exact congrArg (fun i : Fin (slots k S) => i.val) eq

def positions (k D r : ℕ) (S : Finset (Fin n)) (L : Runs (Row n)) (v : Fin n) : Fin (slots k S) :=
  if h : v ∈ Sᶜ then
    relocate (firstPos k S) (badPositions (fun u : Outside S => roundLoads L r (slots k S) u.val) (firstPos k S) D k) ⟨v,h⟩
  else 0

theorem positions_inj (k D r : ℕ) (S : Finset (Fin n)) (L : Runs (Row n)) :
    Set.InjOn (positions k D r S L) (Sᶜ : Finset (Fin n)) := by
  intro u hu v hv eq
  change u ∈ Sᶜ at hu
  change v ∈ Sᶜ at hv
  simp only [positions,dite_eq_left hu,dite_eq_left hv] at eq
  exact congrArg Subtype.val (relocate_injective _ (first_inj k S) _ eq)

theorem positions_load (k D r : ℕ) (S : Finset (Fin n)) (L : Runs (Row n))
    (pD : 0 < D) (fits : slots k S*r ≤ width L)
    (budget : ∑ u ∈ Sᶜ, mass (fun M => if touches u M then 1 else 0) L ≤ S.card*D)
    (room : k*((k*S.card)*r) ≤ D) (v : Fin n) (hv : v ∈ Sᶜ) :
    let pos := positions k D r S L
    k*load (fun b : Outside S => roundLoads L r (slots k S) b.val) (fun b : Outside S => pos b.val) (pos v) ≤ 2*D := by
  let C := fun b : Outside S => roundLoads L r (slots k S) b.val
  let p := firstPos k S
  let q := relocate p (badPositions C p D k)
  have total : ∑ b : Outside S, ∑ j, C b j ≤ S.card*D := calc
    _ ≤ ∑ b : Outside S, mass (fun M => if touches b.val M then 1 else 0) L :=
      sum_le_sum fun b _ => rounds_le_total L fits b.val
    _ ≤ _ := (sum_attach Sᶜ _).le.trans budget
  have large : Fintype.card (Outside S)+k*S.card ≤ slots k S := by
    change Fintype.card ↥(Sᶜ : Finset (Fin n))+k*S.card ≤ Sᶜ.card+(k*S.card+1)
    rw [Fintype.card_coe]
    omega
  have ok := improved_load C p (first_inj k S) pD total (fun b j => round_le L fits b.val j) large room
  have same (b : Outside S) : positions k D r S L b.val = q b := by simp [positions,b.property,q,p,C]
  have last : positions k D r S L v = q ⟨v,hv⟩ := same ⟨v,hv⟩
  change k*load C _ _ ≤ 2*D
  rw [last,funext same]
  exact ok ⟨v,hv⟩

end Overfull.V69.QuotientColor
