import Overfull.V69ExtractionCounts

/-! Greedy extraction with binary multiplicities. At each row, the
largest feasible repetition removes that row from every later solution.
The proof keeps the whole family of possible residual solutions. -/

namespace Overfull.V69.Extraction

open Finset

variable {P M : Type*} [DecidableEq P] [DecidableEq M]
variable (col : M → Finset P) (key : P) (test : (P → ℕ) → Bool)

def mayTake (y : P → ℕ) (m : M) (t : ℕ) :=
  decide (Available col y m t) && test (drop col y m t)

def extract (y : P → ℕ) : List M → List (M × ℕ)
  | [] => []
  | m :: rest =>
    let t := Cover.maximum (mayTake col test y m) (y key)
    (m,t) :: extract (drop col y m t) rest

def counts : List (M × ℕ) → M → ℕ
  | [] => fun _ => 0
  | (m,t) :: rest => restore m t (counts rest)

variable [Fintype M] (allowed : M → Prop)

theorem extract_spec (cap : P → ℕ) (covers : ∀ m, key ∈ col m)
    (decides : ∀ y, y ≤ cap → (test y = true ↔ ∃ x, Model col allowed y x))
    (rows : List M) (y : P → ℕ) (small : y ≤ cap) (sol : ∃ x, Model col allowed y x)
    (valid : ∀ m ∈ rows, allowed m)
    (support : ∀ x, Model col allowed y x → ∀ m, 0 < x m → m ∈ rows) :
    Model col allowed y (counts (extract col key test y rows)) := by
  induction rows generalizing y with
  | nil =>
    obtain ⟨x,hx⟩ := sol
    have zero (i) : x i = 0 := by
      by_contra! h
      exact List.not_mem_nil (support x hx i (Nat.pos_of_ne_zero h))
    simpa [extract,counts,funext zero] using hx
  | cons m rest ih =>
    have good : allowed m := valid m (List.mem_cons_self ..)
    let take := mayTake col test y m
    have spec (u : ℕ) : take u = true ↔ ∃ x, Model col allowed y x ∧ u ≤ x m := by
      have remCap : drop col y m u ≤ cap := fun p => (Nat.sub_le ..).trans (small p)
      simpa only [take,mayTake,Bool.and_eq_true,decide_eq_true_eq,decides _ remCap]
        using take_iff col allowed (t := u) (y := y) good
    have zero : take 0 := by obtain ⟨x,hx⟩ := sol; exact (spec 0).mpr ⟨x,hx,Nat.zero_le _⟩
    have mono i j (ij : i ≤ j) (_ : j ≤ y key) (ok : take j) : take i := by
      obtain ⟨x,hx,hj⟩ := (spec j).mp ok
      exact (spec i).mpr ⟨x,hx,ij.trans hj⟩
    let t := Cover.maximum take (y key)
    have h := Cover.maximum_spec take (y key) zero mono
    have ok : take t = true := h.2.1
    have both : Available col y m t ∧ test (drop col y m t) = true := by
      simpa only [take,mayTake,Bool.and_eq_true,decide_eq_true_eq] using ok
    have av := both.1
    let rem := drop col y m t
    have rcap : rem ≤ cap := fun p => (Nat.sub_le ..).trans (small p)
    have residual : ∃ x, Model col allowed rem x := (decides rem rcap).mp both.2
    have remaining (x : M → ℕ) (hx : Model col allowed rem x) (i : M) (hi : 0 < x i) : i ∈ rest := by
      let z := restore m t x
      have old : Model col allowed y z := restore_model col allowed good av hx
      have zi : 0 < z i := hi.trans_le (Nat.le_add_right ..)
      rcases List.mem_cons.mp (support z old i zi) with eq | inside
      · subst i
        have mk := coefficient_le col allowed old (covers m)
        have large := h.2.2 (z m) mk ((spec _).mpr ⟨z,old,le_rfl⟩)
        have capM : x m+t ≤ t := by simpa only [z,restore,ite_true] using large
        omega
      · exact inside
    exact restore_model col allowed good av (ih rem rcap residual
      (fun i hi => valid i (List.mem_cons_of_mem _ hi)) remaining)

end Overfull.V69.Extraction
