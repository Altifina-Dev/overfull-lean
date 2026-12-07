import Overfull.V64EdgeDivision

/-! Changing one copy on each edge of an alternating trail makes exactly
the prescribed endpoint corrections. Closed trails contribute both ends. -/

namespace Overfull.V64.Marking

open Finset
open scoped Classical

def signValue (b : Bool) : ℤ := if b then 1 else -1

def alternatingMark (start : Bool) : ℕ → Bool
  | 0 => start
  | n+1 => !(alternatingMark start n)

private theorem alternatingMark_neg (b : Bool) (i : ℕ) :
    alternatingMark (!b) i = !(alternatingMark b i) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [alternatingMark, ih]

theorem alternatingMark_even (b : Bool) (i : ℕ) : alternatingMark b (2*i) = b := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show 2*(i+1) = 2*i+1+1 by omega]
    simp [alternatingMark, ih]

theorem alternatingMark_odd (b : Bool) (i : ℕ) : alternatingMark b (2*i+1) = !b := by
  rw [alternatingMark, alternatingMark_even]

theorem bundle_transfer_delta (q : ℕ) (pos : 0 < q) (mark : Bool) :
    (firstCount q mark true : ℤ) - firstCount q mark false = signValue mark := by
  cases mark <;> simp [firstCount, signValue]
  omega

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The first group's total signed degree change on a selected edge set. -/
noncomputable def transferAt (q : Sym2 V → ℕ) (σ : Sym2 V → Bool) (x : V)
    (e : Sym2 V) : ℤ :=
  if x ∈ e then (firstCount (q e) (σ e) true : ℤ) - firstCount (q e) (σ e) false else 0

theorem alternating_transfer {u v : V} (p : G.Walk u v) (q : Sym2 V → ℕ) (σ : Sym2 V → Bool)
    (start : Bool) (x : V) (simple : p.edges.Nodup) (pos : ∀ e ∈ p.edges, 0 < q e)
    (marks : ∀ (i : ℕ) (hi : i < p.edges.length), σ p.edges[i] = alternatingMark start i) :
    (∑ e ∈ p.edges.toFinset, transferAt q σ x e) =
      (if x = u then signValue start else 0) -
        (if x = v then signValue (alternatingMark start p.length) else 0) := by
  induction p generalizing start with
  | nil => simp [alternatingMark]
  | @cons u w v h p ih =>
    have simple' : s(u,w) ∉ p.edges ∧ p.edges.Nodup := by
      simpa only [SimpleGraph.Walk.edges_cons, List.nodup_cons] using simple
    have mark := marks 0 (by simp)
    change σ s(u,w) = start at mark
    have tail (i : ℕ) (hi : i < p.edges.length) : σ p.edges[i] = alternatingMark (!start) i := by
      have h' := marks (i+1) (by simp only [SimpleGraph.Walk.edges_cons, List.length_cons]; omega)
      simpa only [SimpleGraph.Walk.edges_cons, List.getElem_cons_succ, alternatingMark,
        alternatingMark_neg] using h'
    have rest := ih (!start) simple'.2 (fun e he => pos e (List.mem_cons_of_mem _ he)) tail
    have first : transferAt q σ x s(u,w) =
        (if x = u then signValue start else 0) + (if x = w then signValue start else 0) := by
      have δ := bundle_transfer_delta _ (pos s(u,w) (List.mem_cons_self ..)) (σ s(u,w))
      unfold transferAt
      rw [δ, mark]
      simp only [Sym2.mem_iff]
      have neq := h.ne
      split_ifs <;> grind
    have nodup : s(u,w) ∉ p.edges.toFinset := fun hmem => simple'.1 (List.mem_toFinset.mp hmem)
    have neg : signValue (!start) = -signValue start := by cases start <;> decide
    rw [SimpleGraph.Walk.edges_cons, List.toFinset_cons, sum_insert nodup, first, rest]
    rw [SimpleGraph.Walk.length_cons, alternatingMark, alternatingMark_neg, neg]
    split_ifs <;> ring

end Overfull.V64.Marking
