import Overfull.Statements
import Overfull.Petersen

/-! The double covers by indexed matchings used in both sharpness constructions. -/

namespace Overfull
open Finset

/-- In a finite simple graph, a cover of every edge exactly twice by
`2 * d` indexed matchings implies the odd-set inequalities, even after
restriction to an arbitrary induced subgraph. -/
theorem noOverfull_of_double_matching_cover {V I : Type*} [Fintype I] [Fintype V]
    (G : SimpleGraph V) {d : ℕ} (size : Fintype.card I = 2 * d)
    (labels : G.edgeSet → Finset I) (twice : ∀ e, (labels e).card = 2)
    (proper : ∀ e f, G.lineGraph.Adj e f → Disjoint (labels e) (labels f)) :
    NoOverfull G d := by
  classical
  intro X
  let H := G.induce (X : Set V)
  let inc := (SimpleGraph.Copy.induce G (X : Set V)).toLineGraphEmbedding
  let color (e : H.edgeSet) := labels (inc e)
  let M (i : I) := univ.filter (fun e : H.edgeSet => i ∈ color e)
  let ends (e : H.edgeSet) := e.val.toFinset
  have small (i : I) : (M i).card ≤ X.card / 2 := by
    have apart : ((M i : Finset H.edgeSet) : Set H.edgeSet).PairwiseDisjoint ends := by
      intro e he f hf nef
      apply disjoint_left.mpr
      intro x xe xf
      have adj := SimpleGraph.lineGraph_adj_iff_exists.mpr
        (show e ≠ f ∧ ∃ v, v ∈ e.val ∧ v ∈ f.val from
          ⟨nef, x, Sym2.mem_toFinset.mp xe, Sym2.mem_toFinset.mp xf⟩)
      exact disjoint_left.mp (proper _ _ (inc.map_rel_iff.mpr adj)) (mem_filter.mp he).2 (mem_filter.mp hf).2
    have eq : ((M i).biUnion ends).card = (M i).card * 2 := by
      rw [card_biUnion apart]
      calc
        _ = ∑ _e ∈ M i, 2 := sum_congr rfl fun e _ =>
          Sym2.card_toFinset_of_not_isDiag _ (H.not_isDiag_of_mem_edgeSet e.property)
        _ = _ := by simp
    have bound := card_le_univ ((M i).biUnion ends)
    rw [eq] at bound
    have hn : Fintype.card (↑(X : Set V)) = X.card := Fintype.card_coe X
    omega
  have total : (∑ i, (M i).card) = Fintype.card H.edgeSet * 2 := by
    calc
      _ = ∑ i : I, ∑ e : H.edgeSet, if i ∈ color e then 1 else 0 := by
        simp only [M, Finset.card_filter]
      _ = ∑ e : H.edgeSet, (color e).card := by
        rw [sum_comm]
        apply sum_congr rfl
        intro e _
        simp
      _ = _ := by simp [color, twice]
  have bound := sum_le_sum (s := (univ : Finset I)) (fun i _ => small i)
  rw [total, sum_const, card_univ, size, nsmul_eq_mul] at bound
  change Nat.card H.edgeSet ≤ d * (X.card / 2)
  rw [Nat.card_eq_fintype_card]
  change Fintype.card H.edgeSet * 2 ≤ (2 * d) * (X.card / 2) at bound
  rw [Nat.mul_assoc] at bound
  omega

namespace Petersen.DoubleCover

/-- Five single-spoke matchings, one all-spoke matching on the first copy,
and two all-spoke matchings for each further spoke copy. -/
abbrev Row (r : ℕ) := (Index ⊕ Unit) ⊕ (Fin r × Bool)

theorem rows (r : ℕ) : Fintype.card (Row r) = 2 * (r + 3) := by
  simp [Row, Fintype.card_sum, Fintype.card_prod]
  omega

def outer {r : ℕ} : Row r → Index → ℕ
  | .inl (.inl j), i => if i = j + 1 ∨ i = j + 3 then 1 else 0
  | _, _ => 0

def inner {r : ℕ} : Row r → Index → ℕ
  | .inl (.inl j), i => if i = j + 1 ∨ i = j + 2 then 1 else 0
  | _, _ => 0

def spoke {r : ℕ} : Row r → Index → Fin (r + 1) → ℕ
  | .inl (.inl j), i, t => if i = j ∧ t = 0 then 1 else 0
  | .inl (.inr _), _, t => if t = 0 then 1 else 0
  | .inr (j,_), _, t => if t = j.succ then 1 else 0

theorem perfect {r : ℕ} (a : Row r) :
    PerfectMatching (outer a) (inner a) (fun i => ∑ t, spoke a i t) := by
  rcases a with (j | _) | ⟨j,b⟩
  · have finiteCheck : ∀ j i : Index,
        ((if i = j + 1 ∨ i = j + 3 then 1 else 0) +
         (if i + 4 = j + 1 ∨ i + 4 = j + 3 then 1 else 0) +
         (if i = j then 1 else 0) = (1 : ℕ)) ∧
        ((if i = j + 1 ∨ i = j + 2 then 1 else 0) +
         (if i + 3 = j + 1 ∨ i + 3 = j + 2 then 1 else 0) +
         (if i = j then 1 else 0) = (1 : ℕ)) := by decide
    constructor
    · intro i
      have h := (finiteCheck j i).1
      split_ifs at h <;> simp_all [outer, spoke]
    · intro i
      have h := (finiteCheck j i).2
      split_ifs at h <;> simp_all [inner, spoke]
  · constructor <;> intro i <;> simp [outer, inner, spoke]
  · constructor <;> intro i <;> simp [outer, inner, spoke]

theorem covers_cycles_twice {r : ℕ} (i : Index) :
    (∑ a : Row r, outer a i) = 2 ∧ (∑ a : Row r, inner a i) = 2 := by
  have check : ∀ i : Index,
      (∑ j : Index, if i = j + 1 ∨ i = j + 3 then 1 else 0) = (2 : ℕ) ∧
      (∑ j : Index, if i = j + 1 ∨ i = j + 2 then 1 else 0) = (2 : ℕ) := by decide
  simpa [Fintype.sum_sum_type, outer, inner] using check i

theorem covers_each_spoke_twice {r : ℕ} (i : Index) (t : Fin (r + 1)) :
    (∑ a : Row r, spoke a i t) = 2 := by
  cases t using Fin.cases with
  | zero => simp [Fintype.sum_sum_type, spoke, Fin.succ_ne_zero, Ne.symm]
  | succ j =>
    have same : univ.filter (fun x : Fin r × Bool => j = x.1) =
        ({j} : Finset (Fin r)) ×ˢ (univ : Finset Bool) := by
      ext ⟨x,b⟩
      cases b <;> simp [eq_comm]
    simp [Fintype.sum_sum_type, spoke, same]

end Petersen.DoubleCover
end Overfull
