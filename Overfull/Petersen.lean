import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

namespace Overfull.Petersen

/-- The five outer vertices and the five inner vertices have the same index set. -/
abbrev Index := Fin 5

/-- A nonspoke edge with index `i` runs from `i` to `i+1` on the outer cycle,
or from `i` to `i+2` on the inner cycle. All spoke copies join equal indices.
The three functions count the edges of each type belonging to one matching. -/
structure PerfectMatching (outer inner spoke : Index → ℕ) : Prop where
  atOuter : ∀ i, outer i + outer (i + 4) + spoke i = 1
  atInner : ∀ i, inner i + inner (i + 3) + spoke i = 1

/-- Add the edge counts on a five-cycle or the five spoke bundles. -/
def total (f : Index → ℕ) : ℕ := f 0 + f 1 + f 2 + f 3 + f 4

/-- A perfect matching uses one spoke and four nonspoke edges, or all five spokes. -/
theorem perfectMatching_counts {outer inner spoke : Index → ℕ}
    (h : PerfectMatching outer inner spoke) :
    (total spoke = 1 ∧ total outer + total inner = 4) ∨
    (total spoke = 5 ∧ total outer + total inner = 0) := by
  have outer0 : outer 0 + outer 4 + spoke 0 = 1 := h.atOuter 0
  have outer1 : outer 1 + outer 0 + spoke 1 = 1 := h.atOuter 1
  have outer2 : outer 2 + outer 1 + spoke 2 = 1 := h.atOuter 2
  have outer3 : outer 3 + outer 2 + spoke 3 = 1 := h.atOuter 3
  have outer4 : outer 4 + outer 3 + spoke 4 = 1 := h.atOuter 4
  have inner0 : inner 0 + inner 3 + spoke 0 = 1 := h.atInner 0
  have inner1 : inner 1 + inner 4 + spoke 1 = 1 := h.atInner 1
  have inner2 : inner 2 + inner 0 + spoke 2 = 1 := h.atInner 2
  have inner3 : inner 3 + inner 1 + spoke 3 = 1 := h.atInner 3
  have inner4 : inner 4 + inner 2 + spoke 4 = 1 := h.atInner 4
  -- Count incidences separately around each five-cycle.
  have cycleSums : 2 * total outer + total spoke = 5 ∧
      2 * total inner + total spoke = 5 := by
    unfold total
    omega
  suffices threeSpokes : total spoke ≠ 3 by omega
  intro hthree
  have hone : total outer = 1 := by omega
  have used : outer 0 = 1 ∨ outer 1 = 1 ∨ outer 2 = 1 ∨
      outer 3 = 1 ∨ outer 4 = 1 := by
    clear * - hone
    unfold total at hone
    omega
  -- With three spokes the remaining two indices must be joined on both cycles.
  -- The five possible outer edges are all absent from the inner cycle.
  unfold total at cycleSums hthree hone
  rcases used with h | h | h | h | h <;> omega

/-- An assignment of colors to each individual edge of the weighted Petersen graph.
The graph has ten nonspoke edges and `copies` distinguishable spokes at each index. -/
structure Coloring (copies colors : ℕ) where
  outer : Index → Fin colors
  inner : Index → Fin colors
  spoke : Index → Fin copies → Fin colors

namespace Coloring

variable {copies colors : ℕ} (K : Coloring copies colors)

private def hit {n : ℕ} (a c : Fin n) : ℕ := if a = c then 1 else 0

@[simp] private theorem sum_hit {n : ℕ} (a : Fin n) : (∑ c : Fin n, hit a c) = 1 := by
  simp [hit]

def outerCount (c : Fin colors) (i : Index) := hit (K.outer i) c
def innerCount (c : Fin colors) (i : Index) := hit (K.inner i) c
def spokeCount (c : Fin colors) (i : Index) := ∑ j, hit (K.spoke i j) c

/-- At either endpoint of each spoke bundle, at most one incident edge has color `c`. -/
def IsProper : Prop := ∀ (c : Fin colors) (i : Index),
  (K.outerCount c i + K.outerCount c (i + 4) + K.spokeCount c i ≤ 1) ∧
  (K.innerCount c i + K.innerCount c (i + 3) + K.spokeCount c i ≤ 1)

private theorem sum_spokeCount (i : Index) : (∑ c, K.spokeCount c i) = copies := by
  unfold spokeCount
  rw [Finset.sum_comm]
  simp

/-- Each of the ten nonspoke edges has one assigned color. -/
private theorem ten_nonspokes :
    (∑ c, (total (K.outerCount c) + total (K.innerCount c))) = 10 := by
  simp [total, outerCount, innerCount, Finset.sum_add_distrib]

/-- No partition of the edges of the weighted Petersen graph into perfect matchings exists. -/
theorem noFactorization :
    ¬ ∀ c, PerfectMatching (K.outerCount c) (K.innerCount c) (K.spokeCount c) := by
  intro h
  have hdiv : 4 ∣ ∑ c, (total (K.outerCount c) + total (K.innerCount c)) := by
    apply Finset.dvd_sum
    intro c _
    obtain ⟨_, hc⟩ | ⟨_, hc⟩ := perfectMatching_counts (h c)
    · simp [hc]
    · simp [hc]
  rw [K.ten_nonspokes] at hdiv
  omega

private theorem all_one {n : ℕ} (f : Fin n → ℕ) (hle : ∀ c, f c ≤ 1)
    (hsum : (∑ c, f c) = n) (c : Fin n) : f c = 1 := by
  by_contra hc
  have hlt : (∑ i, f i) < ∑ _ : Fin n, (1 : ℕ) := by
    apply Finset.sum_lt_sum (fun i _ => hle i)
    exact ⟨c, Finset.mem_univ c, lt_of_le_of_ne (hle c) hc⟩
  simp [hsum] at hlt

/-- With `copies` parallel edges at each spoke the graph has degree `copies + 2`.
It admits no proper edge coloring using this many colors. -/
theorem noDegreeColoring (K : Coloring copies (copies + 2)) : ¬ K.IsProper := by
  intro hp
  apply K.noFactorization
  intro c
  constructor
  · intro i
    apply all_one _ (fun a => (hp a i).1) _ c
    simp [Finset.sum_add_distrib, outerCount, K.sum_spokeCount, Nat.add_comm]
  · intro i
    apply all_one _ (fun a => (hp a i).2) _ c
    simp [Finset.sum_add_distrib, innerCount, K.sum_spokeCount, Nat.add_comm]

end Coloring
end Overfull.Petersen
