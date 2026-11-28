import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Prod
import Overfull.Thresholds

/-! Cut identities in the graph with private leaves (§2.2 and §3.1).
Each member of a finite edge type has a pair of ends. Thus the counts also
apply when different edges have the same two ends. -/

namespace Overfull.Cuts

variable {V E : Type*} [DecidableEq V] [Fintype E]

private def hit (S : Finset V) (v : V) : ℤ := if v ∈ S then 1 else 0

private def crosses (S : Finset V) (p : V × V) : ℤ :=
  if p.1 ∈ S then (if p.2 ∈ S then 0 else 1)
  else (if p.2 ∈ S then 1 else 0)

def internalEdges (ends : E → V × V) (S : Finset V) : ℤ :=
  ∑ e, if (ends e).1 ∈ S ∧ (ends e).2 ∈ S then 1 else 0

def cutSize (ends : E → V × V) (S : Finset V) : ℤ := ∑ e, crosses S (ends e)

def degree (ends : E → V × V) (v : V) : ℤ :=
  ∑ e, (hit {v} (ends e).1 + hit {v} (ends e).2)

def cutDegree (ends : E → V × V) (S : Finset V) (v : V) : ℤ :=
  ∑ e, crosses S (ends e) * (hit {v} (ends e).1 + hit {v} (ends e).2)

private theorem sum_hit (S : Finset V) (x : V) :
    (∑ v ∈ S, hit {v} x) = hit S x := by
  simp [hit]

/-- Count the incidences in a vertex set by whether the other end is inside. -/
theorem sum_degree (ends : E → V × V) (S : Finset V) :
    ∑ v ∈ S, degree ends v = cutSize ends S + 2 * internalEdges ends S := by
  unfold degree cutSize internalEdges
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_add_distrib, sum_hit, sum_hit]
  by_cases h : (ends e).1 ∈ S <;> by_cases h' : (ends e).2 ∈ S <;>
    simp [hit, crosses, h, h']

/-- All vertices of the set have degree d after the private leaves are added.
The identity is the cut-capacity calculation of Corollary 3.2. -/
theorem regular_cut (ends : E → V × V) (S : Finset V) (d : ℤ)
    (reg : ∀ v ∈ S, degree ends v = d) :
    cutSize ends S = d * S.card - 2 * internalEdges ends S := by
  have h := sum_degree ends S
  have hd : (∑ v ∈ S, degree ends v) = d * S.card := by
    calc
      _ = ∑ _v ∈ S, d := Finset.sum_congr rfl reg
      _ = _ := by simp [mul_comm]
  omega

/-- If S has odd size, its interior is overfull exactly when its cut is small. -/
theorem odd_overfull_iff (ends : E → V × V) (S : Finset V) (d : ℤ)
    (odd : S.card % 2 = 1) (reg : ∀ v ∈ S, degree ends v = d) :
    d * (↑(S.card / 2) : ℤ) < internalEdges ends S ↔ cutSize ends S < d := by
  have hsize : (S.card : ℤ) = 2 * (↑(S.card / 2) : ℤ) + 1 := by omega
  rw [regular_cut ends S d reg, hsize]
  constructor <;> intro h <;> nlinarith

def toggle (S : Finset V) (v : V) : Finset V := if v ∈ S then S.erase v else insert v S

theorem cut_toggle (ends : E → V × V) (loopless : ∀ e, (ends e).1 ≠ (ends e).2)
    (S : Finset V) (v : V) :
    cutSize ends (toggle S v) = cutSize ends S + degree ends v - 2 * cutDegree ends S v := by
  unfold cutSize degree cutDegree
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  obtain ⟨x, y, hh⟩ : ∃ x y, ends e = (x, y) := ⟨_, _, rfl⟩
  have hxy : x ≠ y := by simpa [hh] using loopless e
  rw [hh]
  by_cases hx : x = v <;> by_cases hy : y = v <;>
    by_cases hm : v ∈ S <;> by_cases ha : x ∈ S <;> by_cases hb : y ∈ S <;>
    simp_all [toggle, crosses, hit]

/-- The even-cut forbidden-part inequality (4.1) at every original vertex.
Toggling that vertex turns the set into an odd set of original vertices. -/
theorem even_cut_dominates (ends : E → V × V)
    (loopless : ∀ e, (ends e).1 ≠ (ends e).2) (orig : Finset V) (d : ℤ)
    (reg : ∀ v ∈ orig, degree ends v = d)
    (noOverfull : ∀ T ⊆ orig, T.card % 2 = 1 →
      internalEdges ends T ≤ d * (↑(T.card / 2) : ℤ))
    (S : Finset V) (hs : S ⊆ orig) (even : S.card % 2 = 0) (v : V) (hv : v ∈ orig) :
    2 * cutDegree ends S v ≤ cutSize ends S := by
  have hsub : toggle S v ⊆ orig := by
    by_cases h : v ∈ S
    · simpa [toggle, h] using (Finset.erase_subset v S).trans hs
    · simpa [toggle,h] using (Finset.insert_subset hv hs)
  have hodd : (toggle S v).card % 2 = 1 := by
    by_cases h : v ∈ S
    · have hp := Finset.card_pos.mpr ⟨v,h⟩
      simp [toggle,h,Finset.card_erase_of_mem h]
      omega
    · simp [toggle,h,Finset.card_insert_of_notMem h]
      omega
  have hcut : d ≤ cutSize ends (toggle S v) := by
    by_contra! h
    exact (not_lt_of_ge (noOverfull _ hsub hodd))
      ((odd_overfull_iff ends _ d hodd (fun w hw => reg w (hsub hw))).mpr h)
  rw [cut_toggle ends loopless, reg v hv] at hcut
  omega

/-- Subtracting twice the marked incidences from a cut is the difference
of the cuts of the two disjoint subsets. -/
theorem signed_cut (ends : E → V × V) {Y S : Finset V} (sub : Y ⊆ S) :
    cutSize ends S - 2 * ∑ v ∈ Y, cutDegree ends S v =
      cutSize ends (S \ Y) - cutSize ends Y := by
  unfold cutSize cutDegree
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_hit, sum_hit]
  by_cases h₁ : (ends e).1 ∈ Y <;> by_cases h₂ : (ends e).2 ∈ Y <;>
    by_cases h₃ : (ends e).1 ∈ S <;> by_cases h₄ : (ends e).2 ∈ S <;>
    simp_all [hit, crosses, Finset.mem_sdiff, Finset.subset_iff]

/-- Simplicity bounds the number of internal edges by counting both orders
of their distinct endpoints. -/
theorem internalEdges_le (ends : E → V × V) (T : Finset V)
    (loopless : ∀ e, (ends e).1 ≠ (ends e).2)
    (simple : ∀ e f, ends e = ends f ∨ ends e = (ends f).swap → e = f) :
    2 * internalEdges ends T ≤ (T.card : ℤ) * (T.card - 1 : ℤ) := by
  classical
  let inside := (Finset.univ : Finset E).filter fun e => (ends e).1 ∈ T ∧ (ends e).2 ∈ T
  let orient : E × Bool → V × V := fun (e,b) => if b then (ends e).swap else ends e
  have mapIn : Set.MapsTo orient (↑(inside ×ˢ (Finset.univ : Finset Bool))) (↑T.offDiag) := by
    rintro ⟨e,b⟩ h
    have hi : (ends e).1 ∈ T ∧ (ends e).2 ∈ T :=
      (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
    cases b <;> simp [orient, hi, loopless e, Ne.symm (loopless e)]
  have inj : Function.Injective orient := by
    rintro ⟨e,b⟩ ⟨f,c⟩ h
    have eqEdge : e = f := by
      apply simple
      cases b <;> cases c <;> simp [orient] at h <;> grind [Prod.swap_swap]
    subst f
    cases b <;> cases c
    · rfl
    · exact False.elim (loopless e (congrArg Prod.fst h))
    · exact False.elim (loopless e (congrArg Prod.fst h).symm)
    · rfl
  have h := Finset.card_le_card_of_injOn orient mapIn inj.injOn
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.offDiag_card] at h
  have hc : internalEdges ends T = (inside.card : ℤ) := by simp [internalEdges, inside]
  rw [hc]
  have hmul : T.card ≤ T.card * T.card := Nat.le_mul_self _
  have hi : ((inside.card * 2 : ℕ) : ℤ) ≤ ((T.card * T.card - T.card : ℕ) : ℤ) := by
    exact_mod_cast h
  rw [Nat.cast_sub hmul, Nat.cast_mul, Nat.cast_mul] at hi
  rw [mul_sub, mul_one, mul_comm 2]
  exact hi

/-- The graph inequality (4.4), including Lemma 4.5's fifth part.
The marked original vertices are counted by `Y`. Each marked private leaf
costs at most two in the signed cut. -/
theorem positive_slack_of_small_part (ends : E → V × V) {Y S : Finset V} (sub : Y ⊆ S)
    (loopless : ∀ e, (ends e).1 ≠ (ends e).2)
    (simple : ∀ e f, ends e = ends f ∨ ends e = (ends f).swap → e = f)
    (d : ℤ) (reg : ∀ v ∈ S, degree ends v = d)
    (size : 12 < S.card) (bound : (S.card : ℤ) ≤ d)
    (leaves : ℕ) (marked : Y.card + leaves ≤ 3) :
    0 < cutSize ends S - 2 * ∑ v ∈ Y, cutDegree ends S v - 2 * leaves := by
  have hcard := Finset.card_sdiff_add_card_eq_card sub
  have hs : ((S \ Y).card : ℤ) = (S.card : ℤ) - Y.card := by omega
  have hsimple := internalEdges_le ends (S \ Y) loopless simple
  rw [hs] at hsimple
  have hn : 0 ≤ internalEdges ends Y := by
    unfold internalEdges
    apply Finset.sum_nonneg
    intro e _
    split <;> omega
  rw [signed_cut ends sub, regular_cut ends _ d (fun v h => reg v (Finset.mem_sdiff.mp h).1),
    regular_cut ends Y d (fun v h => reg v (sub h)), hs]
  have h := Overfull.boundary_slack_pos (by exact_mod_cast size) bound
    (Int.natCast_nonneg Y.card) (Int.natCast_nonneg leaves) (by exact_mod_cast marked) hsimple hn
  convert h using 1
  ring

end Overfull.Cuts
