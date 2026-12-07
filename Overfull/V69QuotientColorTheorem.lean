import Overfull.V69QuotientColorAlgorithmOutput
import Overfull.V69QuotientColorAlgorithmSearch
import Overfull.V69QuotientColorAlgorithmPositionWork
import Overfull.V69QuotientColorExtend

/-! Theorem 13.5. The executable takes binary multiplicities on unordered pairs.
Its fixed integer parameter is chosen once from c. Both branches return positive binary
repetition counts of support matchings. -/

namespace Overfull.V69.QuotientColor

open Finset Cover Intervals Extraction Overfull.V64

/-- Decide and construct a coloring with at most D colors. This program only takes the
weight table, the vertex subset, and integer parameters as input. -/
def solve {n : ℕ} (μ : Pair n → ℕ) (D r k : ℕ) (A : Finset (Fin n)) :
    Option (Runs (Row n)) :=
  if cutoff k A.card*r ≤ D then
    let S := enlarged μ D k A
    (starColor μ S D).map (extendStar μ D r k S)
  else
    (BoundedOrder.color μ D).map positiveRows

/-- For fixed h and k this is polynomial in n, independently of the size of D. -/
def outputBound (n h k : ℕ) :=
  2^((h+cutoff k h)*(h+cutoff k h)) + listBound (n*n) (coverBound k h)+1+3*n*n

variable {n : ℕ} {E : Type*} [Fintype E] (G : Multigraph (Fin n) E)
variable (μ : Pair n → ℕ) (weights : ∀ p, μ p = (G.bundle p).card)

include weights in
theorem solve_spec (A : Finset (Fin n)) {h k D r : ℕ} {c : ℝ} (ha : A.card ≤ h)
    (hc : 0 < c) (hk : 0 < k) (tune : 100 < (k : ℝ)*c) (hr : 0 < r) (hD : 0 < D)
    (degree : G.maxDegree ≤ D) (outer : ((Aᶜ.card : ℕ) : ℝ) ≤ (1-c)*D/r)
    (mult : ∀ u ∉ A, ∀ v ∉ A, u ≠ v → G.multiplicity u v ≤ r) :
    match solve μ D r k A with
    | none => ¬G.Colorable D
    | some L => G.Colorable D ∧ Certificate G μ D L ∧ L.length ≤ outputBound n h k := by
  have deg (u) : toSet μ u univ ≤ D := by
    have row : toSet μ u univ = G.degree u := by
      simpa [toSet,weights,G.bundle_mk,Multigraph.multiplicity] using
        WeightedPartition.sum_multiplicity G u
    exact row.trans_le ((G.degree_le_maxDegree u).trans degree)
  have cap (u) (hu : u ∉ A) (v) (hv : v ∉ A) : μ s(u,v) ≤ r := by
    rw [weights,G.bundle_mk]
    change G.multiplicity u v ≤ r
    by_cases same : u = v
    · subst v; simp [G.multiplicity_self]
    · exact mult u hu v hv same
  unfold solve
  by_cases large : cutoff k A.card*r ≤ D
  · rw [ite_eq_left large]
    let S := enlarged μ D k A
    have b : ExtensionBounds μ D r k S := large_bounds μ A hk tune hr hD outer deg cap large
    have fits : S.card ≤ coverBound k h := (enlarged_bound μ A hD deg).trans (coverBound_mono k ha)
    have star := starColor_spec G μ weights S D deg
    change match (starColor μ S D).map (extendStar μ D r k S) with
      | none => ¬G.Colorable D
      | some L => G.Colorable D ∧ Certificate G μ D L ∧ L.length ≤ outputBound n h k
    cases found : starColor μ S D with
    | none => simpa [found] using star
    | some L =>
      rw [found] at star
      obtain ⟨pos,model⟩ := extendStar_spec μ D r k S L hD hk b star.1 star.2
      refine ⟨(model_iff_color G μ weights D).mp ⟨_,model⟩,
        certificate_of_model G μ weights pos model,?_⟩
      have len := (star_length μ S found).trans (listBound_mono le_rfl fits)
      apply (extendStar_length μ D r k S L).trans
      exact Nat.add_le_add_right (Nat.add_le_add_right (len.trans (Nat.le_add_left ..)) _) _
  · rw [ite_eq_right large]
    have order := small_order A hc hr ha outer large
    have dec := BoundedOrder.color_isSome_iff μ G weights D
    cases found : BoundedOrder.color μ D with
    | none => simpa [found] using dec
    | some L =>
      refine ⟨dec.mp (by simp [found]),small_certificate G μ weights found,?_⟩
      apply (List.length_filter_le ..).trans
      have len := bounded_order_length μ found order
      unfold outputBound
      omega

include weights in
theorem solve_isSome_iff (A : Finset (Fin n)) {k D r : ℕ} {c : ℝ}
    (hc : 0 < c) (hk : 0 < k) (tune : 100 < (k : ℝ)*c) (hr : 0 < r) (hD : 0 < D)
    (degree : G.maxDegree ≤ D) (outer : ((Aᶜ.card : ℕ) : ℝ) ≤ (1-c)*D/r)
    (mult : ∀ u ∉ A, ∀ v ∉ A, u ≠ v → G.multiplicity u v ≤ r) :
    (solve μ D r k A).isSome ↔ G.Colorable D := by
  have out := solve_spec G μ weights A le_rfl hc hk tune hr hD degree outer mult
  cases found : solve μ D r k A with
  | none => simpa [found] using out
  | some L =>
    rw [found] at out
    simp [out.1]

/-- Fixed-parameter statement of Theorem 13.5, with a returned matching certificate and
an explicit polynomial bound on its number of runs. The parameter k is uniform in the
order, multiplicities and color bound. -/
theorem quotient_coloring (h : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ k : ℕ, ∀ {n : ℕ} {E : Type*} [Fintype E] (G : Multigraph (Fin n) E)
      (μ : Pair n → ℕ), (∀ p, μ p = (G.bundle p).card) → ∀ A : Finset (Fin n), A.card ≤ h →
      ∀ D r : ℕ, 0 < D → 0 < r → G.maxDegree ≤ D → ((Aᶜ.card : ℕ) : ℝ) ≤ (1-c)*D/r →
      (∀ u ∉ A, ∀ v ∉ A, u ≠ v → G.multiplicity u v ≤ r) →
      ((solve μ D r k A).isSome ↔ G.Colorable D) ∧
      ∀ L, solve μ D r k A = some L → Certificate G μ D L ∧ L.length ≤ outputBound n h k := by
  obtain ⟨k,hk,tune⟩ := exists_parameter hc
  refine ⟨k,?_⟩
  intro n E _ G μ w A ha D r hD hr degree outer mult
  refine ⟨solve_isSome_iff G μ w A hc hk tune hr hD degree outer mult,fun L found => ?_⟩
  have spec := solve_spec G μ w A ha hc hk tune hr hD degree outer mult
  rw [found] at spec
  exact spec.2

end Overfull.V69.QuotientColor
