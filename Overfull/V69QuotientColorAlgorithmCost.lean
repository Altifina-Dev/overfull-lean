import Overfull.V69QuotientColorAlgorithmChargedSearch
import Overfull.V69QuotientColorAlgorithmChargedExtension
import Overfull.V69QuotientColorTheorem
import Overfull.V69AlgorithmSparseInput
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! A single polynomial in the binary input length for the charged operations of
Theorem 13.5. The sparse input lists the vertices and pair weights, the degree bound
is binary, and the specified subset is encoded by a vertex-membership vector. -/

namespace Overfull.V69.QuotientColor.Work

open Finset Cover Intervals Overfull.V64

/-- Dispatch, vertex/weight probes for enlargement, matching-search nodes and
carry/digit slots, bounded-cover row and witness candidates, residual probes, and
run entries charged for the successful interval extension. -/
def solverCharge {n : ℕ} (μ : Pair n → ℕ) (D r k : ℕ) (A : Finset (Fin n)) :=
  if cutoff k A.card*r ≤ D then
    let S := enlarged μ D k A
    1+n*n+coverCharge μ D S +
      match starColor μ S D with
      | none => 0
      | some L => intervalCharge μ D r k S L
  else 1+orderCharge μ D

def binaryLength {n : ℕ} (edges : Algorithm.SparseInput n) (D r : ℕ) :=
  Algorithm.sparseLength edges r + D.size + n

/-- The arithmetic expression is evaluated both in the natural numbers and in the
univariate polynomial semiring. Its exponents depend only on the fixed parameters. -/
def formula {R : Type*} [CommSemiring R] (h k : ℕ) (x : R) : R :=
  let H := coverBound k h
  let m := x*x
  let rows := ((H+1 : ℕ) : R)*(m+1)^H
  let witnesses := (((3*H-1)+1 : ℕ) : R)*(x+1)^(3*H-1)
  let scan := witnesses*(1+(x+1)*(orderUnit (3*H-1) : R))
  let cover := 1+scan+(rows+rows*(1+x*(1+m+scan)))
  let b := rows+1
  let pass := b+m*(6*(b+2*m+2))+m*(b+m)+m*(b+(b+2*m))
  let lookup := m*(2*((x+((k*H : ℕ) : R)+1)*(x*(3*(b+2)))))
  let extension := rows+pass+lookup+(b+2*m)+((b+2*m)+(b+m))
  1+m+(x+1)*(orderUnit (h+cutoff k h) : R)+cover+extension

noncomputable def costPolynomial (h k : ℕ) : Polynomial ℕ := formula h k Polynomial.X

theorem polynomial_eval (h k x : ℕ) : (costPolynomial h k).eval x = formula h k x := by
  simp [costPolynomial,formula]

private theorem work_envelope (h k x : ℕ) :
    formula h k x = 1+x*x+(x+1)*orderUnit (h+cutoff k h) +
      coverMajorant x (coverBound k h) x +
      intervalMajorant x k (coverBound k h) (listBound (x*x) (coverBound k h)) := by
  simp [formula,coverMajorant,scanBound,listBound,intervalMajorant]

private theorem cover_mono {n x H b : ℕ} (nx : n ≤ x) (bx : b ≤ x) :
    coverMajorant n H b ≤ coverMajorant x H x := by
  unfold coverMajorant scanBound listBound
  gcongr

private theorem interval_mono {n x H k B : ℕ} (nx : n ≤ x) (bx : B ≤ listBound (x*x) H) :
    intervalMajorant n k H B ≤ intervalMajorant x k H (listBound (x*x) H) := by
  dsimp only [intervalMajorant]
  gcongr

/-- The charged operations of the selected branch fit the same polynomial for every
graph order, degree and multiplicity. The bound also applies to an unsuccessful search. -/
theorem solverCharge_le {n h k D r x : ℕ} (μ : Pair n → ℕ) (A : Finset (Fin n)) {c : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hD : 0 < D) (small : A.card ≤ h)
    (degree : ∀ u, toSet μ u univ ≤ D) (outside : ((Aᶜ.card : ℕ) : ℝ) ≤ (1-c)*D/r)
    (nx : n ≤ x) (bx : D.size ≤ x) :
    solverCharge μ D r k A ≤ (costPolynomial h k).eval x := by
  rw [polynomial_eval,work_envelope]
  let H := coverBound k h
  have sq := Nat.mul_le_mul nx nx
  unfold solverCharge
  split
  next large =>
    let S := enlarged μ D k A
    have sz : S.card ≤ H := (enlarged_bound μ A hD degree).trans (coverBound_mono k small)
    have cover := (coverCharge_le μ D S sz bx).trans (cover_mono nx le_rfl)
    change 1+n*n+coverCharge μ D S+(match starColor μ S D with
      | none => 0 | some L => intervalCharge μ D r k S L) ≤ _
    have head : 1+n*n+coverCharge μ D S ≤
        1+x*x+(x+1)*orderUnit (h+cutoff k h)+coverMajorant x H x :=
      Nat.add_le_add ((Nat.add_le_add_left sq _).trans (Nat.le_add_right ..)) cover
    apply Nat.add_le_add head
    cases hit : starColor μ S D with
    | none => exact Nat.zero_le _
    | some L =>
      have len := (star_length μ S hit).trans (listBound_mono sq sz)
      exact (intervalCharge_le μ D r k S L sz le_rfl).trans (interval_mono nx len)
  next bounded =>
    have order := small_order A hc hr small outside bounded
    have items := (orderCharge_le μ D order).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ bx))
    exact (Nat.add_le_add (Nat.le_add_right 1 _) items).trans
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

/-- The full decision and certificate statement with one compositional operation bound
on sparse binary input. The polynomial and the branch parameter are fixed before
quantification over all input graphs and integer data. -/
theorem quotient_coloring_cost (h : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (k : ℕ) (P : Polynomial ℕ), ∀ {n : ℕ} {E : Type*} [Fintype E]
      (G : Multigraph (Fin n) E) (edges : Algorithm.SparseInput n),
      let μ := Algorithm.readPair edges
      (∀ p, μ p = (G.bundle p).card) → ∀ A : Finset (Fin n), A.card ≤ h →
      ∀ D r : ℕ, 0 < D → 0 < r → G.maxDegree ≤ D → ((Aᶜ.card : ℕ) : ℝ) ≤ (1-c)*D/r →
      (∀ u ∉ A, ∀ v ∉ A, u ≠ v → G.multiplicity u v ≤ r) →
      ((solve μ D r k A).isSome ↔ G.Colorable D) ∧
      (∀ L, solve μ D r k A = some L → Certificate G μ D L ∧ L.length ≤ outputBound n h k) ∧
      solverCharge μ D r k A ≤ P.eval (binaryLength edges D r) := by
  obtain ⟨k,hk,tune⟩ := exists_parameter hc
  refine ⟨k,costPolynomial h k,?_⟩
  intro n E _ G edges μ weights A small D r hD hr degree outside mult
  refine ⟨solve_isSome_iff G μ weights A hc hk tune hr hD degree outside mult,?_,?_⟩
  · intro L found
    have spec := solve_spec G μ weights A small hc hk tune hr hD degree outside mult
    rw [found] at spec
    exact spec.2
  · have rows (u) : toSet μ u univ ≤ D := by
      have row : toSet μ u univ = G.degree u := by
        simpa [toSet,weights,G.bundle_mk,Multigraph.multiplicity] using
          WeightedPartition.sum_multiplicity G u
      exact row.trans_le ((G.degree_le_maxDegree u).trans degree)
    apply solverCharge_le μ A hc hr hD small rows outside
    · exact Nat.le_add_left ..
    · unfold binaryLength
      omega

end Overfull.V69.QuotientColor.Work
