import Overfull.V69AlgorithmWeights
import Overfull.V69BinaryMaximum
import Overfull.V64OddDensity

/-! The overfull-set subroutine of Theorem 13.1. The minimum odd-cut
operation is the cited Padberg–Rao primitive. Binary search returns the
least feasible degree, and Goldberg–Seymour then reduces the chromatic
index to one decision at the maximum degree. -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64

variable {n : ℕ}

def BinaryMinimumOddCut (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (X : Finset (Fin n)) : Prop :=
  Odd X.card ∧ ∀ Y : Finset (Fin n), Odd Y.card → rootCapacity μ D X ≤ rootCapacity μ D Y

def maximumDegree (μ : Sym2 (Fin n) → ℕ) := univ.sup (rowWeight μ)

def totalEdges (μ : Sym2 (Fin n) → ℕ) := weightBetween μ univ univ / 2

def feasibleTest (μ : Sym2 (Fin n) → ℕ) (minimum : ℕ → Finset (Fin n)) (d : ℕ) : Bool :=
  decide (maximumDegree μ ≤ d ∧ d ≤ rootCapacity μ d (minimum d))

def leastFeasible (μ : Sym2 (Fin n) → ℕ) (minimum : ℕ → Finset (Fin n)) : ℕ :=
  let m := totalEdges μ
  m - Cover.maximum (fun j => feasibleTest μ minimum (m-j)) m

def chromatic (μ : Sym2 (Fin n) → ℕ) (minimum : ℕ → Finset (Fin n)) (classOne : Unit → Bool) : ℕ :=
  let d := leastFeasible μ minimum
  if maximumDegree μ < d then d else if classOne () then d else d+1

open scoped Classical

variable {E : Type} [Fintype E] {G : Multigraph (Fin n) E}
variable {μ : Sym2 (Fin n) → ℕ} (weights : ∀ p, μ p = (G.bundle p).card)

include weights
theorem maximumDegree_eq : maximumDegree μ = G.maxDegree := congrArg (univ.sup ·) (funext (rowWeight_eq weights))
theorem totalEdges_eq : totalEdges μ = Fintype.card E := by
  simp only [totalEdges,weightBetween_self weights,G.inducedEdgeCount_univ]
  omega

variable {minimum : ℕ → Finset (Fin n)} (oracle : ∀ d, G.maxDegree ≤ d → BinaryMinimumOddCut μ d (minimum d))
include oracle

theorem feasibleTest_iff (d : ℕ) : feasibleTest μ minimum d ↔ G.Feasible d := by
  rw [feasibleTest,decide_eq_true_eq,maximumDegree_eq weights]
  constructor
  · rintro ⟨max,ok⟩
    have deg (v : Fin n) : G.degree v ≤ d := (le_sup (mem_univ v)).trans max
    refine ⟨deg,?_⟩
    intro Y odd
    have lower := (oracle d max).2 Y odd
    have eq := rootCapacity_less_iff weights deg odd
    omega
  · rintro ⟨deg,odd⟩
    have max : G.maxDegree ≤ d := Finset.sup_le fun v _ => deg v
    refine ⟨max,?_⟩
    have o := (oracle d max).1
    have eq := rootCapacity_less_iff weights deg o
    have inside := odd _ o
    omega

omit weights oracle in
theorem feasible_degree_iff (d : ℕ) : G.Feasible d ↔ max G.maxDegree ⌈G.oddDensity⌉₊ ≤ d := by
  rw [max_le_iff,Nat.ceil_le,G.oddDensity_le_iff]
  exact ⟨fun h => ⟨Finset.sup_le (fun v _ => h.1 v),h.2⟩,
    fun h => ⟨fun v => (le_sup (mem_univ v)).trans h.1,h.2⟩⟩

theorem leastFeasible_eq : leastFeasible μ minimum = max G.maxDegree ⌈G.oddDensity⌉₊ := by
  let m := totalEdges μ
  let b := max G.maxDegree ⌈G.oddDensity⌉₊
  let test (j : ℕ) := feasibleTest μ minimum (m-j)
  have iff (j) : test j = true ↔ b ≤ m-j := (feasibleTest_iff weights oracle _).trans (feasible_degree_iff _)
  have color : G.Colorable (Fintype.card E) :=
    ⟨Fintype.equivFin E,fun {_ e f} _ _ h => (Fintype.equivFin E).injective h⟩
  have within : b ≤ m := by
    rw [show m = Fintype.card E from totalEdges_eq weights]
    exact max_le (G.maxDegree_le_chromaticIndex.trans (G.chromaticIndex_le_of_colorable color))
      (G.ceil_oddDensity_le_chromaticIndex.trans (G.chromaticIndex_le_of_colorable color))
  have ok : test 0 := (iff 0).mpr (by omega)
  have mono (i j : ℕ) (le : i ≤ j) (_ : j ≤ m) (hj : test j) : test i :=
    (iff i).mpr ((iff j).mp hj |>.trans (Nat.sub_le_sub_left le _))
  obtain ⟨cap,accept,maximal⟩ := Cover.maximum_spec test m ok mono
  have low := (iff _).mp accept
  have high := maximal (m-b) (Nat.sub_le ..) ((iff _).mpr (by omega))
  change m-Cover.maximum test m = b
  omega

theorem chromatic_eq (goldberg : GoldbergSeymourTheorem) (classOne : Unit → Bool)
    (test : G.Feasible G.maxDegree → (classOne () = true ↔ G.Colorable G.maxDegree)) :
    chromatic μ minimum classOne = G.chromaticIndex := by
  rw [chromatic,leastFeasible_eq weights oracle,maximumDegree_eq weights]
  have low := G.maxDegree_le_chromaticIndex
  have high := goldberg (Fin n) E G
  have den := G.ceil_oddDensity_le_chromaticIndex
  by_cases larger : G.maxDegree < max G.maxDegree ⌈G.oddDensity⌉₊
  · rw [ite_eq_left larger]
    omega
  · rw [ite_eq_right larger,show max G.maxDegree ⌈G.oddDensity⌉₊ = G.maxDegree by omega]
    have feasible := (feasible_degree_iff (G := G) G.maxDegree).mpr (by omega)
    rw [← G.chromaticIndex_eq_maxDegree_iff] at test
    by_cases one : classOne () = true
    · simp [one,(test feasible).mp one]
    · rw [ite_eq_right one]
      have := mt (test feasible).mpr one
      omega

end Overfull.V69.Algorithm
