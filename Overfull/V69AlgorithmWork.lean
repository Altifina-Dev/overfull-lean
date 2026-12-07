import Overfull.V69AlgorithmOracleTime
import Overfull.V69AlgorithmCapacityBits

/-! A scan-and-arithmetic cost model for the parameter decision. It adds
the actual TM steps of every cited cut query. The local part charges a
complete table scan for lookup and a second scan for record comparisons
per record, two endpoint loops, and schoolbook binary arithmetic per
comparison. The charge includes input and cut records, carry/digit states
at all bit positions, and the tested tuples. Early exits can reduce it. -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64

/-- All direct solvers in one branch have order at most this value. -/
def solverOrder (N n D r : ℕ) := if 2*r*n ≤ 9*D then max N 9 else n

/-- The scan model counts the input, endpoint array, search tests and
bounded-order carry/digit test records at all binary positions. -/
def scanRecords (n S tests U : ℕ) := 1+S+n*n+tests+(S+1)*U

/-- The width covers the weighted input and cut capacities and allows a
row sum with up to U bounded-order entries of S+4 bits. -/
def scanWidth (n S U : ℕ) := (n+U+4)*(S+4)

/-- Per record, two full scans, both endpoint indices, and a quadratic
bit charge for arithmetic or copying a record. -/
def scanWork (n S tests U : ℕ) := (scanRecords n S tests U)^3*(n+1)^2*(scanWidth n S U)^2

def decisionWork {n : ℕ} {P : CutPrograms} (M : CutMachine P) (N : ℕ) (μ : Sym2 (Fin n) → ℕ) (D r : ℕ) :=
  let U := orderCost (solverOrder N n D r)
  scanWork n (inputLength μ r) (parameterTests N μ D r (P.rooted μ D)) U +
    machineSteps M (parameterTrace P N μ D r)

def scanParameter (N k : ℕ) := max (orderCost (max N 9)) (parameterCost k)

def scanCoefficient (B U : ℕ) := (3+B+2*U)^3*4*(5*(U+5))^2

def workCoefficient (C N k : ℕ) := scanCoefficient (parameterCoefficient N k) (scanParameter N k)+parameterCoefficient N k*C

theorem solverOrder_bound {N n D r : ℕ} (hr : 0<r) :
    orderCost (solverOrder N n D r) ≤ scanParameter N (n-4*evenOrder D r hr) := by
  by_cases dense : 2*r*n ≤ 9*D
  · exact (show solverOrder N n D r = max N 9 by simp [solverOrder,dense]) ▸ le_max_left ..
  · rw [solverOrder,ite_eq_right dense]
    exact (orderCost_mono (order_outside hr (lt_of_not_ge dense)).2.le).trans (le_max_right ..)

theorem table_word_bound {n a : ℕ} (μ : Sym2 (Fin n) → ℕ) (r U : ℕ) (B : Fin a → Finset (Fin n)) (p) :
    (blockTable μ B p).size ≤ scanWidth n (inputLength μ r) U := by
  have large := Nat.mul_le_mul_right (inputLength μ r+4) (by omega : 1 ≤ n+U+4)
  simp only [one_mul] at large
  exact (blockTable_bits μ r B p).trans ((Nat.le_add_right ..).trans large)

theorem capacity_word_bound {n : ℕ} (μ : Sym2 (Fin n) → ℕ) (r U d : ℕ) (hd : d≤totalEdges μ) (X : Finset (Fin n)) :
    (rootCapacity μ d X).size ≤ scanWidth n (inputLength μ r) U :=
  (searched_capacity_bits μ r d hd X).trans (Nat.mul_le_mul (by omega) (by omega))

theorem row_word_bound {n S U d p : ℕ} (A : Fin p → Finset (Fin d)) (x : Fin d → ℕ)
    (h : ∀ j, (x j).size ≤ S+4) (small : d ≤ U) (i : Fin p) :
    (BinaryCarries.rowSum A x i).size ≤ scanWidth n S U := by
  calc _ ≤ ∑ j ∈ A i,(x j).size := bits_sum ..
       _ ≤ ∑ _j ∈ A i,(S+4) := sum_le_sum (fun j _ => h j)
       _ ≤ _ := by
         rw [sum_const,nsmul_eq_mul,Nat.cast_id]
         have card : (A i).card ≤ d := by simpa using (A i).card_le_univ
         exact Nat.mul_le_mul_right _ (by omega)

/-- The per-bit carry table and its entire digit scan fit in the
order-dependent allocation used by the local charge. -/
theorem carry_digit_records {a : ℕ} (μ : Sym2 (Fin a) → ℕ) :
    (BinaryCarries.allCarries ((BoundedOrder.pairs a).length+1) (BoundedOrder.patterns μ).length).length*
      (BinaryCarries.allDigits (BoundedOrder.patterns μ).length).length ≤ orderCost a := by
  have size : (1:ℕ).size = 1 := by decide
  simpa only [size,one_mul,orderCost] using BoundedOrder.candidate_tests_bound μ 1

theorem scans_polynomial {n S tests U B K : ℕ} (positive : 0<S) (vertices : n≤S) (checks : tests ≤ B*S^8) (aux : U ≤ K) :
    scanWork n S tests U ≤ scanCoefficient B K*S^30 := by
  have s8 : S ≤ S^8 := by simpa only [pow_one] using (Nat.pow_le_pow_right positive (by decide : 1 ≤ 8))
  have one8 : 1 ≤ S^8 := (show 1 ≤ S from positive).trans s8
  have sq : n*n ≤ S^8 := (Nat.mul_le_mul vertices vertices).trans
    (by simpa only [pow_two] using (Nat.pow_le_pow_right positive (by decide : 2 ≤ 8)))
  have states := Nat.mul_le_mul (by omega : S+1 ≤ 2*S^8) aux
  have records : scanRecords n S tests U ≤ (3+B+2*K)*S^8 := by
    unfold scanRecords
    nlinarith only [one8,s8,sq,checks,states]
  have first : n+U+4 ≤ (K+5)*S := by
    have once := Nat.mul_le_mul_left K (show 1 ≤ S from positive)
    nlinarith only [vertices,aux,once,positive]
  have w : scanWidth n S U ≤ (5*(K+5))*S^2 := by
    calc _ ≤ ((K+5)*S)*(5*S) := Nat.mul_le_mul first (by omega)
         _ = _ := by ring
  calc _ ≤ ((3+B+2*K)*S^8)^3*(2*S)^2*((5*(K+5))*S^2)^2 :=
           Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left records _) (Nat.pow_le_pow_left (by omega) _))
             (Nat.pow_le_pow_left w _)
       _ = _ := by unfold scanCoefficient; ring

/-- This covers the complete oracle trace and the stated local scan model.
The fixed machine contributes only its coefficient C and exponent e.
The function of k is the displayed computable expression. -/
theorem parameter_work_bound {P : CutPrograms} (valid : P.Valid) (M : CutMachine P) :
    ∃ C e : ℕ, ∀ {N n r : ℕ} {E : Type} [Fintype E] {G : Multigraph (Fin n) E}
      (μ : Sym2 (Fin n) → ℕ), (∀ p, μ p = (G.bundle p).card) → 7 ≤ N →
      ∀ hr : 0 < r, 0 < G.maxDegree → G.MultiplicityLE r →
      let S := inputLength μ r
      let k := n-4*evenOrder G.maxDegree r hr
      decisionWork M N μ G.maxDegree r ≤ workCoefficient C N k*S^(max 30 (8+e)) := by
  obtain ⟨C,e,run⟩ := machine_trace_bound M
  refine ⟨C,e,?_⟩
  intro N n r E _ G μ weights high hr pos cap S k
  let D := G.maxDegree
  let K := scanParameter N k
  let B := parameterCoefficient N k
  let T := parameterTests N μ D r (P.rooted μ D)
  let calls := parameterTrace P N μ D r
  let U := orderCost (solverOrder N n D r)
  have counts : T ≤ B*S^8 := parameter_tests_bound weights rfl pos cap high (valid.rooted μ D) hr
  have ok := input_sizes μ r
  have localBound : scanWork n S T U ≤ scanCoefficient B K*S^30 := scans_polynomial ok.1 ok.2.1 counts (solverOrder_bound hr)
  have lengths : ∀ q ∈ calls, q.encode.length ≤ 5*S+6 := by
    simpa only [D,calls,maximumDegree_eq weights] using parameterTrace_length P N μ r
  have queries : calls.card ≤ T := parameterTrace_card P N μ D r
  have timed : machineSteps M calls ≤ (B*C)*S^(8+e) := calc
    _ ≤ calls.card*(C*S^e) := run _ ok.1 lengths
    _ ≤ (B*S^8)*(C*S^e) := Nat.mul_le_mul_right _ (queries.trans counts)
    _ = _ := by rw [pow_add]; ring
  have a := Nat.pow_le_pow_right (n := S) ok.1 (le_max_left 30 (8+e))
  have b := Nat.pow_le_pow_right (n := S) ok.1 (le_max_right 30 (8+e))
  change scanWork n S T U + machineSteps M calls ≤ (scanCoefficient B K+B*C)*S^(max 30 (8+e))
  rw [Nat.add_mul]
  exact Nat.add_le_add (localBound.trans (Nat.mul_le_mul_left _ a)) (timed.trans (Nat.mul_le_mul_left _ b))

/-- The arbitrary-order decision and the compositional bound, with one
fixed separation machine and exponent for all graphs and multiplicities. -/
theorem parameter_algorithm_with_work (cuts : CitedCutAlgorithms) (edmonds : EdmondsMatchingPolytopeTheorem)
    (eight : PlantholtEight) (nine : PlantholtTipnisNine) (ten : PlantholtTipnisTen) :
    ∃ (P : CutPrograms) (M : CutMachine P) (N C e : ℕ), P.Valid ∧
      ∀ {n r : ℕ} {E : Type} [Fintype E] {G : Multigraph (Fin n) E}
        (μ : Sym2 (Fin n) → ℕ), (∀ p, μ p = (G.bundle p).card) → ∀ hr : 0<r,
        0<G.maxDegree → G.MultiplicityLE r →
        let D := G.maxDegree
        let k := n-4*evenOrder D r hr
        (parameterDecision N μ D r (P.odd μ) (P.rooted μ D) = true ↔ G.Colorable D) ∧
        decisionWork M N μ D r ≤ workCoefficient C N k*(inputLength μ r)^(max 30 (8+e)) := by
  obtain ⟨P,valid⟩ := cuts
  obtain ⟨M⟩ := valid.machine
  obtain ⟨C,e,work⟩ := parameter_work_bound valid M
  obtain ⟨N,high,correct⟩ := densityDecision_correct edmonds eight nine ten (c := 1/2) (by norm_num) (by norm_num)
  refine ⟨P,M,N,C,e,valid,?_⟩
  intro n r E _ G μ weights hr pos cap D k
  have order : 0<n := by
    by_contra! h
    obtain rfl : n = 0 := by omega
    simp [Multigraph.maxDegree] at pos
  exact ⟨parameterDecision_iff weights correct hr cap pos (fun d _ => valid.odd μ d order) (valid.rooted μ D),
    work μ weights high hr pos cap⟩

end Overfull.V69.Algorithm
