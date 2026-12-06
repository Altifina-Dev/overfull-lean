import Overfull.V64AlternatingTransfers
import Overfull.V64DegreeRequests
import Overfull.V64GreedyRouting
import Overfull.V64MarkedWalkEstimate

/-! Realizing the entire integer residual by edge-disjoint alternating
walks and prescribed one-copy transfers on unordered pairs. -/

namespace Overfull.V64.Marking

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

def correctionK (ℓ : ℕ) (start finish : Bool) : ℕ :=
  if start = finish then 2*ℓ+1 else 2*ℓ+2

theorem correction_sign (ℓ : ℕ) (s t : Bool) :
    signValue (alternatingMark s (correctionK ℓ s t+2)) = -signValue t := by
  have ho : 2*ℓ+1+2 = 2*(ℓ+1)+1 := by omega
  have he : 2*ℓ+2+2 = 2*(ℓ+2) := by omega
  cases s <;> cases t <;> simp [correctionK, ho, he, alternatingMark_even, alternatingMark_odd, signValue]

omit [Fintype V] [DecidableEq V] in
theorem request_sign_mul (g : V → ℤ) (x : V) :
    signValue (requestMark g x) * ((g x).natAbs : ℤ) = g x := by
  by_cases h : 0 ≤ g x <;> simp [signValue, requestMark, abs_of_nonneg, abs_of_neg, lt_of_not_ge, *]

noncomputable def alternatingPool (D : SimpleGraph V) [DecidableRel D.Adj] (σ : Sym2 V → Bool)
    (n : ℕ) (u v : V) (b : Bool) : Finset (D.Walk u v) :=
  (candidates D n u v).filter (fun p =>
    ∀ (i : ℕ) (hi : i < p.edges.length), σ p.edges[i] = alternatingMark b i)

theorem alternatingPool_count (D : SimpleGraph V) [DecidableRel D.Adj] (σ : Sym2 V → Bool)
    (n : ℕ) (hn : 3 ≤ n) (u v : V) (b : Bool) :
    ((alternatingPool D σ n u v b).card : ℝ) =
      markedWalkCount D n u v (fun i _ => {alternatingMark b i}) σ := by
  rw [markedWalkCount_eq D n hn]
  simp [alternatingPool]

theorem repair_paired_degrees (D : SimpleGraph V) [DecidableRel D.Adj]
    (g : V → ℤ) (n : ℕ) (E : (Fin n ⊕ Fin n) ≃ Ticket g)
    (q : Sym2 V → ℕ) (qpos : ∀ e ∈ D.edgeSet, 0 < q e) (σ : Sym2 V → Bool)
    (m ℓ h τ : ℕ) (deg : ∀ x, D.degree x ≤ m) (τpos : 0 < τ) (requests : ∀ x, (g x).natAbs ≤ h)
    (many : ∀ i, let u := (E (.inl i)).1
                 let v := (E (.inr i)).1
                 let k := correctionK ℓ (requestMark g u) (requestMark g v)
                 (k+2)*((τ+h)*(2*ℓ+4))*m^k + (k+1)*(n*(2*ℓ+5)/τ)*m^k <
                   (alternatingPool D σ (k+2) u v (requestMark g u)).card) :
    ∃ U : Finset (Sym2 V), (U : Set (Sym2 V)) ⊆ D.edgeSet ∧
      (∀ x, (SimpleGraph.fromEdgeSet (U : Set (Sym2 V))).degree x ≤ (τ+h)*(2*ℓ+4)) ∧
      ∀ x, ∑ e ∈ U, transferAt q σ x e = g x := by
  let u (i : Fin n) := (E (.inl i)).1
  let v (i : Fin n) := (E (.inr i)).1
  let b (i : Fin n) := requestMark g (u i)
  let k (i : Fin n) := correctionK ℓ (b i) (requestMark g (v i))
  let pool (i : Fin n) := alternatingPool D σ (k i+2) (u i) (v i) (b i)
  have lengths (i : Fin n) : pool i ⊆ D.finsetWalkLength (k i+2) (u i) (v i) :=
    fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1
  have range (i : Fin n) : 3 ≤ k i+2 ∧ k i+2 ≤ 2*ℓ+4 := by
    unfold k correctionK
    split_ifs <;> omega
  have load (x : V) : endpointCount u v univ x ≤ h := by
    apply le_trans _ (requests x)
    rw [← paired_multiplicities g n E x]
    apply sum_le_sum
    intro i _
    change (if x = u i ∨ x = v i then 1 else 0) ≤
      (if u i = x then 1 else 0) + (if v i = x then 1 else 0)
    split_ifs <;> grind
  obtain ⟨p, good, disj, budget⟩ := route_requests D u v k pool lengths m (2*ℓ+4) h τ
    deg (fun i => (range i).2) τpos load (fun i => by simpa [k, b, u, v, pool] using many i)
  have seq (i : Fin n) : (p i).length = k i+2 := SimpleGraph.mem_finsetWalkLength_iff.mp (lengths i (good i))
  refine ⟨usedEdges D univ p, ?_, budget, ?_⟩
  · intro e he
    obtain ⟨i, _, hep⟩ := mem_biUnion.mp he
    exact (p i).edges_subset_edgeSet (List.mem_toFinset.mp hep)
  · intro x
    have per (i : Fin n) : (∑ e ∈ (p i).edges.toFinset, transferAt q σ x e) =
        signValue (requestMark g x) * ((if u i = x then 1 else 0) + (if v i = x then 1 else 0)) := by
      have clean := (mem_filter.mp (mem_filter.mp (good i)).1).2
      have simple := nodup_edges_of_no_internal_repetition D (p i) ((seq i).symm ▸ (range i).1) clean
      rw [alternating_transfer (p i) q σ (b i) x simple
        (fun e he => qpos e ((p i).edges_subset_edgeSet he)) (mem_filter.mp (good i)).2]
      rw [seq, show signValue (alternatingMark (b i) (k i+2)) =
        -signValue (requestMark g (v i)) from correction_sign ..]
      unfold b
      by_cases hu : x = u i <;> by_cases hv : x = v i <;> simp_all [eq_comm]
      ring
    unfold usedEdges
    rw [sum_biUnion (fun i _ j _ ij => disj i j ij)]
    simp_rw [per]
    rw [← mul_sum, ← request_sign_mul g x]
    congr 1
    exact_mod_cast paired_multiplicities g n E x

end Overfull.V64.Marking
