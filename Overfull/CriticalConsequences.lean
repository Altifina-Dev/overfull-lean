import Overfull.Corollaries
import Overfull.JustOverfull
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp

/-! The independence and average degree conclusions of Corollaries 1.6 and 1.7. -/

namespace Overfull

open Finset SimpleGraph

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The complement of an independent set meets every edge. -/
theorem edge_count_le_complement_degree (I : Finset (Fin n)) (indep : G.IsIndepSet I) :
    Nat.card G.edgeSet ≤ Iᶜ.card * G.maxDegree := by
  classical
  have cover : G.edgeFinset ⊆ Iᶜ.biUnion (fun v => G.incidenceFinset v) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ v w =>
      have adj : G.Adj v w := mem_edgeFinset.mp he
      by_cases hv : v ∈ I
      · have hw : w ∉ I := fun hw => indep hv hw adj.ne adj
        exact mem_biUnion.mpr ⟨w, mem_compl.mpr hw,
          mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp he, Sym2.mem_mk_right ..⟩⟩
      · exact mem_biUnion.mpr ⟨v, mem_compl.mpr hv,
          mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp he, Sym2.mem_mk_left ..⟩⟩
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  calc
    _ ≤ _ := (card_le_card cover).trans card_biUnion_le
    _ = ∑ v ∈ Iᶜ, G.degree v := by simp only [G.card_incidenceFinset_eq_degree]
    _ ≤ ∑ _v ∈ Iᶜ, G.maxDegree := sum_le_sum (fun v _ => G.degree_le_maxDegree v)
    _ = _ := by simp

/-- In odd order the strict overfull inequality already bounds every independent set. -/
theorem independent_card_le_of_overfull (odd : Odd n)
    (over : G.maxDegree * (n / 2) < Nat.card G.edgeSet)
    (I : Finset (Fin n)) (indep : G.IsIndepSet I) : I.card ≤ (n - 1) / 2 := by
  have bound := edge_count_le_complement_degree G I indep
  rw [Finset.card_compl, Fintype.card_fin, Nat.mul_comm] at bound
  by_contra! large
  obtain ⟨k, hk⟩ := odd
  have small : n - I.card ≤ n / 2 := by omega
  exact (Nat.not_lt_of_ge (bound.trans (Nat.mul_le_mul_left _ small))) over

theorem indepNum_le_of_overfull (odd : Odd n)
    (over : G.maxDegree * (n / 2) < Nat.card G.edgeSet) : G.indepNum ≤ (n - 1) / 2 := by
  obtain ⟨I, largest⟩ := exists_isNIndepSet_indepNum (G := G)
  rw [← largest.card_eq]
  exact independent_card_le_of_overfull G odd over I largest.isIndepSet

/-- The rational average of the vertex degrees. -/
def graphAverageDegree : ℚ := (∑ v, G.degree v : ℕ) / (n : ℚ)

/-- The just-overfull edge count determines the average degree exactly. -/
theorem average_degree_of_just_overfull (odd : Odd n)
    (edges : Nat.card G.edgeSet = G.maxDegree * (n / 2) + 1) :
    graphAverageDegree G = (G.maxDegree : ℚ) - (G.maxDegree - 2 : ℚ) / n ∧
    (G.maxDegree : ℚ) - 1 + 3 / n ≤ graphAverageDegree G := by
  obtain ⟨k, hk⟩ := odd
  have positive : 0 < n := by omega
  have qpos : (0 : ℚ) < n := by exact_mod_cast positive
  have order : (n : ℚ) = 2 * ((n / 2 : ℕ) : ℚ) + 1 := by
    exact_mod_cast (show n = 2 * (n / 2) + 1 by omega)
  have cap : G.maxDegree ≤ n - 1 := by
    apply G.maxDegree_le_of_forall_degree_le
    intro v
    have h := G.degree_lt_card_verts v
    rw [Fintype.card_fin] at h
    omega
  have qcap : (G.maxDegree : ℚ) + 1 ≤ n := by
    exact_mod_cast (show G.maxDegree + 1 ≤ n by omega)
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at edges
  have eq : graphAverageDegree G = (G.maxDegree : ℚ) - (G.maxDegree - 2 : ℚ) / n := by
    rw [graphAverageDegree, G.sum_degrees_eq_twice_card_edges, edges]
    push_cast
    field_simp [qpos.ne']
    nlinarith only [congrArg (fun x : ℚ => (G.maxDegree : ℚ) * x) order]
  refine ⟨eq, ?_⟩
  rw [eq]
  field_simp
  linarith

/-- Corollaries 1.6 and 1.7 on the nonisolated support of a critical graph,
with precisely the threshold and sufficiency input of Corollary 1.4. -/
theorem critical_consequences_of_general (main : GeneralCharacterization) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 * ((n - 1) / 8) ≤ G.maxDegree → EdgeMinimal G G.maxDegree →
      (∀ v, ∃ w, G.Adj v w) →
      G.indepNum ≤ (n - 1) / 2 ∧
      graphAverageDegree G = (G.maxDegree : ℚ) - (G.maxDegree - 2 : ℚ) / n ∧
      (G.maxDegree : ℚ) - 1 + 3 / n ≤ graphAverageDegree G := by
  obtain ⟨n₀, pos, just⟩ := just_overfull_of_general main
  refine ⟨n₀, pos, ?_⟩
  intro n hn G _ threshold minimal neighbors
  obtain ⟨odd, edges⟩ := just n hn G threshold minimal neighbors
  exact ⟨indepNum_le_of_overfull G odd (by omega),
    average_degree_of_just_overfull G odd edges⟩

end Overfull
