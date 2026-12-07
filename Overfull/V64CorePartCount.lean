import Overfull.V64CoresOfPartition

/-! Lemma 3.1 in the original v64 manuscript counts the two sides of a
bipartite core separately. Use the partition at tolerance at most 1/100.
In the range N ≤ 9λ/2 every counted side then contains more than N/5
vertices. The sides are pairwise disjoint and the exceptional set is proper. -/

namespace Overfull.V64
open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Multigraph V E} {D r k L : ℕ} {ξ b ρ : ℝ}

/-- Count once for an ordinary core, twice for a bipartite core. -/
def CoreLabels.partSlots (K : CoreLabels V k) : Finset (Fin k × Bool) :=
  univ.filter fun p => K.bip p.1 = true ∨ p.2 = true

private theorem slot_bounds (K : CoreSystem G D r ξ b ρ L k) (tolerance : ξ ≤ 1/100)
    (positive : 0 < Fintype.card V) :
    0 < K.partSlots.card ∧ K.partSlots.card ≤ 5 ∧
    ((Fintype.card V : ℝ) ≤ 9*((D:ℝ)/r)/2 → K.partSlots.card ≤ 4) := by
  let N := (Fintype.card V : ℝ)
  let A := K.partSlots
  let F (p : Fin k × Bool) : Finset V := univ.filter fun v => K.part v = some p.1 ∧ K.side v = p.2
  have pos : 0 < N := by dsimp [N]; exact_mod_cast positive
  have tol : ξ*N ≤ N/100 := by linarith only [mul_le_mul_of_nonneg_right tolerance pos.le]
  have non : A.Nonempty := by
    by_contra absent
    have none (v : V) : K.part v = none := by
      cases h : K.part v with
      | none => rfl
      | some i => exact (absent ⟨(i,true),mem_filter.mpr ⟨mem_univ _,Or.inr rfl⟩⟩).elim
    have all := K.exceptional_size
    simp [none] at all
    change N ≤ ξ*N at all
    linarith
  have disjoint (p) (_ : p∈A) (q) (_ : q∈A) (ne : p ≠ q) : Disjoint (F p) (F q) := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨x,y⟩ := (mem_filter.mp hv).2
    obtain ⟨z,t⟩ := (mem_filter.mp hw).2
    exact ne (Prod.ext (Option.some.inj (x.symm.trans z)) (y.symm.trans t))
  have pack : (∑ p ∈ A, ((F p).card:ℝ)) ≤ N := by
    have h : ∑ p ∈ A, (F p).card ≤ Fintype.card V := by
      rw [← card_biUnion disjoint]
      exact card_le_univ _
    dsimp only [N]
    exact_mod_cast h
  have sum_bound (z : ℝ) (each : ∀ p ∈ A, z < (F p).card) : A.card*z < N := by
    have h := sum_lt_sum_of_nonempty non each
    have eq : (∑ _p ∈ A, z) = A.card*z := by simp
    rw [eq] at h
    exact h.trans_le pack
  have sizes (p) (hp : p ∈ A) := K.size p.1 p.2 (mem_filter.mp hp).2
  change 0<A.card ∧ A.card≤5 ∧ (_ → A.card≤4)
  refine ⟨card_pos.mpr non,?_,?_⟩
  · have fit := sum_bound (N/6) (fun p hp => (sizes p hp).2)
    by_contra! h
    have six : (6:ℝ) ≤ A.card := by exact_mod_cast (show 6 ≤ A.card by omega)
    nlinarith only [fit,mul_le_mul_of_nonneg_right six pos.le]
  · intro order
    change N ≤ 9*((D:ℝ)/r)/2 at order
    have fit := sum_bound (N/5) (fun p hp => by
      have low : (D:ℝ)/r-ξ*N ≤ (F p).card := (sizes p hp).1
      linarith)
    by_contra! h
    have five : (5:ℝ) ≤ A.card := by exact_mod_cast (show 5 ≤ A.card by omega)
    nlinarith only [fit,mul_le_mul_of_nonneg_right five pos.le]

private def CoreSystem.relax (K : CoreSystem G D r ξ b ρ L k) {η : ℝ} (le : ξ ≤ η) :
    CoreSystem G D r η b ρ L k := by
  have nonneg : 0 ≤ (Fintype.card V : ℝ) := by positivity
  have tol := mul_le_mul_of_nonneg_right le nonneg
  exact { K with
    exceptional_size := K.exceptional_size.trans tol
    degree := fun v i hv => (by
      have h := mul_le_mul_of_nonneg_left tol (show 0 ≤ (r:ℝ) by positivity)
      linarith only [h,K.degree v i hv,mul_assoc (r:ℝ) ξ (Fintype.card V),mul_assoc (r:ℝ) η (Fintype.card V)])
    size := fun i s h => ⟨(sub_le_sub_left tol _).trans (K.size i s h).1,(K.size i s h).2⟩ }

namespace WeightedPartition

theorem partition_into_core_parts (ξ : ℝ → ℝ → ℕ → ℝ) {c : ℝ} (cp : 0 < c) (c1 : c < 1)
    (pos : ∀ b ρ L, 0<b → b≤1 → 0<ρ → ρ≤1 → 3≤L → Odd L → 0<ξ b ρ L) :
    ∃ ε > (0:ℝ), ∃ list : Fin 20 → ℝ × ℝ × ℕ,
      (∀ j, 0<(list j).1 ∧ (list j).1≤1 ∧ 0<(list j).2.1 ∧ (list j).2.1≤1 ∧
        3≤(list j).2.2 ∧ Odd (list j).2.2) ∧
      ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (r D : ℕ),
        0<r → 0<D → G.MultiplicityLE r → 0<Fintype.card V → G.maxDegree≤D →
        D ≤ r*(Fintype.card V-1) → (Fintype.card V : ℝ) ≤ (6-c)*((D:ℝ)/r) →
        (∑ v, ((D-G.degree v : ℕ):ℝ)) ≤ ε*Fintype.card V*D →
        ∃ j k, ∃ K : CoreSystem G D r (ξ (list j).1 (list j).2.1 (list j).2.2)
          (list j).1 (list j).2.1 (list j).2.2 k,
          0 < K.partSlots.card ∧ K.partSlots.card ≤ 5 ∧
          ((Fintype.card V : ℝ) ≤ 9*((D:ℝ)/r)/2 → K.partSlots.card ≤ 4) := by
  let tol (b ρ : ℝ) (L : ℕ) := min (ξ b ρ L) (1/100)
  obtain ⟨ε,ep,list,p,create⟩ := partition_into_cores tol cp c1
    (fun b ρ L bp b1 rp r1 len odd => lt_min (pos b ρ L bp b1 rp r1 len odd) (by norm_num))
  refine ⟨ε,ep,list,p,?_⟩
  intro V E _ _ G r D hr hd cap order deg size dense deficit
  obtain ⟨j,k,⟨K⟩⟩ := create V E G r D hr hd cap order deg size dense deficit
  exact ⟨j,k,K.relax (min_le_left ..),slot_bounds K (min_le_right ..) order⟩

end WeightedPartition
end Overfull.V64
