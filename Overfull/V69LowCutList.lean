import Overfull.V69CutEnumeration
import Overfull.V69BoundedOrder

/-! The binary-capacity interface and the full oracle-call bound of
Lemma 13.2. Contracting the left and right terminal sets amounts to
requiring each of them to lie wholly in its prescribed shore. -/

namespace Overfull.V69.LowCut

open Finset Overfull.V64

def splitPair {a : ℕ} (X : Finset (Fin a)) (p : Sym2 (Fin a)) : Bool :=
  decide (∃ u : Fin a, u ∈ X ∧ u ∈ p) && decide (∃ v : Fin a, v ∉ X ∧ v ∈ p)

def capacity {a : ℕ} (μ : Sym2 (Fin a) → ℕ) (X : Finset (Fin a)) : ℕ :=
  ∑ p ∈ (BoundedOrder.pairs a).toFinset, if splitPair X p then μ p else 0

def BinaryMinimumCut {a : ℕ} (μ : Sym2 (Fin a) → ℕ)
    (minCut : Finset (Fin a) → Finset (Fin a) → ℕ) : Prop :=
  ∀ L R, L.Nonempty → R.Nonempty → Disjoint L R →
    (∃ X, L ⊆ X ∧ Disjoint R X ∧ capacity μ X = minCut L R) ∧
    ∀ X, L ⊆ X → Disjoint R X → minCut L R ≤ capacity μ X

variable {a : ℕ} {E : Type*} [Fintype E] (G : Multigraph (Fin a) E)
variable (μ : Sym2 (Fin a) → ℕ) (weights : ∀ p, μ p = (G.bundle p).card)

private theorem split_iff (X : Finset (Fin a)) (e : E) :
    splitPair X (G.unorderedEnds e) = true ↔ G.Crosses X e := by
  simp only [splitPair,Bool.and_eq_true,decide_eq_true_eq]
  rw [G.crosses_iff_ends]
  change ((∃ u, u ∈ X ∧ u ∈ s((G.ends e).1,(G.ends e).2)) ∧
    (∃ v, v ∉ X ∧ v ∈ s((G.ends e).1,(G.ends e).2))) ↔ _
  simp [Sym2.mem_iff, and_or_left,exists_or]
  tauto

include weights in
theorem capacity_eq (X : Finset (Fin a)) : capacity μ X = (G.boundaryEdges X).card := by
  classical
  let T := (BoundedOrder.pairs a).toFinset
  have allPairs (p : Sym2 (Fin a)) : p ∈ T := List.mem_toFinset.mpr (BoundedOrder.mem_pairs p)
  have covers (e) (_ : e ∈ G.boundaryEdges X) : G.unorderedEnds e ∈ T := allPairs _
  rw [card_eq_sum_card_fiberwise covers]
  apply sum_congr rfl
  intro p _
  rw [weights]
  by_cases cut : splitPair X p
  · simp only [cut,ite_true]
    congr 1
    ext e
    simp only [Multigraph.bundle,mem_filter,mem_univ,true_and,Multigraph.boundaryEdges]
    exact ⟨fun eq => ⟨(split_iff G X e).mp (eq ▸ cut),eq⟩,And.right⟩
  · rw [ite_eq_right cut,eq_comm,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hx,eq⟩ := mem_filter.mp he
    exact cut (eq ▸ (split_iff G X e).mpr (mem_filter.mp hx).2)

include weights in
/-- The lists of shores and the exact number of minimum-cut queries come
from the same run of the deterministic enumeration. -/
theorem low_cut_list {D r : ℕ} (hyp : Hypotheses G D r) (pos : 0 < D) (order : 8 ≤ a)
    (v₀ : Fin a) (minCut : Finset (Fin a) → Finset (Fin a) → ℕ)
    (oracle : BinaryMinimumCut μ minCut) :
    let result := enumerate minCut D v₀ (List.finRange a)
    (∀ X, X ∈ result.1 ↔ v₀ ∈ X ∧ (G.boundaryEdges X).card ≤ D) ∧
      result.1.card ≤ 32*(a-5)*(a-6) ∧ result.2 ≤ 64*a^3 := by
  classical
  have cap := capacity_eq G μ weights
  have bridge : MinimumCut G minCut := by
    intro L R hl hr dis
    simpa only [cap] using oracle L R hl hr dis
  have out := enumerate_spec G bridge D v₀ (List.finRange a)
  have used : visited v₀ (List.finRange a) = univ := by ext; simp [visited]
  rw [used] at out
  simp only [inter_univ,image_id',List.length_finRange] at out
  have count : (solutions G D v₀).card ≤ 32*(a-5)*(a-6) := by
    have h := low_cut_count G hyp pos v₀ (by simpa using order)
    simp only [Fintype.card_fin] at h
    unfold solutions
    convert! h using 1
    congr! 10
  refine ⟨fun X => ?_,out.1 ▸ count,out.2.trans ?_⟩
  · rw [out.1]
    simp [solutions]
  · have size : (solutions G D v₀).card ≤ 32*a*a := count.trans
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le ..)) (Nat.sub_le ..))
    calc
      _ ≤ 2*a*(32*a*a) := Nat.mul_le_mul_left _ size
      _ = 64*a^3 := by simp [pow_succ]; ac_rfl

end Overfull.V69.LowCut
