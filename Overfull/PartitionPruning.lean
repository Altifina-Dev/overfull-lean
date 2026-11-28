import Overfull.Refinement
import Overfull.ExpansionWalks

/-! Small cells and deletion of vertices with large internal-degree loss,
in the proof of the sparse-partition lemma. -/

namespace Overfull.Partition

open Overfull.Refinement Overfull.Expansion

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def fiber (c : V → I) (i : I) : Finset V := Finset.univ.filter fun v => c v = i

noncomputable def smallVertices (c : V → I) (m : ℝ) : Finset V :=
  Finset.univ.filter fun v => ((fiber c (c v)).card : ℝ) ≤ m / 10

def loss (c : V → I) (d : ℕ) (v : V) := d - (neighbors G c v).card

noncomputable def deleted (c : V → I) (d : ℕ) (r : ℝ) : Finset V :=
  Finset.univ.filter fun v => r < (loss G c d v : ℝ)

omit [DecidableEq V] in
theorem charge (c : V → I) (d : ℕ) (X : Finset V) {r : ℝ}
    (rows : ∀ v ∈ X, r ≤ (loss G c d v : ℝ)) :
    X.card * r ≤ (deficiency G c d : ℝ) := by
  unfold deficiency
  rw [Nat.cast_sum]
  calc
    _ = ∑ _v ∈ X, r := by simp
    _ ≤ ∑ v ∈ X, (loss G c d v : ℝ) := Finset.sum_le_sum rows
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun v _ _ => Nat.cast_nonneg (loss G c d v)

omit [DecidableEq V] in
theorem loss_small (c : V → I) {m : ℝ} {d : ℕ} (hd : m/6 ≤ (d : ℝ))
    {v : V} (hv : v ∈ smallVertices c m) : m/15 ≤ (loss G c d v : ℝ) := by
  have hsmall : ((fiber c (c v)).card : ℝ) ≤ m/10 := (Finset.mem_filter.mp hv).2
  have incl : neighbors G c v ⊆ fiber c (c v) := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.2.symm⟩
  have bound : ((neighbors G c v).card : ℝ) ≤ (fiber c (c v)).card := by
    exact_mod_cast Finset.card_le_card incl
  have hdif : (d : ℝ) ≤ (loss G c d v : ℝ) + (neighbors G c v).card := by
    exact_mod_cast (show d ≤ loss G c d v + (neighbors G c v).card by unfold loss; omega)
  linarith

omit [DecidableEq V] in
theorem small_count (c : V → I) {m t : ℝ} {d : ℕ} (hm : 0 < m)
    (hd : m/6 ≤ (d : ℝ)) (total : (deficiency G c d : ℝ) ≤ 81*t*m^2) :
    ((smallVertices c m).card : ℝ) ≤ 1215*t*m := by
  have bound := (charge G c d (smallVertices c m) (fun _ hv => loss_small G c hd hv)).trans total
  apply le_of_mul_le_mul_right _ hm
  nlinarith

omit [DecidableEq V] in
theorem deleted_count (c : V → I) (d : ℕ) {r : ℝ} (hr : 0 < r)
    (total : (deficiency G c d : ℝ) ≤ r^2) :
    ((deleted G c d r).card : ℝ) ≤ r := by
  have bound := (charge G c d (deleted G c d r)
    (fun _ hv => (Finset.mem_filter.mp hv).2.le)).trans total
  exact le_of_mul_le_mul_right (by simpa [pow_two] using bound) hr

omit [DecidableEq V] in
theorem small_deleted (c : V → I) {d : ℕ} {r m : ℝ}
    (hd : m/6 ≤ (d : ℝ)) (hr : r < m/15) :
    smallVertices c m ⊆ deleted G c d r := by
  intro v hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.trans_le (loss_small G c hd hv)⟩

omit [DecidableEq V] in
theorem loss_invariant (c : V → I) (d : ℕ) (σ : V ≃ V) (stable : Stable c σ)
    (automorphism : ∀ x y, G.Adj x y ↔ G.Adj (σ x) (σ y)) (x : V) :
    loss G c d (σ x) = loss G c d x := by
  unfold loss
  congr 1
  symm
  apply Finset.card_bij (fun y _ => σ y)
  · intro y hy
    obtain ⟨edge,same⟩ := (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (automorphism x y).mp edge, (stable x y).mp same⟩
  · exact fun _ _ _ _ h => σ.injective h
  · intro z hz
    obtain ⟨y,rfl⟩ := σ.surjective z
    obtain ⟨edge,same⟩ := (Finset.mem_filter.mp hz).2
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (automorphism x y).mpr edge,
      (stable x y).mpr same⟩, rfl⟩

omit [DecidableEq V] in
theorem deleted_invariant (c : V → I) (d : ℕ) (r : ℝ) (σ : V ≃ V) (stable : Stable c σ)
    (automorphism : ∀ x y, G.Adj x y ↔ G.Adj (σ x) (σ y)) (x : V) :
    σ x ∈ deleted G c d r ↔ x ∈ deleted G c d r := by
  simp [deleted, loss_invariant G c d σ stable automorphism x]

theorem surviving_degree (c : V → I) {d : ℕ} {r : ℝ} (hr : 0 < r)
    (total : (deficiency G c d : ℝ) ≤ r^2) {v : V} (hv : v ∉ deleted G c d r) :
    (d : ℝ) - 2*r ≤ (into G (fiber c (c v) \ deleted G c d r) v : ℝ) := by
  let X := deleted G c d r
  have notbad : (loss G c d v : ℝ) ≤ r := le_of_not_gt fun ht =>
    hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
  have eq : (fiber c (c v) \ X).filter (G.Adj v) = neighbors G c v \ X := by
    ext y
    simp [fiber, neighbors, eq_comm, and_comm, and_assoc, and_left_comm]
  have incl : neighbors G c v ⊆ (neighbors G c v \ X) ∪ X := by intro y; grind
  have lost : (neighbors G c v).card ≤ (neighbors G c v \ X).card + X.card :=
    (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
  have lost' : ((neighbors G c v).card : ℝ) ≤ (neighbors G c v \ X).card + (X.card : ℝ) := by
    exact_mod_cast lost
  have deficit : (d : ℝ) ≤ (loss G c d v : ℝ) + (neighbors G c v).card := by
    exact_mod_cast (show d ≤ loss G c d v + (neighbors G c v).card by unfold loss; omega)
  have sizeX := deleted_count G c d hr total
  change (d : ℝ) - 2*r ≤ (((fiber c (c v) \ X).filter (G.Adj v)).card : ℝ)
  rw [eq]
  change (X.card : ℝ) ≤ r at sizeX
  linarith

end Overfull.Partition
