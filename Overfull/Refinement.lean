import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod

/-! Symmetric refinement of cells in Lemma 2.1, pp. 5–6. We count
ordered adjacent pairs so that each lost edge contributes two units
to the sum of the internal degree deficiencies. -/

namespace Overfull.Refinement

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def kept (cell : V → I) : Finset (V × V) :=
  Finset.univ.filter fun (x,y) => G.Adj x y ∧ cell x = cell y

def bit (S : Finset V) (x : V) := decide (x ∈ S)

def refine (cell : V → I) (σ : V → V) (S : Finset V) (x : V) :=
  (cell x, bit S x, bit S (σ x))

def Stable (cell : V → I) (σ : V → V) : Prop :=
  ∀ x y, cell x = cell y ↔ cell (σ x) = cell (σ y)

omit [Fintype V] [DecidableEq I] in
theorem refine_stable {cell : V → I} {σ : V → V} (h : Stable cell σ)
    (inv : Function.Involutive σ) (S : Finset V) : Stable (refine cell σ S) σ := by
  intro x y
  simp only [refine, Prod.mk.injEq]
  rw [inv x, inv y, ← h x y]
  tauto

/-- Ordered edges cut by S inside the cells of the current partition. -/
def splitEdges (cell : V → I) (side : V → Bool) : Finset (V × V) :=
  (kept G cell).filter fun (x,y) => side x ≠ side y

theorem kept_refine_subset (cell : V → I) (σ : V → V) (S : Finset V) :
    kept G (refine cell σ S) ⊆ kept G cell := by
  rintro ⟨x,y⟩ h
  simp only [kept, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  exact ⟨h.1, congrArg Prod.fst h.2⟩

/-- Cutting simultaneously at S and its image under a sheet involution
separates at most twice the original number of ordered cut edges. -/
theorem lost_pairs_le (cell : V → I) (σ : V ≃ V) (S : Finset V) (stable : Stable cell σ)
    (automorphism : ∀ x y, G.Adj x y ↔ G.Adj (σ x) (σ y)) :
    ((kept G cell) \ (kept G (refine cell σ S))).card ≤ 2 * (splitEdges G cell (bit S)).card := by
  let A := splitEdges G cell (bit S)
  let B := splitEdges G cell (fun v => bit S (σ v))
  have sub : kept G cell \ kept G (refine cell σ S) ⊆ A ∪ B := by
    rintro ⟨x,y⟩ h
    obtain ⟨hold, hnew⟩ := Finset.mem_sdiff.mp h
    have base : G.Adj x y ∧ cell x = cell y := (Finset.mem_filter.mp hold).2
    by_cases same : bit S x = bit S y
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨hold, fun himg => hnew (Finset.mem_filter.mpr ⟨Finset.mem_univ _, base.1, ?_⟩)⟩
      exact Prod.ext base.2 (Prod.ext same himg)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hold, same⟩)
  have maps : Set.MapsTo (Prod.map σ σ) (↑B) (↑A) := by
    rintro ⟨x,y⟩ h
    obtain ⟨inside, split⟩ := Finset.mem_filter.mp h
    obtain ⟨edge, eqCell⟩ := (Finset.mem_filter.mp inside).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (automorphism x y).mp edge, (stable x y).mp eqCell⟩, split⟩
  have inj : Function.Injective (Prod.map σ σ) := σ.injective.prodMap σ.injective
  have card := Finset.card_le_card_of_injOn (Prod.map σ σ) maps inj.injOn
  have le := (Finset.card_le_card sub).trans (Finset.card_union_le A B)
  change _ ≤ 2 * A.card
  omega

def neighbors (cell : V → I) (x : V) : Finset V :=
  Finset.univ.filter fun y => G.Adj x y ∧ cell x = cell y

theorem kept_card (cell : V → I) :
    (kept G cell).card = ∑ x, (neighbors G cell x).card := by
  classical
  let star (x : V) := ({x} : Finset V) ×ˢ neighbors G cell x
  have partition : kept G cell = Finset.univ.biUnion star := by
    ext ⟨x,y⟩
    simp [kept, star, neighbors]
  have disj : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint star := by
    intro i _ j _ hn
    apply Finset.disjoint_left.mpr
    rintro ⟨u,v⟩ ha hb
    have hi : u = i := Finset.mem_singleton.mp (Finset.mem_product.mp ha).1
    have hj : u = j := Finset.mem_singleton.mp (Finset.mem_product.mp hb).1
    exact hn (hi.symm.trans hj)
  rw [partition, Finset.card_biUnion disj]
  simp [star]

def deficiency (cell : V → I) (d : ℕ) : ℕ :=
  ∑ x, (d - (neighbors G cell x).card)

theorem deficiency_add_kept (cell : V → I) {d : ℕ} (bound : ∀ x, G.degree x ≤ d) :
    deficiency G cell d + (kept G cell).card = Fintype.card V * d := by
  rw [deficiency, kept_card, ← Finset.sum_add_distrib]
  have row (x : V) : (neighbors G cell x).card ≤ d := by
    apply le_trans _ (bound x)
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card (fun y hy => (G.mem_neighborFinset x y).mpr (Finset.mem_filter.mp hy).2.1)
  simp [Nat.sub_add_cancel (row _)]

theorem deficiency_refine_le (cell : V → I) (σ : V ≃ V) (S : Finset V)
    (stable : Stable cell σ) (automorphism : ∀ x y, G.Adj x y ↔ G.Adj (σ x) (σ y))
    {d : ℕ} (bound : ∀ x, G.degree x ≤ d) :
    deficiency G (refine cell σ S) d ≤ deficiency G cell d + 2 * (splitEdges G cell (bit S)).card := by
  have h := lost_pairs_le G cell σ S stable automorphism
  have count := Finset.card_sdiff_add_card_eq_card (kept_refine_subset G cell σ S)
  have before := deficiency_add_kept G cell bound
  have after := deficiency_add_kept G (refine cell σ S) bound
  omega

end Overfull.Refinement
