import Overfull.Completion
import Overfull.ResidualPalette

/-! The column estimates for the palettes missing from a boundary coloring. -/

namespace Overfull.PaletteBounds

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (C : G.lineGraph.Coloring (Fin d))

/-- The matching on the exterior graph that has color `c`. -/
noncomputable def colorClass (c : Fin d) : Finset G.edgeSet := by
  classical
  exact univ.filter (fun e => C e = c)

noncomputable def endpoints (c : Fin d) : Finset V :=
  (colorClass C c).biUnion (fun e => e.val.toFinset)

/-- Properness makes the endpoint pairs disjoint, and simplicity makes each
pair consist of two different vertices. -/
theorem card_endpoints (c : Fin d) : (endpoints C c).card = 2 * (colorClass C c).card := by
  classical
  have disj : ((colorClass C c : Finset G.edgeSet) : Set G.edgeSet).PairwiseDisjoint
      (fun e => e.val.toFinset) := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro v hva hvb
    have hca : C a = c := (mem_filter.mp ha).2
    have hcb : C b = c := (mem_filter.mp hb).2
    exact C.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr
      ⟨hab, v, Sym2.mem_toFinset.mp hva, Sym2.mem_toFinset.mp hvb⟩) (hca.trans hcb.symm)
  unfold endpoints
  rw [card_biUnion disj]
  calc
    _ = ∑ _e ∈ colorClass C c, 2 := sum_congr rfl (fun e _ =>
      Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.property))
    _ = _ := by simp [Nat.mul_comm]

theorem mem_endpoints (v : V) (c : Fin d) :
    v ∈ endpoints C c ↔ c ∉ missingColors G C v := by
  classical
  simp only [endpoints, colorClass, mem_biUnion, mem_filter, mem_univ, true_and,
    Sym2.mem_toFinset, mem_missingColors, not_not]
  constructor
  · rintro ⟨e, hcol, hv⟩
    exact ⟨⟨e.val, e.property, hv⟩, hcol⟩
  · rintro ⟨e, he⟩
    exact ⟨⟨e.val, e.property.1⟩, he, e.property.2⟩

variable {X : Type*} (incl : X ↪ V)

/-- Covered vertices in a set of core vertices. An embedding permits the
boundary graph to contain additional original vertices and deficiency leaves. -/
noncomputable def covered (S : Finset X) (c : Fin d) : ℕ :=
  (S.filter (fun x => incl x ∈ endpoints C c)).card

theorem covered_mono {S T : Finset X} (h : S ⊆ T) (c : Fin d) :
    covered C incl S c ≤ covered C incl T c :=
  card_le_card (filter_subset_filter _ h)

theorem covered_le_twice_class (S : Finset X) (c : Fin d) :
    covered C incl S c ≤ 2 * (colorClass C c).card := by
  classical
  let chosen := S.filter (fun x => incl x ∈ endpoints C c)
  have sub : chosen.map incl ⊆ endpoints C c := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
    exact (mem_filter.mp hx).2
  have h := card_le_card sub
  simpa only [card_map, card_endpoints, covered, chosen] using h

theorem requested_add_covered (S : Finset X) (c : Fin d) :
    CoreShape.requests (fun x => missingColors G C (incl x)) S c + covered C incl S c = S.card := by
  classical
  simpa only [CoreShape.requests, covered, mem_endpoints] using
    card_filter_add_card_filter_not (s := S) (fun x => c ∈ missingColors G C (incl x))

theorem even_requests_of_parity (S : Finset X) (c : Fin d)
    (parity : covered C incl S c % 2 = S.card % 2) :
    Even (CoreShape.requests (fun x => missingColors G C (incl x)) S c) := by
  have := requested_add_covered C incl S c
  exact ⟨CoreShape.requests (fun x => missingColors G C (incl x)) S c / 2, by omega⟩

theorem equal_requests_of_signed_cover (A B : Finset X) (c : Fin d)
    (balanced : (covered C incl A c : ℤ) - covered C incl B c = (A.card : ℤ) - B.card) :
    CoreShape.requests (fun x => missingColors G C (incl x)) A c =
      CoreShape.requests (fun x => missingColors G C (incl x)) B c := by
  have := requested_add_covered C incl A c
  have := requested_add_covered C incl B c
  omega

variable [Fintype X]

theorem ordinary_columns (η : ℝ)
    (parity : ∀ c, covered C incl univ c % 2 = Fintype.card X % 2)
    (small : ∀ c, (covered C incl univ c : ℝ) ≤ η * Fintype.card X) :
    CoreShape.columnConditions (fun x => missingColors G C (incl x)) η .ordinary := by
  intro c
  refine ⟨even_requests_of_parity C incl univ c (by simpa using parity c), ?_⟩
  have h := requested_add_covered C incl univ c
  rw [card_univ] at h
  have minuseq : Fintype.card X - CoreShape.requests (fun x => missingColors G C (incl x)) univ c =
      covered C incl univ c := by omega
  simpa only [minuseq, CoreShape.size] using small c

variable [DecidableEq X]

theorem bipartite_columns (A B : Finset X) (η : ℝ)
    (balanced : ∀ c, (covered C incl A c : ℤ) - covered C incl B c = (A.card : ℤ) - B.card)
    (small : ∀ c, (covered C incl (A ∪ B) c : ℝ) ≤ η * (max A.card B.card : ℕ)) :
    CoreShape.columnConditions (fun x => missingColors G C (incl x)) η (.bipartite A B) := by
  intro c
  have bound (S : Finset X) (sub : S ⊆ A ∪ B) :
      ((S.card - CoreShape.requests (fun x => missingColors G C (incl x)) S c : ℕ) : ℝ) ≤
        η * (max A.card B.card : ℕ) := by
    have h := requested_add_covered C incl S c
    rw [show S.card - CoreShape.requests (fun x => missingColors G C (incl x)) S c =
      covered C incl S c by omega]
    exact (Nat.cast_le.mpr (covered_mono C incl sub c)).trans (small c)
  exact ⟨equal_requests_of_signed_cover C incl A B c (balanced c),
    bound A subset_union_left, bound B subset_union_right⟩

omit [DecidableEq X] in
/-- A uniform bound on the sizes of boundary color classes supplies all
column deficiency bounds in either setting of Theorem 2.3. -/
theorem columns_of_small_classes (s : CoreShape X) (η : ℝ)
    (parities : match s with
      | .ordinary => ∀ c, covered C incl univ c % 2 = Fintype.card X % 2
      | .bipartite A B => ∀ c,
        (covered C incl A c : ℤ) - covered C incl B c = (A.card : ℤ) - B.card)
    (bound : ∀ c, ((2 * (colorClass C c).card : ℕ) : ℝ) ≤ η * s.size) :
    CoreShape.columnConditions (fun x => missingColors G C (incl x)) η s := by
  classical
  have small (S : Finset X) (c : Fin d) : (covered C incl S c : ℝ) ≤ η * s.size :=
    (Nat.cast_le.mpr (covered_le_twice_class C incl S c)).trans (bound c)
  cases s with
  | ordinary => exact ordinary_columns C incl η parities (small univ)
  | bipartite A B => exact bipartite_columns C incl A B η parities (small (A ∪ B))

/-- In the regular-graph reduction the coloring covers everything outside the
removed part. Its size therefore gives the exact number covered inside (§6.1). -/
theorem covered_of_saturated_complement (S : Finset V) (c : Fin d)
    (sat : ∀ v ∉ S, v ∈ endpoints C c) :
    covered C (Function.Embedding.refl V) S c + (Fintype.card V - S.card) =
      2 * (colorClass C c).card := by
  classical
  have part : S.filter (fun v => v ∈ endpoints C c) ∪ Sᶜ = endpoints C c := by
    ext v
    by_cases h : v ∈ S
    · simp [h]
    · simp [h, sat v h]
  have disj : Disjoint (S.filter (fun v => v ∈ endpoints C c)) Sᶜ := by
    exact disjoint_left.mpr fun v hv inv => (mem_compl.mp inv) (mem_filter.mp hv).1
  have sizes := congrArg Finset.card part
  rw [card_union_of_disjoint disj, card_compl, card_endpoints] at sizes
  exact sizes

end Overfull.PaletteBounds
