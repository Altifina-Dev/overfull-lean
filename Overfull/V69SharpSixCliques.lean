import Overfull.V69SharpSpokeStage
import Overfull.V69SharpFiveCounts
import Overfull.V64FourOld

/-! The six-clique family in Theorem 10.1(2). All positive odd degrees
at least five are covered. -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64 Overfull.V64.Multigraph SharpExpansion
open scoped Classical

def sixPositions : Finset PetersenVertex := univ.filter (fun v => v.1 = false ∨ v = (true,0))

theorem evenOrder_simple {D : ℕ} (odd : Odd D) : evenOrder D 1 (by decide) = D+1 := by
  have capacity := evenOrder_capacity D (by decide : 0 < 1)
  have least := evenOrder_isLeast D (by decide : 0 < 1)
  have two := evenOrder_two_le D (by decide : 0 < 1)
  obtain ⟨k,hk⟩ := odd
  have upper : evenOrder D 1 (by decide) ≤ D+1 := least.2 ⟨by omega,⟨k+1,by omega⟩,by simp⟩
  simp at capacity
  omega

/-- All tight odd sets are accounted for. A pair of different vertices
in each displayed block has exactly one joining copy. -/
theorem six_cliques (D : ℕ) (large : 5 ≤ D) (odd : Odd D) :
    let q := evenOrder D 1 (by decide)
    ∃ (T : FiniteGraph) (B : Fin 6 → Finset T.Vertex),
      T.graph.order = 6*q-2 ∧ T.graph.Connected ∧ T.graph.Regular D ∧ T.graph.maxDegree = D ∧
      T.graph.Feasible D ∧ T.graph.MultiplicityLE 1 ∧ T.graph.chromaticIndex = D+1 ∧
      (∀ i, (B i).card = q-1 ∧ T.graph.Tight D (B i) ∧
        ∀ x ∈ B i, ∀ y ∈ B i, x ≠ y → T.graph.multiplicity x y = 1) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ X : Finset T.Vertex, T.graph.Tight D X ↔
        X.card = 1 ∨ Xᶜ.card = 1 ∨ ∃ i, X = B i ∨ Xᶜ = B i) ∧
      ∀ X : Fin 5 → Finset T.Vertex, T.graph.TightFamily D X →
        (univ \ univ.biUnion X).card = q+3 := by
  classical
  dsimp only
  rw [evenOrder_simple odd]
  let K := sixPositions
  have six : K.card = 6 := by decide
  let s := (spoke_stage large odd K (by intro i; simp [K,sixPositions])).some
  let H := s.T.graph
  let e : ↥K ≃ Fin 6 := Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using six)
  let B (i : Fin 6) := vertexFiber s.project (e.symm i).val
  have order : Fintype.card s.T.Vertex = 6*D+4 := by
    have old := s.order_eq
    change Fintype.card s.T.Vertex = 10 + K.card*(D+1-2) at old
    rw [six] at old
    omega
  have block (i) : (B i).card = D ∧ H.Tight D (B i) := by
    simpa only [Nat.add_sub_cancel] using s.big (e.symm i).val (e.symm i).property
  have even : Even (Fintype.card s.T.Vertex) := ⟨3*D+2,by omega⟩
  have cases' (X : Finset s.T.Vertex) (h : H.Tight D X) :
      X.card = 1 ∨ Xᶜ.card = 1 ∨ ∃ i, X = B i ∨ Xᶜ = B i := by
    rcases stage_tight_cases s large X h with single | co | ⟨w,whole⟩
    · exact .inl single
    · exact .inr (.inl co)
    · by_cases inside : w ∈ K
      · exact .inr (.inr ⟨e ⟨w,inside⟩,by simpa [B] using whole⟩)
      · obtain ⟨v,hv⟩ := s.single w inside
        rcases whole with eq|eq
        · exact .inl (by rw [eq,hv,card_singleton])
        · exact .inr (.inl (by rw [eq,hv,card_singleton]))
  refine ⟨s.T,B,by change Fintype.card s.T.Vertex = _; omega,stage_connected s,s.reg,?_,
    s.feasible,stage_simple s,stage_index s,?_,?_,?_,?_⟩
  · obtain ⟨u⟩ := (stage_connected s).1
    exact le_antisymm (Finset.sup_le fun v _ => (s.reg v).le)
      ((s.reg u).symm.trans_le (H.degree_le_maxDegree u))
  · intro i
    exact ⟨(block i).1.trans (by omega),(block i).2,
      tight_clique H (block i).1 (block i).2 (stage_simple s)⟩
  · intro i j diff
    apply disjoint_left.mpr
    intro x h1 h2
    have same := (mem_vertexFiber.mp h1).symm.trans (mem_vertexFiber.mp h2)
    exact diff (e.symm.injective (Subtype.ext same))
  · intro X
    refine ⟨cases' X,?_⟩
    rintro (one | co | ⟨i,eq|eq⟩)
    · obtain ⟨u,rfl⟩ := card_eq_one.mp one
      exact H.tight_singleton D u
    · obtain ⟨u,hu⟩ := card_eq_one.mp co
      have t : H.Tight D Xᶜ := hu ▸ H.tight_singleton D u
      simpa using H.tight_compl s.reg even t
    · exact eq ▸ (block i).2
    · have h : H.Tight D Xᶜ := eq ▸ (block i).2
      simpa using H.tight_compl s.reg even h
  · intro X family
    apply (no_five_cover large order (G := H) _ family).trans (by omega)
    intro A h
    rcases cases' A h with one|co|⟨i,eq|eq⟩
    · exact .inl one
    · exact .inr (.inr (.inl co))
    · exact .inr (.inl (eq ▸ (block i).1))
    · exact .inr (.inr (.inr (eq ▸ (block i).1)))

end Overfull.V69.Sharp
