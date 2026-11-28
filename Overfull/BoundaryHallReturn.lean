import Overfull.BoundaryHallGroups

/-! Inductively reattach all original large links after balancing in Step 7. -/

namespace Overfull.BoundaryDetach

open Finset SimpleGraph BoundaryStars PaletteBounds
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj] {d : ℕ}
    (part : V → Option (Fin 5)) {α : ℝ}

/-- A balanced proper colouring of the fully detached graph returns to the
original graph with exactly the same number of endpoints of each colour
in every original label. -/
theorem return_links (threshold : 5≤α*d) (low : ∀ v,part v≠none → (J.degree v:ℝ)≤α*d) :
    let D := largePlan J d part α
    ∀ f : (D.graph univ).lineGraph.Coloring (Fin d), (∀ c,((colorClass f c).card:ℝ)≤α*d+5) →
      ∃ g : J.lineGraph.Coloring (Fin d), ∀ i c,
        covered g (Function.Embedding.refl V) (univ.filter (fun v => part v=some i)) c =
        covered f (Function.Embedding.refl D.Vertex) (D.pull (univ.filter (fun v => part v=some i))) c := by
  classical
  intro D f bound
  let P (i : Fin 5) := univ.filter (fun v => part v=some i)
  have down (T : Finset (V × Option (Fin 5))) (h : (D.graph (D.active part T)).lineGraph.Coloring (Fin d))
      (classes : ∀ c,((colorClass h c).card:ℝ)≤α*d+5) :
      ∃ g : J.lineGraph.Coloring (Fin d), ∀ i c, covered g (Function.Embedding.refl V) (P i) c =
      covered h (Function.Embedding.refl D.Vertex) (D.pull (P i)) c := by
    induction T using Finset.induction_on with
    | empty =>
      have empty : D.active part ∅=∅ := by simp [Plan.active]
      revert h
      rw [empty]
      intro h _
      exact ⟨D.original h,fun i c => D.original_covered h (P i) c⟩
    | @insert k T absent ih =>
      let A := D.group part k
      let R := D.active part (insert k T)
      have next : R\A=D.active part T := by
        ext e
        simp only [R,A,Plan.active,Plan.group,mem_sdiff,mem_filter,mem_univ,true_and,mem_insert]
        by_cases eq : (D.hub e,part (D.tip e))=k
        · simp [eq,absent]
        · simp [eq]
      have obtainNext : ∃ g : (D.graph (R\A)).lineGraph.Coloring (Fin d),
          (∀ c,(colorClass g c).card=(colorClass h c).card) ∧
          ∀ i c, covered g (Function.Embedding.refl _) (D.pull (P i)) c =
            covered h (Function.Embedding.refl _) (D.pull (P i)) c := by
        by_cases empty : A=∅
        · have eq : R\A=R := by rw [empty,sdiff_empty]
          rw [eq]
          exact ⟨h,fun _ => rfl,fun _ _ => rfl⟩
        · have sub : A⊆R := by
            intro e he
            exact mem_filter.mpr ⟨mem_univ _,mem_insert.mpr (Or.inl (mem_filter.mp he).2)⟩
          apply D.install_statistics part R k sub h threshold (group_large part k (nonempty_iff_ne_empty.mpr empty)) _ classes
          intro a
          obtain ⟨_,i,vi,_⟩ := largePlan_roles J d part α a.val
          change part (D.tip a.val)=some i at vi
          have notNone : part (D.tip a.val)≠none := vi ▸ Option.some_ne_none i
          exact (by exact_mod_cast D.degree_le R (.inl (D.tip a.val)) : ((D.graph R).degree (.inl (D.tip a.val)):ℝ)≤
              J.degree (D.tip a.val)).trans (low _ notNone)
      rw [next] at obtainNext
      obtain ⟨g,sizes,parity⟩ := obtainNext
      obtain ⟨o,done⟩ := ih g (fun c => by rw [sizes]; exact classes c)
      exact ⟨o,fun i c => (done i c).trans (parity i c)⟩
  have all : D.active part univ=univ := by simp [Plan.active]
  have final := down univ
  rw [all] at final
  exact final f bound

end Overfull.BoundaryDetach
