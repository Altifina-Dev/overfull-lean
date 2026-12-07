import Overfull.V64BoundaryCompletionDetached
import Overfull.V64BoundaryCompletionBalanceLinks
import Overfull.V64SwitchDetachedBoundary

/-! The end of the proof of the first conclusion of Theorem 4.1 (TeX lines
2662–2708). A proper edge `Δ`-coloring of the detached graph `J*` in which
every color covers `U` and has coverage parity `|V_i|` at each original
label `i` is balanced by Lemma 2.1, and the original recipients of the large
links are then restored. The result is the boundary coloring of `J`. -/

namespace Overfull.V64

open Finset
open scoped Classical

namespace Multigraph

variable {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E) {k : ℕ}
  (part : V → Option (Fin k)) (a : ℝ) (D : ℕ)

private theorem card_filter_any {α : Type*} (s : Finset α) (p : α → Prop)
    {d d' : DecidablePred p} :
    (@Finset.filter α p d s).card = (@Finset.filter α p d' s).card := by
  have same : d = d' := Subsingleton.elim _ _
  rw [same]

omit [Fintype V] in
/-- The detached graph `J*` is the detachment of the copies of the large
links of the boundary graph. -/
theorem detachedBoundary_eq_detach :
    G.detachedBoundary part a D =
      (G.boundaryGraph part).detach part ((G.boundaryGraph part).largeCopies part a D) := rfl

omit [Fintype V] in
/-- The labels of `J*` in the two descriptions of the detachment. -/
theorem detachedBoundaryLabel_eq_detachLabel
    (w : V ⊕ ↥((G.boundaryGraph part).largeCopies part a D)) :
    G.detachedBoundaryLabel part a D w =
      (G.boundaryGraph part).detachLabel part ((G.boundaryGraph part).largeCopies part a D)
        w := by
  rcases w with v | q
  · rfl
  · exact (G.boundaryGraph part).detachedLabel_inr part a D q

variable {a} {D}

/-- A proper coloring of `J*` that covers `U` and has the coverage parities
`|V_i|` gives the boundary coloring of `J`. -/
theorem boundaryColoring_of_detached {r : ℕ} (hD : 0 < D) (k5 : k ≤ 5)
    (mult : G.MultiplicityLE r)
    (lowJ : ∀ v, part v ≠ none → ((G.boundaryGraph part).degree v : ℝ) ≤ a * D)
    (fewEdges : (r : ℝ) * (G.boundaryCopies part).card ≤ a * (D : ℝ) ^ 2)
    (ratio : 5 * (r : ℝ) < a * D)
    (c : ↥(G.boundaryCopies part) → Fin D) (proper : (G.detachedBoundary part a D).Proper c)
    (coversU : ∀ w, G.detachedBoundaryLabel part a D w = none →
      ∀ x, ∃ e, (G.detachedBoundary part a D).Incident w e ∧ c e = x)
    (parity : ∀ x j, (G.detachedBoundary part a D).coverCount c x
        (fun w => G.detachedBoundaryLabel part a D w = some j) % 2 =
      (univ.filter fun v => part v = some j).card % 2) :
    G.BoundaryColoring D part := by
  obtain ⟨c',proper',covers',parity',_,sizes⟩ := balance_before_restoration k5 hD
    (G.detachedBoundary part a D) (G.detachedBoundaryLabel part a D) c proper coversU
    (fun i x y => (parity x i).trans (parity y i).symm)
  have card : Fintype.card ↥(G.boundaryCopies part) = (G.boundaryCopies part).card :=
    Fintype.card_coe _
  rw [card] at sizes
  apply G.boundaryColoring_of_detach part hD ((G.boundaryGraph part).largeCopies part a D)
    (fun e he => (G.boundaryGraph part).largeCopies_hubs part a D he)
    (fun u i hu e he link => le_of_le_of_eq
      ((G.boundaryGraph part).largeCopies_filter_link part a D hu he link)
      (congrArg (fun n : ℕ => (n : ℝ)) (card_filter_any _ _)))
    lowJ (G.boundaryGraph_multiplicityLE part mult) fewEdges ratio c' proper' sizes
  · intro w hw x
    exact covers' w ((G.detachedBoundaryLabel_eq_detachLabel part a D w).trans hw) x
  · intro x j
    have same := Multigraph.coverCount_congr (G.detachedBoundary part a D) c' x
      (S := fun w => (G.boundaryGraph part).detachLabel part
        ((G.boundaryGraph part).largeCopies part a D) w = some j)
      (T := fun w => G.detachedBoundaryLabel part a D w = some j)
      (fun w => by rw [G.detachedBoundaryLabel_eq_detachLabel part a D w])
    exact (congrArg (fun n : ℕ => n % 2) same).trans ((parity' j x).trans (parity x j))

end Multigraph

end Overfull.V64
