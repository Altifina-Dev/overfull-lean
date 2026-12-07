import Overfull.V64SwitchCombinedLabels
import Overfull.V64SwitchParitySwitchDetached

/-! Combined labels and the estimates (4.3) for the detached graph `J*` of
the proof of Theorem 4.1 (TeX lines 2153–2196), under the hypothesis
`r|U| ≤ aΔ` of (4.1) and `a ≤ 1/2`. -/

set_option autoImplicit false

namespace Overfull.V64

open Finset
open scoped Classical

namespace Multigraph

section General

variable {W F : Type*} [Fintype W] [Fintype F] (H : Multigraph W F) {k : ℕ}
  (lab : W → Option (Fin k)) (a : ℝ) (D : ℕ)

/-- The edges set aside are the same in the detached graph: they have no end
in the exceptional set, so the detachment does not touch them. -/
theorem detached_setAside (a' : ℝ) (b : ℕ) :
    (H.detached lab a D).setAside (H.detachedLabel lab a D) a' b = H.setAside lab a' b := by
  ext e
  rw [setAside,setAside,mem_filter,mem_filter]
  have r := H.recipient_detachmentEnds lab a D e
  have l1 : H.detachedLabel lab a D ((H.detached lab a D).ends e).1 = lab (H.ends e).1 :=
    congrArg lab r.1
  have l2 : H.detachedLabel lab a D ((H.detached lab a D).ends e).2 = lab (H.ends e).2 :=
    congrArg lab r.2
  rw [l1,l2]
  simp only [combinedLabel_eq_iff,H.detached_switchGraph lab a D a' b,mem_univ,true_and]

end General

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E) {k : ℕ}
  (part : V → Option (Fin k)) {D r : ℕ} {a : ℝ}

/-- The combined labels of `J*` are the connected components of `Q₀`. -/
theorem detachedBoundary_combinedLabel_eq_iff {i j : Fin k} :
    (G.detachedBoundary part a D).combinedLabel (G.detachedBoundaryLabel part a D) a D i =
      (G.detachedBoundary part a D).combinedLabel (G.detachedBoundaryLabel part a D) a D j ↔
        (G.boundarySwitchGraph part a D).Reachable i j := by
  rw [combinedLabel_eq_iff,G.detachedBoundary_switchGraph part a D]

/-- The estimates (4.3) in `J*` (TeX lines 2164–2196). Let `main` assign to
each `u ∈ U` an original label `i(u)` maximizing `a_i(u)`. Then
`a_{i(u)}(u) ≥ 1/(2k)` for every `u ∈ U`, the sum of the crossing degrees
`d_×(u)` over `U₁` is at most `120000Δ`, and `d_×(u) ≤ 10001aΔ` for
`u ∈ U \ U₁`. -/
theorem detachedBoundary_crossing_estimates (reg : G.Regular D) (mult : G.MultiplicityLE r)
    (apos : 0 < a) (half : a ≤ 1/2) (k1 : 1 ≤ k) (k5 : k ≤ 5) (hD : 0 < D)
    (smallU : (r : ℝ) * (univ.filter fun v => part v = none).card ≤ a * D)
    (main : V ⊕ ↥((G.boundaryGraph part).largeCopies part a D) → Fin k)
    (maximal : ∀ w, G.detachedBoundaryLabel part a D w = none → ∀ j,
      (G.detachedBoundary part a D).linkWeight (G.detachedBoundaryLabel part a D) D w j ≤
        (G.detachedBoundary part a D).linkWeight (G.detachedBoundaryLabel part a D) D w
          (main w)) :
    (∀ w, G.detachedBoundaryLabel part a D w = none → 1 / (2 * (k:ℝ)) ≤
      (G.detachedBoundary part a D).linkWeight (G.detachedBoundaryLabel part a D) D w
        (main w)) ∧
    ∑ w ∈ (G.detachedBoundary part a D).heavyVertices (G.detachedBoundaryLabel part a D) a D
        main,
      ((G.detachedBoundary part a D).crossDegree (G.detachedBoundaryLabel part a D) a D main
        w : ℝ) ≤ 120000 * D ∧
    ∀ w, G.detachedBoundaryLabel part a D w = none →
      w ∉ (G.detachedBoundary part a D).heavyVertices (G.detachedBoundaryLabel part a D) a D
        main →
      ((G.detachedBoundary part a D).crossDegree (G.detachedBoundaryLabel part a D) a D main
        w : ℝ) ≤ 10001 * a * D := by
  have full : ∀ w, G.detachedBoundaryLabel part a D w = none →
      (G.detachedBoundary part a D).degree w = D :=
    fun w hw => G.detachedBoundary_degree_exceptional part a reg hw
  have toU : ∀ w, G.detachedBoundaryLabel part a D w = none →
      (((G.detachedBoundary part a D).exceptionalCopies (G.detachedBoundaryLabel part a D)
        w).card : ℝ) ≤ a * D :=
    fun w hw => G.detachedBoundary_exceptionalCopies part a mult smallU hw
  refine ⟨fun w hw => ((G.detachedBoundary part a D).main_weight_ge
    (G.detachedBoundaryLabel part a D) a D half hD k1 (full w hw) (toU w hw)
      (maximal w hw)).2,?_⟩
  exact (G.detachedBoundary part a D).crossing_estimates (G.detachedBoundaryLabel part a D)
    a D main apos half k1 k5 hD full toU maximal

end Multigraph

end Overfull.V64
