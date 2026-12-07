import Overfull.V64SwitchDetachedBoundary
import Overfull.V64SwitchParitySwitch

/-! The parity correction in the detached graph `J*` of the proof of
Theorem 4.1 (TeX lines 2082–2151), under the hypotheses (4.1) of the theorem
that it uses: `r|U| ≤ aΔ` and `d_J(v) ≤ aΔ` for `v ∉ U`, together with
`aΔ ≥ 1`, which the proof obtains from `Δ₀ ≥ 1/a`. -/

set_option autoImplicit false

namespace Overfull.V64

open Finset
open scoped Classical

namespace Multigraph

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E) {k : ℕ}
  (part : V → Option (Fin k))

/-- The auxiliary graph `Q₀` on the labels (TeX lines 2082–2086), defined by
inequality (4.2) from the links `E_J(u,V_i)` of the boundary graph. -/
noncomputable abbrev boundarySwitchGraph (a : ℝ) (D : ℕ) : SimpleGraph (Fin k) :=
  (G.boundaryGraph part).switchGraph part a D

/-- The graph `Q₀` is the same for `J*`, whose links are those of `J`. -/
theorem detachedBoundary_switchGraph (a : ℝ) (D : ℕ) :
    (G.detachedBoundary part a D).switchGraph (G.detachedBoundaryLabel part a D) a D =
      G.boundarySwitchGraph part a D :=
  (G.boundaryGraph part).detached_switchGraph part a D a D

variable {D r : ℕ} {a : ℝ}

/-- The parity correction (TeX lines 2087–2151): "an edge `ij` of `Q₀` permits
the following parity correction in any proper edge `Δ`-coloring of the
detached graph `J*`: for two prescribed distinct colors `c_1,c_2`, toggle
their coverage parities at both `i,j`, preserving every other color–label
parity." The coverage parity of a color `x` at a label `l` is the parity of
the number of vertices of `J*` with label `l` that are incident with a copy of
color `x`. -/
theorem detachedBoundary_parity_switch (reg : G.Regular D) (mult : G.MultiplicityLE r)
    (hk : k ≤ 5) (one : 1 ≤ a * D)
    (smallU : (r : ℝ) * (univ.filter fun v => part v = none).card ≤ a * D)
    (lowJ : ∀ v, part v ≠ none → ((G.boundaryGraph part).degree v : ℝ) ≤ a * D)
    {i j : Fin k} (edge : (G.boundarySwitchGraph part a D).Adj i j)
    (f : ↥(G.boundaryCopies part) → Fin D) (proper : (G.detachedBoundary part a D).Proper f)
    {c₁ c₂ : Fin D} (ne : c₁ ≠ c₂) :
    ∃ f' : ↥(G.boundaryCopies part) → Fin D, (G.detachedBoundary part a D).Proper f' ∧
      ∀ (x : Fin D) (l : Fin k),
        (G.detachedBoundary part a D).coverCount f' x
            (fun w => G.detachedBoundaryLabel part a D w = some l) % 2 =
          ((G.detachedBoundary part a D).coverCount f x
            (fun w => G.detachedBoundaryLabel part a D w = some l) +
              if (x = c₁ ∨ x = c₂) ∧ (l = i ∨ l = j) then 1 else 0) % 2 := by
  have nonneg : 0 ≤ a * D := by linarith
  have edge' : ((G.detachedBoundary part a D).switchGraph
      (G.detachedBoundaryLabel part a D) a D).Adj i j := by
    rw [G.detachedBoundary_switchGraph part a D]
    exact edge
  exact (G.detachedBoundary part a D).parity_switch (G.detachedBoundaryLabel part a D) one
    (fun w hw => G.detachedBoundary_degree_exceptional part a reg hw)
    (fun w hw => G.detachedBoundary_degree_le part a one lowJ hw)
    ((G.boundaryGraph part).detached_privateEnds part a D)
    (fun w hw => G.detachedBoundary_outsideLarge part a mult smallU hk nonneg hw)
    edge' f proper ne

/-- The parity correction in `J*` along all edges of `Q₀`, as one property. -/
theorem detachedBoundary_parityCorrection (reg : G.Regular D) (mult : G.MultiplicityLE r)
    (hk : k ≤ 5) (one : 1 ≤ a * D)
    (smallU : (r : ℝ) * (univ.filter fun v => part v = none).card ≤ a * D)
    (lowJ : ∀ v, part v ≠ none → ((G.boundaryGraph part).degree v : ℝ) ≤ a * D) :
    (G.detachedBoundary part a D).ParityCorrection (G.detachedBoundaryLabel part a D) D
      (G.boundarySwitchGraph part a D) :=
  fun f proper _ _ edge _ _ ne =>
    G.detachedBoundary_parity_switch part reg mult hk one smallU lowJ edge f proper ne

end Multigraph

end Overfull.V64
