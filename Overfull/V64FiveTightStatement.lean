import Overfull.V64Main
import Overfull.V64CutCounts

/-! Theorem 6.1 of the multigraph manuscript as a proposition, and the part
of the proof of Theorem 1.2 that uses only the five tight odd sets. -/

namespace Overfull.V64

open Finset
open scoped Classical

/-- Theorem 6.1. A feasible regular multigraph of large even order `N` with
`rN ≤ (6-c)D` and no 1-factorization has five disjoint nontrivial tight odd
sets whose union omits exactly five vertices. -/
def FiveTightTheorem : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ N₀ : ℕ, 0 < N₀ ∧
    ∀ (D r : ℕ) (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E),
      0 < r → 0 < D → N₀ ≤ Fintype.card V → Even (Fintype.card V) →
      G.Regular D → G.Feasible D → G.MultiplicityLE r →
      (r : ℝ) * Fintype.card V ≤ (6 - c) * D → ¬ G.OneFactorization D →
      ∃ X : Fin 5 → Finset V, G.TightFamily D X ∧
        ((univ : Finset V) \ univ.biUnion X).card = 5

/-- Five disjoint nontrivial tight odd sets and five further vertices need
at least `5q` vertices. -/
theorem five_tight_order {V E : Type*} [Fintype V] [Fintype E] {G : Multigraph V E}
    {D r : ℕ} (hr : 0 < r) (cap : G.MultiplicityLE r) {X : Fin 5 → Finset V}
    (family : G.TightFamily D X) (five : ((univ : Finset V) \ univ.biUnion X).card = 5) :
    5 * (evenOrder D r hr - 1) + 5 ≤ Fintype.card V := by
  have bound := packing_card_bound X ((univ : Finset V) \ univ.biUnion X) family.2
    (fun i => disjoint_left.mpr fun v hv h =>
      (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨i,mem_univ _,hv⟩))
    (Multigraph.size_of_tight_family hr cap family)
  rw [five] at bound
  exact bound

/-- The counting step in the proof of Theorem 1.2: in the range of the
theorem the five tight odd sets of Theorem 6.1 do not fit. -/
theorem regular_of_fiveTight (fiveTight : FiveTightTheorem) : RegularCharacterization := by
  obtain ⟨N,_,structural⟩ := fiveTight (1/2) (by norm_num) (by norm_num)
  refine ⟨max N 165,by omega,?_⟩
  intro r n m D hr hn G cap reg threshold
  refine ⟨fun h => G.noOverfull_of_colorable ((G.colorable_iff_oneFactorization_of_regular reg).mpr h),?_⟩
  intro no
  have hD : 0 < D := Nat.zero_lt_of_lt threshold
  by_contra bad
  have feasible : G.Feasible D := ⟨fun v => (reg v).le,no⟩
  have even : Even (Fintype.card (Fin n)) := G.even_order_of_regular_noOverfull hD reg no
  have density := regular_density hD hr (by omega : 165 ≤ n) threshold
  have dense : (r:ℝ)*(Fintype.card (Fin n)) ≤ (6-(1/2:ℝ))*D := by
    have realDensity : (2:ℝ)*n*r < 11*D := by exact_mod_cast density
    rw [Fintype.card_fin]
    linarith
  obtain ⟨X,family,five⟩ := structural D r (Fin n) (Fin m) G hr hD
    (by rw [Fintype.card_fin]; omega) even reg feasible cap dense bad
  have lower := five_tight_order hr cap family five
  rw [Fintype.card_fin] at lower
  exact regular_count_impossible hD hr threshold lower

end Overfull.V64
