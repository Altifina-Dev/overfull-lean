import Overfull.V64Multigraph

/-! The number of unordered pairs of at most five labels, used for the
estimates (4.3) in the proof of Theorem 4.1: "summing over at most
`C(k,2) ≤ 10` such pairs" (TeX line 2179). The count is a finite check. -/

set_option autoImplicit false

namespace Overfull.V64

open Finset

/-- A set of ordered pairs of labels with increasing entries has at most ten
elements when there are at most five labels. -/
theorem card_increasing_pairs_le (k : ℕ) (hk : k ≤ 5) (S : Finset (Fin k × Fin k))
    (h : ∀ p ∈ S, p.1 < p.2) : S.card ≤ 10 := by
  have sub : S ⊆ univ.filter (fun p : Fin k × Fin k => p.1 < p.2) :=
    fun p hp => mem_filter.mpr ⟨mem_univ _,h p hp⟩
  refine (card_le_card sub).trans ?_
  have count : ∀ n : ℕ, n ≤ 5 →
      ((univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card ≤ 10 := by
    decide +kernel
  exact count k hk

end Overfull.V64
