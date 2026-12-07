import Overfull.V64BoundaryAlternative

/-! The proof of Theorem 1.2 in Section 1.1 uses Theorem 1.4(1). -/

namespace Overfull.V64

theorem regular_via_part_one (edmonds : EdmondsMatchingPolytopeTheorem) (ten : PlantholtTipnisTen) :
    RegularCharacterization := by
  obtain ⟨N,_,structural⟩ :=
    regular_structure_fin_of_edmonds edmonds ten (1/2) (by norm_num) (by norm_num)
  exact regular_of_structure_part_one (N := N) structural

end Overfull.V64
