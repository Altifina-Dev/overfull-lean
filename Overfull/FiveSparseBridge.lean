import Overfull.FiveSparseDecode
import Overfull.FiveSparseTable

/-! An incomplete terminal support on five active labels has a suppressible star. -/

namespace Overfull.FiveSparse

open FiveCorners FiveActual

theorem complete_or_suppress {P E : Type*} (G : Banks E P) (h : Partial G) (active : ∀ v, ∃ u,busy G v u) :
    (∀ v u, v≠u → busy G v u) ∨ Nonempty (Suppressor G) :=
  of_certified_rows G FiveSparseTable.classified h active

end Overfull.FiveSparse
