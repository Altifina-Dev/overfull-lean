import Overfull.CaoChenIncidence
import Overfull.CriticalAverageReduction

namespace Overfull

/-- The average degree of an edge-chromatic critical graph is at least
the prescribed fraction of its maximum degree once that degree is large
enough. The discharging and colour-exchange arguments are proved in Lean. -/
theorem critical_average_degree : GeneralAssembly.CaoChen :=
  critical_average_of_deleted_row_bound CaoChen.deleted_row_bound

theorem characterizations_of_boundary_repair (boundary : BoundaryApplication.CorrectBoundaryParity) :
    GeneralCharacterization ∧ RegularCharacterization :=
  characterizations_of_critical_boundary critical_average_degree boundary

end Overfull
