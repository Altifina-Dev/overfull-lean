import Overfull.CaoChenLowConclusion
import Overfull.CriticalFirstColours
import Overfull.CriticalNativeMiddle
import Overfull.PaletteCharacterizations

namespace Overfull

/-- For the average-degree input, it suffices to exclude a uniformly large
common set of colours in the specified rows of a critical partial colouring. -/
theorem critical_average_of_deleted_row_bound (h : CaoChen.DeletedRowBound) : GeneralAssembly.CaoChen :=
  CaoChen.average_from_intersections (CaoChen.intersections_from_deleted_rows h) CaoChen.bounded_low_degrees

theorem characterizations_of_row_bound_and_boundary (h : CaoChen.DeletedRowBound)
    (boundary : BoundaryApplication.CorrectBoundaryParity) :
    GeneralCharacterization ∧ RegularCharacterization :=
  characterizations_of_critical_boundary (critical_average_of_deleted_row_bound h) boundary

end Overfull
