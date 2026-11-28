import Overfull.CriticalAverageTheorem
import Overfull.FivePhysicalBoundary

namespace Overfull

/-- Theorem 1.1 of the joint manuscript, with its parity-dependent integer threshold. -/
theorem v60_general : GeneralCharacterization :=
  (characterizations_of_boundary_repair BoundaryApplication.corrected_boundary).1

/-- Theorem 1.3 of the joint manuscript, for regular graphs of either order parity. -/
theorem v60_regular : RegularCharacterization :=
  (characterizations_of_boundary_repair BoundaryApplication.corrected_boundary).2

end Overfull
