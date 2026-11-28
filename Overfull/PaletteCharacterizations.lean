import Overfull.JointCharacterizations
import Overfull.PaletteTheorem

namespace Overfull

/-- After prescribed-palette completion, two inputs suffice for both
main theorems: the critical average-degree estimate and the recolouring
which corrects the two exceptional boundary colours. -/
theorem characterizations_of_critical_boundary
    (critical : GeneralAssembly.CaoChen) (repair : BoundaryApplication.CorrectBoundaryParity) :
    GeneralCharacterization ∧ RegularCharacterization :=
  characterizations_of_critical_boundary_palette critical repair prescribed_palette_theorem

end Overfull
