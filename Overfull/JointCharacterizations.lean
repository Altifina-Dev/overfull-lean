import Overfull.UnifiedBoundary
import Overfull.ExteriorAssembly

namespace Overfull

/-- The remaining three mathematical inputs suffice simultaneously for
both thresholds of the v60 manuscript. In particular the regular case
requires the same parity correction on the boundary as the general case. -/
theorem characterizations_of_critical_boundary_palette
    (critical : GeneralAssembly.CaoChen) (repair : BoundaryApplication.CorrectBoundaryParity)
    (palette : PrescribedPaletteTheorem) :
    GeneralCharacterization ∧ RegularCharacterization := by
  obtain ⟨general,regular⟩ := BoundaryApplication.both_boundaries_of_parity repair
  exact ⟨GeneralAssembly.general_of_boundary_palette critical general palette,
    RegularAssembly.regular_of_ambient_palette critical regular palette⟩

end Overfull
