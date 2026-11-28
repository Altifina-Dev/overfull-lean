import Overfull.CaoChenInitialization
import Overfull.CaoChenForkCertificate

/-! The qualitative radius-two donor estimate for the low-degree half
of the critical-graph discharging argument. -/
namespace Overfull.CaoChen
open SimpleGraph CriticalDischarging

theorem no_rainbow_fork : ForbidRainbow := by
  intro k _
  refine ⟨3*k+13,?_⟩
  intro V _ _ G _ large crit x y z f α low hole base free fork
  obtain ⟨R⟩ := fork
  obtain ⟨L,real⟩ := realize_fork G large crit low hole base free R
  exact ForkCertificate.exclusion V L (no_coloring G crit) f real

theorem bounded_low_degrees : BoundedLowDegrees := donors_of_no_rainbow no_rainbow_fork

end Overfull.CaoChen
