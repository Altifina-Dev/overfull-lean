import Overfull.V64ForbiddenFamilies
import Overfull.V64ForbiddenParallelGadget

/-! The arbitrary-multiplicity version constructed in the proof of
Theorem 12.4. The choices r=1 are the examples in the numbered statement. -/

namespace Overfull.V64

open Finset ForbiddenExamples

theorem forbidden_parallel_examples {W : Type} [Fintype W] (F : SimpleGraph W) {t : ℕ}
    (large : 6 ≤ t) (chrom : F.chromaticNumber = t) (r m : ℕ) (rp : 0 < r) (mp : 0 < m) :
    let d := r*(2*(t-2)*m)
    (∃ T : SharpExpansion.FiniteGraph, Example T (8*(t-1)*m+1) d (t-1) r ∧ F.Free T.graph.bundleSupport ∧
        4*(t-1)*T.graph.maxDegree = (t-2)*r*(T.graph.order-1)) ∧
    (7 ≤ t → ∃ T : SharpExpansion.FiniteGraph, Example T (10*(t-1)*m) d (t-1) r ∧ F.Free T.graph.bundleSupport ∧
        T.graph.Regular d ∧ ¬T.graph.OneFactorization d ∧ 5*(t-1)*T.graph.maxDegree = (t-2)*r*T.graph.order) := by
  let _ : NeZero m := ⟨mp.ne'⟩
  let _ : NeZero r := ⟨rp.ne'⟩
  let k := t-2
  have K : 4 ≤ k := by dsimp [k]; omega
  have P : k+1 = t-1 := by dsimp [k]; omega
  obtain ⟨L⟩ := multipartite_gadget_parallel k m r (by omega)
  have degree : 3 ≤ r*(2*k*m) := by
    exact (show 3 ≤ 2*k*m by nlinarith).trans (Nat.le_mul_of_pos_left _ rp)
  obtain ⟨⟨U,first⟩,T,second,reg⟩ := families_of_gadget L (by omega) mp rp degree
  rw [P] at first second
  have excluded : ¬ F.Colorable (t-1) := by
    intro col
    have le := col.chromaticNumber_le
    rw [chrom] at le
    exact (show ¬t ≤ t-1 by omega) (by exact_mod_cast le)
  refine ⟨⟨U,first,SimpleGraph.free_of_colorable excluded first.color,?_⟩,fun _ =>
    ⟨T,second,SimpleGraph.free_of_colorable excluded second.color,reg,
      fun fac => second.bad ⟨fac.choose,fac.choose_spec.1⟩,?_⟩⟩
  · rw [first.maximum,first.order_eq,Nat.add_sub_cancel]
    change 4*(t-1)*(r*(2*k*m)) = k*r*(8*(t-1)*m)
    ring
  · rw [second.maximum,second.order_eq]
    change 5*(t-1)*(r*(2*k*m)) = k*r*(10*(t-1)*m)
    ring

end Overfull.V64
