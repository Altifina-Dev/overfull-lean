import Overfull.V64DetachmentBounds

/-! The integral flow selects edge incidences in each actual class. -/

namespace Overfull.V64.Detachment

open Finset
open scoped Classical

variable {I G L P T N : Type*}

private theorem agg_comp {X Y Z R : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    [DecidableEq Z] [AddCommMonoid R] (f : X → Y) (g : Y → Z) (w : X → R) (z : Z) :
    agg g (agg f w) z = agg (g ∘ f) w z := by
  classical
  unfold agg
  rw [←sum_filter,sum_comm]
  apply sum_congr rfl
  intro i _
  simp [Function.comp_apply]

variable (q : Classes I G L P T N)

variable [Fintype I] [Fintype G] [Fintype L] [Fintype P] [Fintype T] [Fintype N]
variable [DecidableEq G] [DecidableEq L] [DecidableEq P] [DecidableEq T] [DecidableEq N]

noncomputable def occupants : Arc I G L P T N → Finset I
  | groupArc g => univ.filter (fun i => q.groupOf (q.labelOf i) = g)
  | labelArc l => univ.filter (fun i => q.labelOf i = l)
  | itemArc j => {j}
  | bundleArc p => univ.filter (fun i => q.bundleOf i = p)
  | kindArc t => univ.filter (fun i => q.kindOf (q.bundleOf i) = t)
  | neighborArc n => univ.filter (fun i => q.neighborOf (q.kindOf (q.bundleOf i)) = n)
  | returnArc _ => univ

omit [Fintype G] [Fintype N] in
theorem flow_occupants {R : Type*} [AddCommMonoid R] (w : I → R) (a : Arc I G L P T N) :
    flow q w a = ∑ i ∈ occupants q a, w i := by
  classical
  rcases a with g|l|i|p|t|n|u <;> simp only [flow,agg_comp] <;>
    simp [occupants,agg,sum_filter]

/-- At every node, the number of selected incidences rounds the corresponding
class size divided by the number of vertices still to be split off. -/
theorem select_class_counts (k : ℕ) (hk : 0 < k) :
    ∃ S : Finset I, ∀ a : Arc I G L P T N,
      Rounds (((occupants q a).card:ℝ)/k) ((occupants q a) ∩ S).card := by
  classical
  obtain ⟨S,hs⟩ := select_incidences q k hk
  refine ⟨S, fun a => ?_⟩
  have h := hs a
  change ⌊flow q (fun _ => 1/(k:ℝ)) a⌋ ≤ flow q (fun i => if i ∈ S then (1:ℤ) else 0) a ∧
    flow q (fun i => if i ∈ S then (1:ℤ) else 0) a ≤ ⌈flow q (fun _ => 1/(k:ℝ)) a⌉ at h
  have filter_eq : ((occupants q a).filter (· ∈ S)) = occupants q a ∩ S := by ext; simp
  simpa [flow_occupants,sum_boole,filter_eq,nsmul_eq_mul,div_eq_mul_inv,Rounds] using h

end Overfull.V64.Detachment
