import Overfull.ColorCircuits

/-! A step of "Completing the boundary coloring" (TeX lines 2431–2709),
stated as a proposition. Its proof is `selectedColorParity` in
`Overfull.V64BoundaryCompletionParity`. -/

namespace Overfull.V64

open Finset ContractCircuit
open scoped Classical

/-- **The parity of a selected color after the auxiliary edges are erased**
(TeX lines 2610–2614): "Erase all auxiliary edges. Before erasure, each
selected color had even degree at every label; its auxiliary edges
contributed one incidence precisely at each odd label. Thus its remaining
edges have coverage parity `p_j` at each label `j`."

For a family of edge-disjoint compatible circuits `cs` with colors `paint`
and the induced coloring `edgeColor` of the edges of `real`, the edges of a
color `a` have, on every edge cut of the labels, the parity of the edges
outside `real` (the auxiliary edges) on the circuits of the color `a`. For a
list of circuits this is `ColorCircuits.parity_after_aux`; the statement
applies to the color classes produced by `SelectedColors.color_circuits_none`,
`color_circuits_one` and `color_circuits_two`. -/
def SelectedColorParity : Prop :=
  ∀ (X P E T C : Type) [Fintype T] (A : System X P E) (cs : T → Circuit A) (real : Finset E)
    (paint : T → C) (edgeColor : real → C),
    (∀ i j e, e ∈ (cs i).edges → e ∈ (cs j).edges → i = j) →
    (∀ e ∈ real, ∃ i, e ∈ (cs i).edges) →
    ColorCircuits.Realizes A real cs paint edgeColor →
    ∀ (a : C) (side : X → Bool),
      slack A ((univ.filter fun e : real => edgeColor e = a).val.map Subtype.val) side
        (fun _ => false) % 2 =
      slack A ((univ.filter fun i => paint i = a).val.map
        fun i => (cs i).edges.filter fun e => e ∉ real).sum side (fun _ => false) % 2

end Overfull.V64
