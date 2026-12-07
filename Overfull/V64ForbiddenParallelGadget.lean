import Overfull.V64ForbiddenGadget
import Overfull.V64ApplicationsScaling

/-! The auxiliary multipartite graph in the sharpness proof of Theorem
12.4, with r labeled copies on each pair of distinct parts. -/

namespace Overfull.V64.ForbiddenExamples

open Finset Multigraph
open scoped Classical

theorem multipartite_gadget_parallel (k m r : ℕ) [NeZero m] [NeZero r] (large : 1 ≤ k) :
    Nonempty (Gadget (k+1) m (r*(2*k*m)) r) := by
  let L := multipartite k m
  let T : SharpExpansion.FiniteGraph := { Vertex := _, Edge := _, graph := L.parallelCopies r }
  let z : T.Vertex := (none,0)
  let c (v : T.Vertex) := partColor k v.1
  obtain ⟨sz,simple,reg,factor,col,join⟩ := multipartite_data k m
  have two (j : Fin (k+1)) : ∃ u v : T.Vertex, u ≠ v ∧ c u = j ∧ c v = j := by
    obtain ⟨a,b,ab,ca,cb⟩ := two_part_vertices k j
    exact ⟨(a,0),(b,0),fun h => ab (congrArg Prod.fst h),ca,cb⟩
  have color : T.graph.ProperVertex c := fun e => col e.1
  have joined (u v : T.Vertex) (different : c u ≠ c v) : ∃ e, T.graph.Joins u v e := by
    obtain ⟨e,he⟩ := join u v different
    exact ⟨(e,0),he⟩
  have regular : T.graph.Regular (r*(2*k*m)) := fun v =>
    (L.degree_parallelCopies r v).trans (congrArg (r*·) (reg v))
  have cap : T.graph.MultiplicityLE r := fun u v => (L.multiplicity_parallelCopies r u v).le.trans
    ((Nat.mul_le_mul_left r (simple u v)).trans_eq (Nat.mul_one r))
  have one := (T.graph.colorable_iff_oneFactorization_of_regular regular).mp
    (L.colorable_parallelCopies r ((L.colorable_iff_oneFactorization_of_regular reg).mpr factor))
  refine ⟨⟨T,z,sz,regular,one,cap,punctured_connected (by omega) z two joined,?_⟩⟩
  intro w
  let σ := Equiv.swap (c z) w
  let paint := σ ∘ c
  have origin : paint z = w := Equiv.swap_apply_left ..
  have parts (j : Fin (k+1)) : ∃ u v : T.Vertex, u ≠ v ∧ paint u = j ∧ paint v = j := by
    obtain ⟨a,b,ab,ca,cb⟩ := two (σ.symm j)
    exact ⟨a,b,ab,(congrArg σ ca).trans (σ.apply_symm_apply _),(congrArg σ cb).trans (σ.apply_symm_apply _)⟩
  refine ⟨paint,fun e => σ.injective.ne (color e),origin,?_⟩
  intro j hj
  exact rich_star z parts (fun u v h => joined u v (fun eq => h (congrArg σ eq))) j (origin ▸ hj)

end Overfull.V64.ForbiddenExamples
