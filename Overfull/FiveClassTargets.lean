import Overfull.FiveAssignedTargets
import Overfull.ExteriorParity

/-! Native unmarked color classes inherit the assigned cut target.
Internal edges contribute either zero or two covered vertices. -/

namespace Overfull.BoundaryCrossing

open Finset SimpleGraph ContractCircuit ColorCircuits KempeSelection BalancePaletteCounts PaletteBounds
open scoped Classical
open private sum_mod from Overfull.FiveAssignedTargets
open private edge_ends_spec from Overfull.BoundaryCuts

variable {V L C B : Type} [Fintype V] [DecidableEq V] [DecidableEq L]
    (J : SimpleGraph V) [DecidableRel J.Adj] (lab : V→L) {d : ℕ}

noncomputable def restrict (f : J.lineGraph.Coloring (Fin d)) : (graph J lab).lineGraph.Coloring (Fin d) :=
  Coloring.mk (fun e => f (original J lab e)) (by
    intro e a adj
    obtain ⟨ne,u,ue,ua⟩ := lineGraph_adj_iff_exists.mp adj
    exact f.valid (lineGraph_adj_iff_exists.mpr ⟨(original_injective J lab).ne ne,u,ue,ua⟩))

omit [DecidableRel J.Adj] [DecidableEq L] [DecidableEq V] [Fintype V] in
theorem restrict_value (f : J.lineGraph.Coloring (Fin d)) (e : (graph J lab).edgeSet) :
    restrict J lab f e=f (original J lab e) := rfl

omit [DecidableEq L] [DecidableRel J.Adj] in
private theorem endpoint_parity (s : L→Bool) (e : (graph J lab).edgeSet) :
    (e.val.toFinset∩portion lab s).card%2 =
      (if s ((system J lab).left e).1≠s ((system J lab).right e).1 then 1 else 0)%2 := by
  classical
  let H := graph J lab
  let x := (graphEdgeEnds H e).1
  let y := (graphEdgeEnds H e).2
  have xy : x≠y := graphEdgeEnds_loopless H e
  have ends : e.val.toFinset={x,y} := by rw [←edge_ends_spec H e,Sym2.toFinset_mk_eq]
  rw [ends,←filter_mem_eq_inter]
  change _ = (if s (lab x)≠s (lab y) then 1 else 0)%2
  cases hx : s (lab x) <;> cases hy : s (lab y) <;>
    simp [portion,Finset.filter_insert,hx,hy,xy,Finset.filter_singleton]

/-- The parity of crossing edges on the cut of an assigned label union
equals the original number of covered vertices of that color in the union. -/
theorem cut_class_parity (f : J.lineGraph.Coloring (Fin d)) (c : Fin d) (s : L→Bool) :
    (RepairClasses.cut (system J lab) (selected J lab f {c}).val s).card%2 =
      ((portion lab s).filter (fun v=>hit f v c)).card%2 := by
  classical
  let H := graph J lab
  let W := portion lab s
  let g := restrict J lab f
  have fixed (e : H.edgeSet) : f ⟨e.val,edgeSet_mono (graph_le J lab) e.property⟩=g e := rfl
  have internal (u v : V) (adj : J.Adj u v) (out : ¬H.Adj u v) : u∈W↔v∈W := by
    have eq : lab u=lab v := by_contra fun neq=>out ⟨adj,neq⟩
    simp [W,portion,eq]
  obtain ⟨j,hj⟩ := ExteriorParity.insertion_parity H J (graph_le J lab) g f fixed W internal c
  have raw : colorClass g c=selected J lab f {c} := by
    ext e
    change (e∈univ.filter (fun a : H.edgeSet=>g a=c)) ↔ _
    rw [mem_filter]
    simp [selected,g,restrict_value]
  have coverage := ExteriorParity.count_by_edges g c W
  rw [raw] at coverage
  let R := selected J lab f {c}
  let split (e : H.edgeSet) := s ((system J lab).left e).1≠s ((system J lab).right e).1
  have add := sum_mod R (fun e=>(e.val.toFinset∩W).card) (fun e=>if split e then 1 else 0)
    (fun e _=>endpoint_parity J lab s e)
  rw [←coverage] at add
  have size : (∑ e∈R, if split e then 1 else 0)=(RepairClasses.cut (system J lab) R.val s).card := by
    rw [←sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [size] at add
  change (RepairClasses.cut (system J lab) R.val s).card%2=_
  change (RepairClasses.cut (system J lab) R.val s).card%2=(W.filter (fun v=>hit f v c)).card%2
  omega

/-- Application to the actual assigned parts of one unmarked color. -/
theorem unmarked_target [Fintype B] (old : V→Option B) (component : B→L)
    (fixed : ∀ v b,old v=some b → lab v=component b) (f : J.lineGraph.Coloring (Fin d)) (c : Fin d)
    (p : B→ℕ) (atU : ∀ v,old v=none → hit f v c)
    (atParts : ∀ b,((originalPart old b).filter (fun v=>hit f v c)).card%2=p b%2) (s : L→Bool) :
    (RepairClasses.cut (system J lab) (selected J lab f {c}).val s).card%2=target old component lab p s%2 := by
  classical
  let w (v : V) := if hit f v c then 1 else 0
  have count (S : Finset V) : ∑ v∈S,w v=(S.filter (fun v=>hit f v c)).card := by
    unfold w
    rw [←sum_filter]
    simp
  have eq := assigned_mass old component lab fixed p s w 1 (fun v hv=>by simp [w,atU v hv])
    (fun b=>by rw [count]; simpa using atParts b)
  rw [count,one_mul] at eq
  exact (cut_class_parity J lab f c s).trans eq

end Overfull.BoundaryCrossing
