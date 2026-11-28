import Overfull.FivePaintedParity
import Overfull.FiveClassTargets

/-! Final Step 5 readback on the crossing graph. A proper painting
of the actual circuit pieces gives one proper original-edge coloring
with the prescribed per-color parity on all unions of labels. -/

namespace Overfull.BoundaryCrossing

open Finset SimpleGraph ContractCircuit ColorCircuits KempeSelection PaletteBounds ExteriorParity
open scoped Classical
open private endpoint_parity from Overfull.FiveClassTargets
open private sum_mod from Overfull.FiveAssignedTargets

private theorem in_painted_row {X P E U N C : Type} [Fintype N] (A : System X P E) (pin : U→Bool→X)
    {d : ℕ} (cs : N→Circuit (BoundaryAugment.system A pin d)) (R : Finset E) (paint : N→C) (c : C) (e : E) :
    e∈BoundaryAugment.colorRow A pin cs R paint c ↔
      e∈R ∧ ∃ i,paint i=c ∧ (Sum.inl e : BoundaryAugment.AuxEdge E U d)∈(cs i).edges := by
  unfold BoundaryAugment.colorRow
  apply @Finset.mem_filter

variable {V L T I : Type} [Fintype V] [DecidableEq V] [DecidableEq L]
  (J : SimpleGraph V) [DecidableRel J.Adj] (lab : V→L) {d : ℕ}

theorem colored_portion (g : (graph J lab).lineGraph.Coloring (Fin d)) (c : Fin d) (s : L→Bool) :
    ((portion lab s).filter (fun v=>hit g v c)).card%2 =
      (RepairClasses.cut (system J lab) (colorClass g c).val s).card%2 := by
  classical
  let W := portion lab s
  let R := colorClass g c
  let split (e : (graph J lab).edgeSet) := s ((system J lab).left e).1≠s ((system J lab).right e).1
  have add := sum_mod R (fun e=>(e.val.toFinset∩W).card) (fun e=>if split e then 1 else 0)
    (fun e _=>endpoint_parity J lab s e)
  have size : (∑ e∈R, if split e then 1 else 0)=(RepairClasses.cut (system J lab) R.val s).card := by
    rw [←sum_filter]; simp only [sum_const,nsmul_eq_mul,mul_one]; rfl
  rw [←count_by_edges g c W,size] at add
  exact add

theorem realize_targets [Fintype I] [Fintype T] (f : J.lineGraph.Coloring (Fin d)) (K : Finset (Fin d))
    (pin : T→Bool→L) (target : (L→Bool)→ℕ)
    (pair : ∀ s,(BoundaryAugment.splitTypes pin s).card%2=target s%2)
    (unmarked : ∀ c∉K,∀ s,(RepairClasses.cut (system J lab) (selected J lab f {c}).val s).card%2=target s%2)
    (cs : I→Circuit (BoundaryAugment.system (system J lab) pin d)) (paint : I→K)
    (colors : ((selected J lab f K).map (Function.Embedding.inl :
      (graph J lab).edgeSet ↪ BoundaryAugment.AuxEdge (graph J lab).edgeSet T d))→K)
    (legality : ColorCircuits.Realizes (BoundaryAugment.system (system J lab) pin d) _ cs paint colors)
    (cover : ∀ e∈selected J lab f K,∃ i,Sum.inl e∈(cs i).edges)
    (unique : ∀ i j e,e∈(cs i).edges → e∈(cs j).edges → i=j)
    (ordinary : ∀ i e,Sum.inl e∈(cs i).edges → e∈selected J lab f K)
    (types : ∀ t,Function.Bijective (fun i : BoundaryAugment.typeSet (system J lab) pin cs t=>paint i.val)) :
    ∃ g : (graph J lab).lineGraph.Coloring (Fin d),
      (∀ e,g e∈K ↔ f (original J lab e)∈K) ∧
      (∀ e,f (original J lab e)∉K → g e=f (original J lab e)) ∧
      ∀ c s,((portion lab s).filter (fun v=>hit g v c)).card%2=target s%2 := by
  classical
  let H := graph J lab
  let A := system J lab
  let B := BoundaryAugment.system A pin d
  let R := selected J lab f K
  let real := R.map (Function.Embedding.inl : H.edgeSet ↪ BoundaryAugment.AuxEdge H.edgeSet T d)
  let incl (e : R) : real := ⟨.inl e.val,mem_map.mpr ⟨e.val,e.property,rfl⟩⟩
  let pulled (e : R) := colors (incl e)
  have legal (e f : R) (p : Port L V) (h : Hits A p e.val) (k : Hits A p f.val) (eq : pulled e=pulled f) : e=f := by
    have carry {v : R} (l : Hits A p v.val) : Hits B (BoundaryAugment.place p) (incl v).val :=
      l.elim (fun q=>Or.inl (congrArg BoundaryAugment.place q)) (fun q=>Or.inr (congrArg BoundaryAugment.place q))
    have same := legality.2 (incl e) (incl f) _ (carry h) (carry k) eq
    exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val same))
  obtain ⟨g,kept,fixed,marked⟩ := realize J lab f K pulled legal
  refine ⟨g,marked,fixed,?_⟩
  intro c s
  rw [colored_portion]
  have tag (e : H.edgeSet) : e∈colorClass g c ↔ g e=c := by
    change e∈univ.filter (fun a : H.edgeSet=>g a=c) ↔ _; simp
  by_cases ck : c∈K
  · let col : K := ⟨c,ck⟩
    have eq : colorClass g c=BoundaryAugment.colorRow A pin cs R paint col := by
      ext e
      rw [tag,in_painted_row]
      constructor
      · intro h
        have member : e∈R := (selected_iff J lab f K e).mpr ((marked e).mp (h.symm ▸ ck))
        obtain ⟨i,hi⟩ := cover e member
        have painted := legality.1 i (incl ⟨e,member⟩) hi
        have final := kept e member
        change g e=(colors (incl ⟨e,member⟩)).val at final
        exact ⟨member,i,Subtype.ext ((congrArg Subtype.val painted).symm.trans (final.symm.trans h)),hi⟩
      · intro h
        obtain ⟨member,i,ci,hi⟩ := h
        have expected := (legality.1 i (incl ⟨e,member⟩) hi).trans ci
        exact (kept e member).trans (congrArg Subtype.val expected)
    rw [eq]
    exact (BoundaryAugment.assigned_parity A pin cs R paint unique ordinary types col s).trans (pair s)
  · have eq : colorClass g c=selected J lab f {c} := by
      ext e
      rw [tag,selected_iff,mem_singleton]
      constructor
      · intro hit
        have no : f (original J lab e)∉K := fun h=>ck (hit ▸ (marked e).mpr h)
        exact (fixed e no).symm.trans hit
      · intro hit
        exact (fixed e (fun h=>ck (hit ▸ h))).trans hit
    rw [eq]
    exact unmarked c ck s

end Overfull.BoundaryCrossing
