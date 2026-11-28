import Overfull.FiveAbsorption
import Overfull.FiveCrossingCuts
import Overfull.BoundaryAbsorbCut

/-! Application of the signed-cut donor test to actual assigned
crossing graph edges. Every visiting circuit accounts for at most
two edges of the chosen label cut. -/

namespace Overfull.BoundaryCrossing

open Finset SimpleGraph ContractCircuit ColorCircuits FiveActual FiveCorners
open scoped Classical
open private cross_iff from Overfull.FiveCrossingCuts
open private incident_card from Overfull.FiveDonor
open private edge_ends_spec from Overfull.BoundaryCuts

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    (J : SimpleGraph V) [DecidableRel J.Adj] (lab : V→L)

private theorem singleton_cut (v : L) (e : (graph J lab).edgeSet) :
    e.val∈graphCutEdges J (portion lab (atLabel v)) ↔ incident (system J lab) v e := by
  rw [←cuts_equal,←cross_iff]
  have ne := loopless J lab e
  let A := system J lab
  change atLabel v (A.left e).1≠atLabel v (A.right e).1 ↔ _
  by_cases l : (A.left e).1=v <;> by_cases r : (A.right e).1=v
  · exact (ne (l.trans r.symm)).elim
  all_goals simp [A,atLabel,incident] at l r ⊢; tauto

omit [Fintype V] [DecidableEq V] [DecidableRel J.Adj] in
private theorem cut_degree (C : Circuit (system J lab)) (v : L) :
    (C.edges.filter (incident (system J lab) v)).card≤2 := by
  classical
  rw [incident_card _ _ (fun e _ =>loopless J lab e),circuit_incidences]
  have once := Multiset.nodup_iff_count_le_one.mp C.simple v
  change (visited (system J lab) C).count v≤1 at once
  omega

/-- The input positive slack is measured on the actual graph cut at
the chosen label. Its marked vertices need only contain the original
ends representing the exceptional incidences at that label. -/
theorem absorb_from_shore {R : Finset (graph J lab).edgeSet}
    (X : Exceptional (system J lab) R) (cs : I→Circuit (system J lab))
    (cover : ∀ e : (graph J lab).edgeSet,e∈R ∨ ∃ i,e∈(cs i).edges)
    (unique : ∀ i j e,e∈(cs i).edges → e∈(cs j).edges → i=j)
    (disjoint : ∀ i,Disjoint R.val (cs i).edges)
    (v : L) (Y : Finset V)
    (marked : ∀ f∈R, ∀ y : V, lab y=v → y∈f.val → y∈Y)
    (slack : let B := graphCutEdges J (portion lab (atLabel v))
      0<(B.card:ℤ)-2*∑ y∈Y,((B.filter fun e=>y∈e).card:ℤ)) :
    ∃ i, HasDecomposition (system J lab) (R.val+(cs i).edges) := by
  classical
  let A := system J lab
  let H := graph J lab
  let B := graphCutEdges J (portion lab (atLabel v))
  let owner (z : Sym2 V) : Option I := if h : z∈H.edgeSet then
    if found : ∃ i, (⟨z,h⟩ : H.edgeSet)∈(cs i).edges then some found.choose else none
    else none
  have physical {z : Sym2 V} (hz : z∈B) : z∈H.edgeSet := by
    change z∈graphCutEdges J _ at hz
    rw [←cuts_equal] at hz
    exact mem_edgeFinset.mp (mem_filter.mp hz).1
  have belongs (e : H.edgeSet) (i : I) : owner e.val=some i ↔ e∈(cs i).edges := by
    by_cases has : ∃ j,e∈(cs j).edges
    · simp only [owner,e.property,dite_eq_left,has,Option.some.injEq]
      exact ⟨fun eq=>eq ▸ has.choose_spec,fun h=>unique _ _ e has.choose_spec h⟩
    · have no : e∉(cs i).edges := fun h=>has ⟨i,h⟩
      simp [owner,e.property,has,no]
  have residual (z : Sym2 V) (hz : z∈B) (noneAt : owner z=none) : ∃ y∈Y,y∈z := by
    let e : H.edgeSet := ⟨z,physical hz⟩
    have er : e∈R := (cover e).resolve_right (by
      rintro ⟨i,hi⟩
      have eq : (some i : Option I)=none := ((belongs e i).mpr hi).symm.trans noneAt
      cases eq)
    have inc := (singleton_cut J lab v e).mp hz
    have endAt (x : V) (hx : lab x=v) (mem : x∈e.val) : ∃ y∈Y,y∈z := ⟨x,marked e er x hx mem,mem⟩
    obtain left|right := inc
    · apply endAt (graphEdgeEnds H e).1 left
      rw [←edge_ends_spec H e]; exact Sym2.mem_mk_left ..
    · apply endAt (graphEdgeEnds H e).2 right
      rw [←edge_ends_spec H e]; exact Sym2.mem_mk_right ..
  have two (i : I) : (B.filter (fun z=>owner z=some i)).card≤2 := by
    let native := ((cs i).edges.filter (incident A v)).toFinset
    let forget : H.edgeSet ↪ Sym2 V := ⟨Subtype.val,Subtype.val_injective⟩
    have sub : B.filter (fun z=>owner z=some i) ⊆ native.map forget := by
      intro z hz
      obtain ⟨hit,eq⟩ := mem_filter.mp hz
      let e : H.edgeSet := ⟨z,physical hit⟩
      exact mem_map.mpr ⟨e,Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
        ⟨(belongs e i).mp eq,(singleton_cut J lab v e).mp hit⟩),rfl⟩
    have le := card_le_card sub
    rw [card_map] at le
    exact le.trans ((Multiset.toFinset_card_le _).trans (cut_degree J lab (cs i) v))
  obtain ⟨i,visit,clean⟩ := BoundaryApplication.circuit_avoiding_marks B Y owner residual two slack
  obtain ⟨z,hz⟩ := visit
  obtain ⟨markedEdge,who⟩ := mem_filter.mp hz
  let e : H.edgeSet := ⟨z,physical markedEdge⟩
  have touches := (singleton_cut J lab v e).mp markedEdge
  have nonzero : 0<((cs i).edges.filter (incident A v)).card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨e,Multiset.mem_filter.mpr ⟨(belongs e i).mp who,touches⟩⟩
  have atV : v∈visited A (cs i) := by
    rw [incident_card A _ (fun t _=>loopless J lab t),circuit_incidences] at nonzero
    exact Multiset.count_pos.mp (by omega)
  refine ⟨i,X.absorb (cs i) (disjoint i) (fun t _=>loopless J lab t) (Or.inr ⟨v,atV,?_⟩)⟩
  intro p point t ht h f hf k
  have a := (hits J lab t p).mp h
  have b := (hits J lab f p).mp k
  have label : lab p.2=v := a.1.symm.trans point
  have atCut : t.val∈B := (singleton_cut J lab v t).mpr (h.elim
    (fun l=>Or.inl ((congrArg Prod.fst l).trans point)) (fun r=>Or.inr ((congrArg Prod.fst r).trans point)))
  exact clean t.val atCut ((belongs t i).mpr ht) p.2 (marked f hf p.2 label b.2) a.2

end Overfull.BoundaryCrossing
