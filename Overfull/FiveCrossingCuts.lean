import Overfull.FiveCrossingGraph
import Overfull.FiveAugment

/-! Applying the two boundary cut tests to the actual augmented
crossing graph after the vertex assignments have been made. -/

namespace Overfull.BoundaryCrossing

open Finset SimpleGraph ContractCircuit ColorCircuits
open scoped Classical
open private edge_ends_spec from Overfull.BoundaryCuts
open private cut_pair from Overfull.BoundaryApplication

variable {V L T : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (J : SimpleGraph V) [DecidableRel J.Adj] (lab : V→L)

private theorem cross_iff (s : L→Bool) (e : (graph J lab).edgeSet) :
    s ((system J lab).left e).1≠s ((system J lab).right e).1 ↔
      e.val∈graphCutEdges (graph J lab) (portion lab s) := by
  let H := graph J lab
  let x := (graphEdgeEnds H e).1
  let y := (graphEdgeEnds H e).2
  have adj : H.Adj x y := by apply H.mem_edgeSet.mp; rw [edge_ends_spec]; exact e.property
  change s (lab x)≠s (lab y) ↔ _∈graphCutEdges H _
  rw [←edge_ends_spec H e,cut_pair]
  change _ ↔ H.Adj x y ∧ ¬(x∈portion lab s ↔ y∈portion lab s)
  cases hx : s (lab x) <;> cases hy : s (lab y) <;> simp [portion,adj,hx,hy]

/-- Forgetting only the subtype annotation takes the native circuit
cut edge multiset to the graph-theoretic cut of the assigned union. -/
theorem physical_cut (s : L→Bool) :
    (RepairClasses.cut (system J lab) univ.val s).map Subtype.val =
      (graphCutEdges J (portion lab s)).val := by
  classical
  rw [←cuts_equal]
  let H := graph J lab
  let tag : H.edgeSet ↪ Sym2 V := ⟨Subtype.val,Subtype.val_injective⟩
  let B := univ.filter fun e : H.edgeSet => s ((system J lab).left e).1≠s ((system J lab).right e).1
  change (B.map tag).val=(graphCutEdges H (portion lab s)).val
  apply congrArg Finset.val
  ext e
  constructor
  · intro h
    obtain ⟨a,ha,eq⟩ := mem_map.mp h
    exact eq ▸ (cross_iff J lab s a).mp (mem_filter.mp ha).2
  · intro h
    let a : H.edgeSet := ⟨e,mem_edgeFinset.mp (mem_filter.mp h).1⟩
    exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,(cross_iff J lab s a).mpr h⟩,rfl⟩

theorem physical_marked (s : L→Bool) (p : Port L V) :
    ((RepairClasses.cut (system J lab) univ.val s).filter (Hits (system J lab) p)).card ≤
      ((graphCutEdges J (portion lab s)).filter (fun e => p.2∈e)).card := by
  classical
  let A := system J lab
  let B := RepairClasses.cut A univ.val s
  have le : (B.filter (Hits A p)).map Subtype.val ≤ (B.map Subtype.val).filter (fun e => p.2∈e) := by
    apply Multiset.le_filter.mpr
    refine ⟨Multiset.map_le_map (Multiset.filter_le _ _),?_⟩
    intro e he
    obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.mp he
    exact ((hits J lab f p).mp (Multiset.mem_filter.mp hf).2).2
  have card := Multiset.card_le_card le
  change (B.filter (Hits A p)).card≤_
  rw [Multiset.card_map] at card
  rw [show B.map Subtype.val=(graphCutEdges J (portion lab s)).val from physical_cut J lab s] at card
  exact card

/-- The original graph's assigned-union cut arithmetic suffices to
make the fully specified physical auxiliary-edge system Eulerian and
admissible. A port belonging to a physical auxiliary endpoint is
handled internally by the explicit construction. -/
theorem augmented_valid [Fintype T] (pin : T→Bool→L) (d : ℕ) (target : (L→Bool)→ℕ)
    (pairs : ∀ s, (BoundaryAugment.splitTypes pin s).card%2=target s%2)
    (maxDegree : ∀ v, J.degree v≤d)
    (parity : ∀ s, (graphCutEdges J (portion lab s)).card%2=(d*target s)%2)
    (odd : ∀ s, target s%2=1 → d≤(graphCutEdges J (portion lab s)).card)
    (even : ∀ s, target s%2=0 → ∀ v,
      2*((graphCutEdges J (portion lab s)).filter fun e=>v∈e).card≤(graphCutEdges J (portion lab s)).card) :
    EvenCuts (BoundaryAugment.system (system J lab) pin d) (BoundaryAugment.full (T:=T) d univ.val) ∧
      Admissible (BoundaryAugment.system (system J lab) pin d) (BoundaryAugment.full (T:=T) d univ.val) := by
  classical
  have size (s : L→Bool) : (RepairClasses.cut (system J lab) univ.val s).card=(graphCutEdges J (portion lab s)).card := by
    have eq := congrArg Multiset.card (physical_cut J lab s)
    simpa only [Multiset.card_map,Finset.card_val] using eq
  apply BoundaryAugment.valid _ pin d univ.val target pairs
  · intro s; rw [size]; exact parity s
  · intro s p
    apply (physical_marked J lab s p).trans
    have sub : (graphCutEdges J (portion lab s)).filter (fun e => p.2∈e) ⊆ J.incidenceFinset p.2 := by
      intro e he
      obtain ⟨cut,hit⟩ := mem_filter.mp he
      exact mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp (mem_filter.mp cut).1,hit⟩
    exact (card_le_card sub).trans ((J.card_incidenceFinset_eq_degree p.2) ▸ maxDegree p.2)
  · intro s h; rw [size]; exact odd s h
  · intro s h p
    rw [size]
    exact (Nat.mul_le_mul_left 2 (physical_marked J lab s p)).trans (even s h p.2)

end Overfull.BoundaryCrossing
