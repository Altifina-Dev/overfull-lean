import Overfull.V64VertexDeletion
import Overfull.V64ContractionCounts
import Overfull.V64Endpoint

/-! The capacity obstruction and pair capacities for induced regular completions. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E)

omit [Fintype V] in
theorem degree_inducedOn_le (X : Finset V) (x : X) : (G.inducedOn X).degree x ≤ G.degree x := by
  let f (e : (G.inducedOn X).incidentEdges x) : G.incidentEdges x.val :=
    ⟨e.val.val,G.mem_incidentEdges.mpr ((G.incident_inducedOn_iff x e.val).1
      ((G.inducedOn X).mem_incidentEdges.mp e.property))⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext
    (congrArg (fun z : G.incidentEdges x.val => z.val) h))
  simpa only [degree,Fintype.card_coe] using Fintype.card_le_of_injective f inj

/-- In a regular host the deficiency of the induced old graph equals the
old–new cut. The new vertices therefore have enough total capacity. -/
theorem completion_necessary {D : ℕ} (h : G.Regular D) (X : Finset V) :
    (G.inducedOn X).deficiency D = (G.boundaryEdges X).card ∧
    (G.inducedOn X).deficiency D ≤ (Fintype.card V-X.card)*D := by
  classical
  let L := G.inducedOn X
  have deg : ∀ x, L.degree x ≤ D := fun x => (G.degree_inducedOn_le X x).trans (h x.val).le
  have total : L.deficiency D + 2*G.inducedEdgeCount X = X.card*D := by
    have ecount : 2*G.inducedEdgeCount X = ∑ x, L.degree x := by
      simpa only [Fintype.card_coe,inducedEdgeCount] using L.sum_degree.symm
    rw [ecount,deficiency,←sum_add_distrib]
    simp [Nat.sub_add_cancel (deg _)]
  have sumX := G.sum_degree_shore X
  have sumY := G.sum_degree_shore Xᶜ
  simp only [show ∀ x, G.degree x = D from h,sum_const,nsmul_eq_mul] at sumX sumY
  have same : G.boundaryEdges Xᶜ = G.boundaryEdges X := by
    ext e
    simp only [boundaryEdges,mem_filter,mem_univ,true_and,crosses_iff_ends,mem_compl]
    tauto
  rw [same,card_compl] at sumY
  change L.deficiency D = _ ∧ L.deficiency D ≤ _
  have eq : L.deficiency D = (G.boundaryEdges X).card := by
    apply Nat.add_left_cancel (n := 2*G.inducedEdgeCount X)
    rw [add_comm _ (L.deficiency D),total]
    exact sumX
  refine ⟨eq,eq ▸ ?_⟩
  exact (Nat.le_add_left _ _).trans sumY.ge

/-- The number of ordinary placeholder loops is an integer; their total
number of ends fits the available multiplicity of the new pairs. -/
theorem completion_pair_capacity {D r t : ℕ} (feasible : G.Feasible D)
    (defBound : G.deficiency D ≤ t*D) (parity : t%2 = G.order%2)
    (evenCap : Even G.order → D ≤ r*(t-1)) (allCap : D ≤ r*t) :
    Even (t*D-G.deficiency D) ∧ t*D-G.deficiency D ≤ r*t*(t-1) := by
  have total := deficiency_add_twice_edges feasible
  have parity' : (t*D)%2 = (G.order*D)%2 := by simp [Nat.mul_mod,parity]
  constructor
  · rw [Nat.even_iff]
    omega
  by_cases even : Even G.order
  · have cmp := Nat.mul_le_mul_left t (evenCap even)
    calc
      _ ≤ t*D := Nat.sub_le _ _
      _ ≤ t*(r*(t-1)) := cmp
      _ = _ := by ac_rfl
  · have oddOrder : Odd (univ : Finset V).card := by simpa [order] using Nat.not_even_iff_odd.mp even
    have nof := feasible.2 univ oddOrder
    rw [G.inducedEdgeCount_univ,card_univ] at nof
    have pos : 0 < G.order := Nat.pos_of_ne_zero (fun eq => by simp [order] at eq; simp [eq] at oddOrder)
    have decomp : D*(G.order-1)+D = G.order*D := by
      rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_one_add_one pos.ne',Nat.mul_comm]
    change 2*Fintype.card E ≤ D*(G.order-1) at nof
    have debt : D ≤ G.deficiency D := by omega
    by_cases zero : t=0
    · simp [zero]
    have split : (t-1)*D+D=t*D := by
      rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_one_add_one zero]
    have cmp := Nat.mul_le_mul_left (t-1) allCap
    calc
      _ ≤ (t-1)*D := by omega
      _ ≤ (t-1)*(r*t) := cmp
      _ = _ := Nat.mul_comm _ _

end Overfull.V64.Multigraph
