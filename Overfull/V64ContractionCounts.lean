import Overfull.V64TightContraction
import Overfull.V64TightUncrossing

/-! Degree, deficiency and odd-set counts under simultaneous contraction of
disjoint nonempty tight odd sets. Singleton fibers retain the other vertices. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V W E : Type*} [Fintype V] [Fintype E] (G : Overfull.V64.Multigraph V E) (π : V → W)
local notation "Q" => G.contract π
local notation "B" => vertexFiber π

noncomputable def boundaryEdges (X : Finset V) : Finset E := univ.filter (G.Crosses X)

omit [Fintype V] in
theorem crosses_iff_ends (X : Finset V) (e : E) :
    G.Crosses X e ↔ ((G.ends e).1 ∈ X ∨ (G.ends e).2 ∈ X) ∧
      ¬ ((G.ends e).1 ∈ X ∧ (G.ends e).2 ∈ X) := by
  simp [Crosses,Incident,exists_or, and_or_left]

omit [Fintype V] in
theorem sum_degree_shore (X : Finset V) :
    ∑ v ∈ X, G.degree v = 2 * G.inducedEdgeCount X + (G.boundaryEdges X).card := by
  have count : (G.boundaryEdges X).card = ∑ e, if G.Crosses X e then 1 else 0 := by
    simp [boundaryEdges]
  rw [G.sum_ends,G.count_internal,count,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [endsIn,internal,crosses_iff_ends]
  split_ifs <;> grind

noncomputable def liftedShore (X : Finset W) : Finset V :=
  univ.filter fun v => π v ∈ X

@[simp] theorem mem_liftedShore (X : Finset W) (v : V) : v ∈ liftedShore π X ↔ π v ∈ X := by
  simp [liftedShore]

theorem sum_vertexFibers (X : Finset W) (f : V → ℕ) :
    ∑ w ∈ X, ∑ v ∈ B w, f v = ∑ v ∈ liftedShore π X, f v := by
  simp only [vertexFiber,liftedShore,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp

theorem card_liftedShore (X : Finset W) :
    (liftedShore π X).card = ∑ w ∈ X, (B w).card := by
  simpa using (sum_vertexFibers π X (fun _ => 1)).symm

omit [Fintype V] in
private theorem sum_surviving (f : E → ℕ) :
    ∑ e : G.SurvivingEdge π, f e.val =
      ∑ e, if π (G.ends e).1 ≠ π (G.ends e).2 then f e else 0 := by
  let T := univ.filter fun e => π (G.ends e).1 ≠ π (G.ends e).2
  rw [← sum_subtype T (by simp [T]) f, sum_filter]

omit [Fintype V] in
private theorem degree_contract_indicator (w : W) : (Q).degree w =
    ∑ e, if π (G.ends e).1 ≠ π (G.ends e).2 ∧
      (w = π (G.ends e).1 ∨ w = π (G.ends e).2) then 1 else 0 := by
  let f (e : E) : ℕ := if w = π (G.ends e).1 ∨ w = π (G.ends e).2 then 1 else 0
  calc
    _ = ∑ e : G.SurvivingEdge π, f e.val := by
      simp [degree, incidentEdges, f]
      congr 1
      ext e
      simp only [mem_filter,mem_univ,true_and]
      rfl
    _ = _ := by
      rw [G.sum_surviving]
      apply sum_congr rfl
      intro e _
      simp [f,ite_and]

theorem sum_degree_vertexFiber (w : W) :
    ∑ v ∈ B w, G.degree v = 2 * G.inducedEdgeCount (B w) + (Q).degree w := by
  rw [G.sum_ends, G.count_internal, G.degree_contract_indicator, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [endsIn,internal,mem_vertexFiber]
  split_ifs <;> grind

omit [Fintype V] in
private theorem induced_contract_indicator (X : Finset W) : (Q).inducedEdgeCount X =
    ∑ e, if π (G.ends e).1 ≠ π (G.ends e).2 ∧ π (G.ends e).1 ∈ X ∧
      π (G.ends e).2 ∈ X then 1 else 0 := by
  let f (e : E) : ℕ := if π (G.ends e).1 ∈ X ∧ π (G.ends e).2 ∈ X then 1 else 0
  calc
    _ = ∑ e : G.SurvivingEdge π, f e.val := by
      rw [(Q).count_internal]
      rfl
    _ = _ := by
      rw [G.sum_surviving]
      apply sum_congr rfl
      intro e _
      simp [f,ite_and]

theorem inducedEdgeCount_liftedShore (X : Finset W) :
    G.inducedEdgeCount (liftedShore π X) =
      (Q).inducedEdgeCount X + ∑ w ∈ X, G.inducedEdgeCount (B w) := by
  simp only [G.count_internal, G.induced_contract_indicator]
  rw [sum_comm (s := X), ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [internal,mem_liftedShore,mem_vertexFiber]
  by_cases same : π (G.ends e).1 = π (G.ends e).2
  · simp [same]
  · have no (w : W) : ¬ (π (G.ends e).1 = w ∧ π (G.ends e).2 = w) :=
      fun h => same (h.1.trans h.2.symm)
    simp [same,no]

variable {d : ℕ} (hG : G.Feasible d) (tight : ∀ w : W, G.Tight d (vertexFiber π w))
include hG tight

theorem contracted_degree_deficiency (w : W) :
    (Q).degree w + (∑ v ∈ B w, (d - G.degree v)) = d := by
  rw [sum_tsub_distrib _ (fun v _ => hG.1 v)]
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
  have localCount := G.sum_degree_vertexFiber π w
  rw [(tight w).2] at localCount
  have all := sum_le_sum (s := B w) (fun v _ => hG.1 v)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at all
  have addOne : (B w).card - 1 + 1 = (B w).card := by have := (tight w).1.pos; omega
  have product := congrArg (fun n => d * n) addOne
  simp only [Nat.mul_add,Nat.mul_one] at product
  rw [Nat.mul_comm (B w).card d] at *
  omega

theorem deficiency_contract [Fintype W] :
    (Q).deficiency d = G.deficiency d := by
  have each (w : W) : d - (Q).degree w = ∑ v ∈ B w, (d-G.degree v) := by
    have := G.contracted_degree_deficiency π hG tight w
    omega
  have all : liftedShore π univ = univ := by ext v; simp
  simp only [deficiency,each,sum_vertexFibers,all]

theorem feasible_contract : (Q).Feasible d := by
  refine ⟨fun w => ?_,fun X odd => ?_⟩
  · have := G.contracted_degree_deficiency π hG tight w
    omega
  · let extra := ∑ w ∈ X, ((B w).card - 1)
    have addOne (w : W) : (B w).card - 1 + 1 = (B w).card := by have := (tight w).1.pos; omega
    have size : (liftedShore π X).card = extra + X.card := by
      rw [card_liftedShore]
      calc
        _ = ∑ w ∈ X, ((B w).card - 1 + 1) := sum_congr rfl fun w _ => (addOne w).symm
        _ = _ := by simp [sum_add_distrib,extra]
    have oddLift : Odd (liftedShore π X).card := by
      rw [card_liftedShore,Nat.odd_iff,Finset.sum_nat_mod]
      have one (w : W) : (B w).card % 2 = 1 := Nat.odd_iff.mp (tight w).1
      simpa only [one,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one] using Nat.odd_iff.mp odd
    have cap := hG.2 _ oddLift
    rw [G.inducedEdgeCount_liftedShore, Nat.mul_add, mul_sum] at cap
    have inside : (∑ w ∈ X, 2 * G.inducedEdgeCount (B w)) = d * extra := by
      rw [mul_sum]
      exact sum_congr rfl fun w _ => (tight w).2
    rw [inside] at cap
    have ex : (liftedShore π X).card - 1 = extra + (X.card - 1) := by have := odd.pos; omega
    rw [ex,Nat.mul_add] at cap
    omega

end Overfull.V64.Multigraph
