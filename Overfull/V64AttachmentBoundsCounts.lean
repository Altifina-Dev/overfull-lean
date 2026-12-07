import Overfull.V64EdgesBetween
import Overfull.V64SheetDegrees
import Overfull.V64RegularStructure

/-! Partition boundary labels by their original endpoint classes, retaining
the number of parallel labels in a quotient. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E W : Type*} [Fintype E] (G : Overfull.V64.Multigraph V E)

theorem edgesBetween_singletons (a b : V) :
    G.edgesBetween {a} {b} = G.parallelEdges a b := by
  ext e
  simp [edgesBetween,parallelEdges,Joins,Prod.ext_iff]

/-- In a disjoint vertex partition each boundary label has exactly one
source class. The destination set need not be a union of classes. -/
theorem edgesBetween_sum_partition [Fintype W] {U Y : Finset V} (dis : Disjoint U Y)
    (pieces : W → Finset V) (partition : ∀ v, v ∈ U ↔ ∃ w, v ∈ pieces w)
    (apart : ∀ i j, i ≠ j → Disjoint (pieces i) (pieces j)) :
    (G.edgesBetween U Y).card = ∑ w, (G.edgesBetween (pieces w) Y).card := by
  have sub (w : W) : pieces w ⊆ U := fun _ h => (partition _).mpr ⟨w,h⟩
  have eq : G.edgesBetween U Y = univ.biUnion (fun w => G.edgesBetween (pieces w) Y) := by
    ext e
    simp only [mem_biUnion,mem_univ,true_and,mem_edgesBetween]
    rw [partition,partition]
    aesop
  rw [eq,card_biUnion]
  intro i _ j _ ne
  change Disjoint (G.edgesBetween (pieces i) Y) (G.edgesBetween (pieces j) Y)
  rw [G.edgesBetween_comm (pieces i),G.edgesBetween_comm (pieces j)]
  exact G.disjoint_edgesBetween (dis.symm.mono_right (sub i)) (apart i j ne)

theorem singleton_edgesBetween_le {U : Finset V} {x : V} (outside : x ∉ U) {r : ℕ} (cap : G.MultiplicityLE r) :
    (G.edgesBetween {x} U).card ≤ r*U.card := by
  classical
  have neq : Disjoint U {x} := by simpa using outside
  have cover (v : V) : v ∈ U ↔ ∃ a : U, v ∈ ({a.val} : Finset V) := by simp
  have apart (a b : U) (ne : a ≠ b) : Disjoint ({a.val} : Finset V) {b.val} := by
    simpa using (fun eq => ne (Subtype.ext eq) : a.val ≠ b.val)
  rw [G.edgesBetween_comm {x} U,G.edgesBetween_sum_partition neq _ cover apart]
  calc
    _ ≤ ∑ _ : U, r := sum_le_sum (fun a _ => (congrArg card (G.edgesBetween_singletons a.val x)).le.trans (cap _ _))
    _ = _ := by simp [Nat.mul_comm]

variable [Fintype V] (π : V → W)

theorem edgesBetween_fibers {a b : W} (ne : a ≠ b) :
    (G.edgesBetween (vertexFiber π a) (vertexFiber π b)).card = (G.contract π).multiplicity a b := by
  rw [G.multiplicity_contract π ne]
  apply congrArg card
  ext e
  simp [edgesBetween,Prod.ext_iff]

/-- Bounding the original degrees bounds the degree of any contracted
tight fiber, independently of the other fibers. -/
theorem degree_contract_of_tight_fiber {D : ℕ} (degrees : ∀ v, G.degree v ≤ D) {w : W}
    (tight : G.Tight D (vertexFiber π w)) : (G.contract π).degree w ≤ D := by
  let B := vertexFiber π w
  have localCount := G.sum_degree_vertexFiber π w
  rw [tight.2] at localCount
  have upper := sum_le_sum (s := B) (fun v _ => degrees v)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at upper
  have size : B.card-1+1 = B.card := by have := tight.1.pos; change 0 < B.card at this; omega
  have full : D*(B.card-1)+D = B.card*D := by
    calc
      _ = D*(B.card-1+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ = _ := (congrArg (D*·) size).trans (Nat.mul_comm ..)
  change (∑ v ∈ B, G.degree v) = D*(B.card-1) + (G.contract π).degree w at localCount
  omega

end Overfull.V64.Multigraph
