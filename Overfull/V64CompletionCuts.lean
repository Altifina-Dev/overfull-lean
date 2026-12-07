import Overfull.V64ContractionCounts

/-! Cuts with at least two detached vertices on either shore. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E)

theorem boundary_by_pairs [DecidableEq V] (X : Finset V) :
    (G.boundaryEdges X).card = ∑ x ∈ X, ∑ y ∈ Xᶜ, G.multiplicity x y := by
  classical
  have term (e : E) (x y : V) :
      (if G.Joins x y e then 1 else 0 : ℕ) =
        (if (G.ends e).1 = x then if (G.ends e).2 = y then 1 else 0 else 0) +
        (if (G.ends e).2 = x then if (G.ends e).1 = y then 1 else 0 else 0) := by
    have ne := G.loopless e
    simp only [Joins,Prod.ext_iff]
    split_ifs <;> grind
  have perEdge (e : E) : (∑ x ∈ X, ∑ y ∈ Xᶜ, if G.Joins x y e then 1 else 0 : ℕ) =
      if G.Crosses X e then 1 else 0 := by
    simp only [term,sum_add_distrib]
    simp_rw [Finset.sum_ite_irrel]
    by_cases ha : (G.ends e).1 ∈ X <;> by_cases hb : (G.ends e).2 ∈ X <;>
      simp [crosses_iff_ends,ha,hb]
  symm
  calc
    _ = ∑ x ∈ X, ∑ y ∈ Xᶜ, ∑ e, if G.Joins x y e then 1 else 0 := by
      simp [multiplicity,parallelEdges]
    _ = ∑ x ∈ X, ∑ e, ∑ y ∈ Xᶜ, if G.Joins x y e then 1 else 0 :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ e, ∑ x ∈ X, ∑ y ∈ Xᶜ, if G.Joins x y e then 1 else 0 := sum_comm
    _ = _ := by simp only [perEdge]; simp [boundaryEdges]

/-- The balanced pair multiplicities in the detached auxiliary graph force
every cut with two or more vertices on each side to exceed the target degree. -/
theorem detached_large_cut {D r t q : ℕ} (hr : 0 < r) (ht : Fintype.card V = t)
    (qBig : 100 ≤ q) (qt : q-1 ≤ t ∧ t ≤ q) (pred : q*r < D+3*r)
    (capacity : D ≤ r*(q-1)) (deg : ∀ v, D ≤ G.degree v+1)
    (balanced : G.MultiplicityLE r ∨ ∀ x y, x ≠ y → r ≤ G.multiplicity x y)
    (X : Finset V) (atLeast : 2 ≤ X.card) (smaller : 2*X.card ≤ t) :
    D < (G.boundaryEdges X).card := by
  classical
  let b := X.card
  have b2 : 2 ≤ b := atLeast
  have low : b+2 ≤ q-3 := by dsimp [b]; omega
  have lower := Nat.mul_le_mul_right r low
  have qsub : (q-3)*r+3*r = q*r := by rw [←Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have room : (b+1)*r + 1 ≤ D := by nlinarith only [lower,qsub,pred,hr]
  have four := Nat.mul_le_mul_right r (show 4 ≤ b+2 by omega)
  have strong : 2*r+2 < D := by nlinarith only [lower,qsub,pred,hr,four]
  rcases balanced with cap | dense
  · have edges := G.twice_inducedEdgeCount_le cap X
    have shore := G.sum_degree_shore X
    have degrees : b*D ≤ (∑ x ∈ X,G.degree x)+b := by
      simpa [b,sum_add_distrib] using sum_le_sum (s := X) (fun x _ => deg x)
    change 2*G.inducedEdgeCount X ≤ r*b*(b-1) at edges
    have expand : b*(b-1)+b=b*b := by rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_one_add_one (by omega)]
    have base := Nat.mul_le_mul_left (b-2) room
    have split : b-2+2=b := Nat.sub_add_cancel b2
    have dsplit := congrArg (fun z : ℕ => z*D) split
    have rsplit := congrArg (fun z : ℕ => z*r*(b+1)) split
    have ex := congrArg (fun z : ℕ => r*z) expand
    nlinarith only [edges,shore,degrees,base,dsplit,rsplit,ex,strong,split]
  · have floor : b*(t-b)*r ≤ (G.boundaryEdges X).card := by
      rw [G.boundary_by_pairs]
      have h := sum_le_sum (s := X) (fun x hx => sum_le_sum (s := Xᶜ) (fun y hy =>
        dense x y (fun eq => (mem_compl.mp hy) (eq ▸ hx))))
      simpa [b,card_compl,ht,Nat.mul_assoc] using h
    have side : 2 ≤ t-b := by dsimp [b]; omega
    have together : b+(t-b)=t := Nat.add_sub_of_le (by dsimp [b]; omega)
    have basic : 2*(t-2) ≤ b*(t-b) := by
      have m := Nat.mul_le_mul_right (t-b-2) b2
      have fac := congrArg (fun z : ℕ => b*z) (Nat.sub_add_cancel side)
      change b*((t-b-2)+2) = b*(t-b) at fac
      rw [Nat.mul_add] at fac
      omega
    have many := Nat.mul_le_mul_right r basic
    have strict := Nat.mul_lt_mul_of_pos_right (show q-1 < 2*(t-2) by omega) hr
    exact lt_of_le_of_lt capacity (by nlinarith only [floor,many,strict])

end Overfull.V64.Multigraph
