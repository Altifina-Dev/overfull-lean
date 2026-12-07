import Overfull.V64SharpDeletionCounts
import Overfull.V64AttachmentBoundsCounts

/-! A tight block of order Δ in a simple multigraph is a clique. Its
two sides contribute their product to every cut, as in Theorem 10.1(2),(3). -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64
open scoped Classical

variable {V E : Type*} [Fintype E] (G : Multigraph V E)

theorem tight_clique {B : Finset V} {D : ℕ} (size : B.card = D)
    (tight : G.Tight D B) (simple : G.MultiplicityLE 1) :
    ∀ a ∈ B, ∀ b ∈ B, a ≠ b → G.multiplicity a b = 1 := by
  let J := G.inducedOn B
  have cap (u v : B) : J.multiplicity u v ≤ 1 :=
    (G.multiplicity_inducedOn B u v).trans_le (simple u.val v.val)
  have row (v : B) : ∑ u ∈ univ.erase v, J.multiplicity v u = J.degree v := by
    rw [←WeightedPartition.sum_multiplicity J v,←sum_erase_add _ _ (mem_univ v),J.multiplicity_self,add_zero]
  have upper (v : B) : J.degree v ≤ D-1 := calc
    _ = _ := (row v).symm
    _ ≤ ∑ _u ∈ univ.erase v, 1 := sum_le_sum (fun u _ => cap v u)
    _ = _ := by simp [card_erase_of_mem,size]
  have total : (∑ v, J.degree v) = ∑ _v : B, (D-1) := by
    rw [J.sum_degree]
    have mass := tight.2
    simpa only [Fintype.card_coe,sum_const,card_univ,smul_eq_mul,Multigraph.inducedEdgeCount,size] using mass
  have deg (v : B) : J.degree v = D-1 :=
    (sum_eq_sum_iff_of_le (fun u (_ : u ∈ (univ : Finset B)) => upper u)).mp total v (mem_univ _)
  intro x hx y hy diff
  let a : B := ⟨x,hx⟩
  let b : B := ⟨y,hy⟩
  have eq : (∑ u ∈ univ.erase a, J.multiplicity a u) = ∑ _u ∈ univ.erase a, 1 := by
    rw [row,deg]
    simp [card_erase_of_mem,size]
  have pair := (sum_eq_sum_iff_of_le (fun u (_ : u ∈ univ.erase a) => cap a u)).mp eq b
    (mem_erase.mpr ⟨fun h => diff (congrArg Subtype.val h).symm,mem_univ _⟩)
  exact (G.multiplicity_inducedOn B a b).symm.trans pair

theorem between_singles (A B : Finset V) (dis : Disjoint A B) :
    (G.edgesBetween A B).card = ∑ a : A, (G.edgesBetween {a.val} B).card := by
  apply G.edgesBetween_sum_partition dis (fun a : A => {a.val})
  · intro v
    simp only [mem_singleton]
    exact ⟨fun hv => ⟨⟨v,hv⟩,rfl⟩,fun ⟨a,eq⟩ => eq ▸ a.property⟩
  · intro u v diff
    simpa only [disjoint_singleton_left,mem_singleton] using fun h => diff (Subtype.ext h)

theorem between_of_clique {A B : Finset V} (dis : Disjoint A B)
    (full : ∀ a ∈ A, ∀ b ∈ B, G.multiplicity a b = 1) :
    (G.edgesBetween A B).card = A.card*B.card := by
  rw [between_singles G A B dis]
  have count (a : A) : (G.edgesBetween {a.val} B).card = B.card := by
    have away := disjoint_left.mp dis a.property
    rw [G.edgesBetween_comm,between_singles G B {a.val} (disjoint_singleton_right.mpr away)]
    have unit (b : B) : (G.edgesBetween {b.val} {a.val}).card = 1 := by
      rw [G.edgesBetween_comm,G.edgesBetween_singletons]
      exact full _ a.property _ b.property
    simp only [unit,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,Nat.mul_one]
  simp [count]

theorem cutProduct {B X : Finset V} {D : ℕ} (size : B.card = D)
    (tight : G.Tight D B) (simple : G.MultiplicityLE 1) :
    (G.edgesBetween (B ∩ X) (B \ X)).card = (B ∩ X).card*(B \ X).card := by
  apply between_of_clique
  · exact disjoint_left.mpr (fun x hi ho => (mem_sdiff.mp ho).2 (mem_inter.mp hi).2)
  · intro x hx y hy
    exact tight_clique G size tight simple _ (mem_inter.mp hx).1 _ (mem_sdiff.mp hy).1
      (fun eq => (mem_sdiff.mp hy).2 (eq ▸ (mem_inter.mp hx).2))

end Overfull.V69.Sharp
