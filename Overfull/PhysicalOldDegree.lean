import Overfull.PhysicalBipartite

/-! Sparse physical reserve degree controls the directed input to the
circulation extension, including both alternatives in the ordinary case. -/
namespace Overfull.PhysicalAbsorber

open Finset SimpleGraph PhysicalPieces SwitchAssembly
open Overfull.FormalCirculation.Load Overfull.FormalCirculation.Parameters
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] (G : SimpleGraph V)

private theorem count_ids {E U R : Type} [Fintype E] (f : E → U) (id : E ↪ R × Bool)
    (nearby : U → Finset R) (eligible : ∀ e, (id e).1∈nearby (f e)) (x : U) :
    count (fun e => f e=x)≤2*(nearby x).card := by
  classical
  rw [count,Nat.card_eq_fintype_card,Fintype.card_subtype]
  calc
    _ ≤ ((nearby x) ×ˢ (univ : Finset Bool)).card :=
      card_le_card_of_injOn id (fun e he => mem_product.mpr ⟨(show f e=x from (mem_filter.mp he).2) ▸ eligible e,mem_univ _⟩) id.injective.injOn
    _ = _ := by simp [Nat.mul_comm]

private theorem degree_ids {E U R : Type} [Fintype E] (f g : E → U) (id : E ↪ R × Bool)
    (nearby : U → Finset R) (start : ∀ e, (id e).1∈nearby (f e)) (finish : ∀ e, (id e).1∈nearby (g e)) (x : U) :
    originalDegree f g x≤4*(nearby x).card := by
  have a := count_ids f id nearby start x
  have b := count_ids g id nearby finish x
  unfold originalDegree
  omega

/-- Count the actual resources incident at an augmented vertex against its
distinct forbidden neighbors. The physical resource map is injective. -/
theorem incident_bound (base : Finset (Resource G C)) (F : Finset (Sym2 (V ⊕ C)))
    (covered : ∀ e∈base, physical G e∈F) (v : V ⊕ C) :
    (base.filter (fun e => v∈physical G e)).card≤(HostTrails.forbiddenNeighbors F v).card := by
  classical
  let nearby := base.filter (fun e => v∈physical G e)
  have choose (e : nearby) : ∃ y : V ⊕ C, physical G e.val=s(v,y) := by
    have hv := (mem_filter.mp e.property).2
    obtain ⟨⟨x,y⟩,eq⟩ := Sym2.mk_surjective (physical G e.val)
    rw [←eq] at hv
    rcases Sym2.mem_iff.mp hv with h|h
    · exact ⟨y,h.symm ▸ eq.symm⟩
    · exact ⟨x,h.symm ▸ eq.symm.trans Sym2.eq_swap⟩
  choose other eq using choose
  let map (e : nearby) : HostTrails.forbiddenNeighbors F v :=
    ⟨other e,by
      have h : s(v,other e)∈F := eq e ▸ covered e.val (mem_filter.mp e.property).1
      simpa [HostTrails.forbiddenNeighbors] using h⟩
  have inj : Function.Injective map := by
    intro e a h
    have y : other e=other a := congrArg Subtype.val h
    exact Subtype.ext (physical_injective G ((eq e).trans ((congrArg (fun w => s(v,w)) y).trans (eq a).symm)))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective map inj

abbrev reserve (O : Finset G.edgeSet) (F : Finset (V × C)) := O.disjSum F

omit [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] in
private theorem at_src {E U : Type} (source target : E → U) (mark : U → Mark V C)
    (id : E → Resource G C) (edge : ∀ e, s((mark (source e)).physical,(mark (target e)).physical)=physical G (id e))
    (e : E) : (mark (source e)).physical∈physical G (id e) ∧ (mark (target e)).physical∈physical G (id e) := by
  rw [←edge e]
  exact ⟨Sym2.mem_mk_left _ _,Sym2.mem_mk_right _ _⟩

/-- For a physical projected directed input with at most two copies of a
resource, its formal maximum degree is at most four times the true reserve
degree, uniformly at original vertices and colors. -/
theorem projected_degree {E U : Type} [Fintype E] (source target : E → U) (mark : U → Mark V C)
    (id : E ↪ Resource G C × Bool) (base : Finset (Resource G C)) (ids : ∀ e, (id e).1∈base)
    (edge : ∀ e, s((mark (source e)).physical,(mark (target e)).physical)=physical G (id e).1)
    (F : Finset (Sym2 (V ⊕ C))) (covered : ∀ e∈base, physical G e∈F)
    (d : ℕ) (degree : ∀ v, (HostTrails.forbiddenNeighbors F v).card≤d) (x : U) :
    originalDegree source target x≤4*d := by
  let nearby (u : U) := base.filter (fun e => (mark u).physical∈physical G e)
  have ends := at_src G source target mark (fun e => (id e).1) edge
  have a := degree_ids source target id nearby (fun e => mem_filter.mpr ⟨ids e,(ends e).1⟩)
    (fun e => mem_filter.mpr ⟨ids e,(ends e).2⟩) x
  exact a.trans (Nat.mul_le_mul_left 4 ((incident_bound G base F covered _).trans (degree _)))

end Overfull.PhysicalAbsorber
