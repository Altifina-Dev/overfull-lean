import Overfull.V64TightUncrossing
import Overfull.V64SheetDegrees
import Mathlib.Order.Preorder.Finite

/-! Lemma 7.1. A maximal tight set through one deficient vertex bounds
the deficiency inside it. If no pair can be augmented, every deficient
vertex outside it consumes a full parallel bundle at that vertex. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [DecidableEq V] [Fintype E] (G : Multigraph V E)

/-- Add one new labeled copy, preserving both endpoints of every old copy. -/
def addCopy (u v : V) (ne : u ≠ v) : Multigraph V (Option E) where
  ends := fun e => e.elim (u,v) G.ends
  loopless := by rintro (_|e); exact ne; exact G.loopless e

private theorem option_filter (p : Option E → Prop) :
    (univ.filter p).card = (univ.filter fun e => p (some e)).card + if p none then 1 else 0 := by
  classical
  calc
    _ = ∑ e, if p e then 1 else 0 := by simp
    _ = _ := by rw [Fintype.sum_option]; simp [add_comm]

@[simp] theorem degree_addCopy (u v : V) (ne : u ≠ v) (x : V) :
    (G.addCopy u v ne).degree x = G.degree x + if x = u ∨ x = v then 1 else 0 := by
  classical
  unfold degree incidentEdges
  convert option_filter (fun e => (G.addCopy u v ne).Incident x e) using 1
  congr! 4

@[simp] theorem multiplicity_addCopy (u v : V) (ne : u ≠ v) (x y : V) :
    (G.addCopy u v ne).multiplicity x y =
      G.multiplicity x y + if (u,v) = (x,y) ∨ (u,v) = (y,x) then 1 else 0 := by
  classical
  unfold multiplicity parallelEdges
  convert option_filter (fun e => (G.addCopy u v ne).Joins x y e) using 1
  congr! 4

@[simp] theorem inducedEdgeCount_addCopy (u v : V) (ne : u ≠ v) (X : Finset V) :
    (G.addCopy u v ne).inducedEdgeCount X =
      G.inducedEdgeCount X + if u ∈ X ∧ v ∈ X then 1 else 0 := by
  classical
  unfold inducedEdgeCount inducedEdges
  convert option_filter (fun e : Option E => ((G.addCopy u v ne).ends e).1 ∈ X ∧
    ((G.addCopy u v ne).ends e).2 ∈ X) using 1 <;> congr! 4

omit [DecidableEq V] in
private theorem tight_singleton (Δ : ℕ) (u : V) : G.Tight Δ {u} := by
  have empty : G.inducedEdges {u} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have x := G.mem_inducedEdges.mp he
    simp only [mem_singleton] at x
    exact G.loopless e (x.1.trans x.2.symm)
  simp [Tight, inducedEdgeCount, empty]

private theorem good_pair {Δ r : ℕ} (f : G.Feasible Δ) (cap : G.MultiplicityLE r)
    {u v : V} (ne : u ≠ v) (du : G.degree u < Δ) (dv : G.degree v < Δ)
    (room : G.multiplicity u v < r) (separate : ∀ X, G.Tight Δ X → u ∈ X → v ∉ X) :
    (G.addCopy u v ne).Feasible Δ ∧ (G.addCopy u v ne).MultiplicityLE r := by
  classical
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x
    rw [degree_addCopy]
    split_ifs with h
    · rcases h with rfl|rfl <;> omega
    · simpa using f.1 x
  · intro X odd
    rw [inducedEdgeCount_addCopy]
    split_ifs with h
    · have lt := lt_of_le_of_ne (f.2 X odd) (fun eq => separate X ⟨odd,eq⟩ h.1 h.2)
      obtain ⟨k,hk⟩ := odd
      have n : X.card-1 = 2*k := by omega
      rw [n, show Δ*(2*k) = 2*(Δ*k) by ac_rfl] at lt ⊢
      omega
    · simpa using f.2 X odd
  · intro x y
    rw [multiplicity_addCopy]
    split_ifs with h
    · have symm : G.multiplicity v u = G.multiplicity u v := by
        unfold multiplicity
        congr 1
        ext e
        simp [parallelEdges, Joins, or_comm]
      rcases h with h|h <;> rcases Prod.mk.inj h with ⟨rfl,rfl⟩ <;> omega
    · simpa using cap x y

/-- Under the manuscript's deficiency bound, a new labeled edge may be added
on the same vertex set within the multiplicity and all odd-set constraints. -/
theorem capacity_augmentation [Fintype V] {r Δ t : ℕ} (_hr : 0 < r) (_hp : 0 < Δ)
    (f : G.Feasible Δ) (cap : G.MultiplicityLE r) (capacity : Δ ≤ r*t)
    (deficit : t*Δ < G.deficiency Δ) :
    ∃ (u v : V) (ne : u ≠ v),
      (G.addCopy u v ne).Feasible Δ ∧ (G.addCopy u v ne).MultiplicityLE r := by
  classical
  have existsLow : ∃ u, G.degree u < Δ := by
    by_contra! h
    have all (v : V) : Δ-G.degree v = 0 := Nat.sub_eq_zero_of_le (h v)
    simp [deficiency,all] at deficit
  obtain ⟨u,du⟩ := existsLow
  obtain ⟨S,sub,maximal⟩ := Finite.exists_le_maximal (p := G.Tight Δ) (G.tight_singleton Δ u)
  have us : u ∈ S := singleton_subset_iff.mp sub
  let T := univ.filter fun v => v ∉ S ∧ G.degree v < Δ
  have separate (v : V) (hv : v ∈ T) (X : Finset V) (tight : G.Tight Δ X) (ux : u ∈ X) :
      v ∉ X := by
    have joint := G.tight_union_at_deficient f maximal.1 tight us ux du
    have back := maximal.2 joint (subset_union_left : S ⊆ S ∪ X)
    exact fun vx => (mem_filter.mp hv).2.1 (back (mem_union_right _ vx))
  by_contra! impossible
  have full (v : V) (hv : v ∈ T) : r ≤ G.multiplicity u v := by
    by_contra! small
    have ne : u ≠ v := fun eq => (mem_filter.mp hv).2.1 (eq ▸ us)
    have ok := G.good_pair f cap ne du (mem_filter.mp hv).2.2 small (separate v hv)
    exact impossible u v ne ok.1 ok.2
  have saturated : T.card*r ≤ G.degree u := by
    calc
      _ = ∑ _v ∈ T, r := by simp
      _ ≤ ∑ v ∈ T, G.multiplicity u v := sum_le_sum full
      _ ≤ ∑ v, G.multiplicity u v := sum_le_sum_of_subset_of_nonneg (subset_univ T) (by simp)
      _ = G.degree u := WeightedPartition.sum_multiplicity G u
  have few : T.card < t := by
    by_contra! many
    have := Nat.mul_le_mul_right r many
    rw [Nat.mul_comm r t] at capacity
    omega
  have dis : Disjoint S T := disjoint_left.mpr fun _ hs ht => (mem_filter.mp ht).2.1 hs
  have keep : G.deficiency Δ = ∑ v ∈ S ∪ T, (Δ - G.degree v) := by
    symm
    apply sum_subset (subset_univ _)
    intro v _ hv
    have notS : v ∉ S := fun hs => hv (mem_union_left _ hs)
    have high : Δ ≤ G.degree v := by
      by_contra! low
      exact hv (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,notS,low⟩))
    exact Nat.sub_eq_zero_of_le high
  have outside : (∑ v ∈ T, (Δ-G.degree v)) ≤ T.card*Δ := by
    simpa using sum_le_sum (s := T) (fun v _ => Nat.sub_le Δ (G.degree v))
  rw [keep,sum_union dis] at deficit
  have inside := G.deficiency_on_tight_le f maximal.1
  have room := Nat.mul_le_mul_right Δ (show T.card+1 ≤ t by omega)
  rw [Nat.add_mul, Nat.one_mul] at room
  omega

end Overfull.V64.Multigraph
