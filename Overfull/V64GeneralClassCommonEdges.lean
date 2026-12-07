import Overfull.V64GeneralClassCommonEdgeCount

/-! The lower bound on the number of copies whose individual deletion
allows a degree-coloring, including the exact surviving quotient count. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {G : Overfull.V64.Multigraph V E}

theorem critical_common_edge_bounds {D r : ℕ} (hr : 0 < r) (large : 70*r < D)
    (feasible : G.Feasible D) (cap : G.MultiplicityLE r) (bad : ¬ G.Colorable D) (cls : G.GeneralStructure D)
    (X : Fin 4 → Finset V) (family : G.TightFamily D X) :
    let I := interiorCopies (G := G) X
    let all := G.commonCriticalEdges D
    (2*evenOrder D r hr*D-3*r+1 ≤ all.card) ∧
    ∃ C A : Finset V, C.card = 4 ∧ Disjoint (univ.biUnion X) C ∧
      (A.card = 1 ∨ A.card = 2) ∧ Disjoint (univ.biUnion X ∪ C) A ∧
      (∀ U, G.MinimalObstruction D U ↔ ∃ v ∈ A, U = (insert v (univ.biUnion X ∪ C),G.inducedEdges (insert v (univ.biUnion X ∪ C)))) ∧
      (A.card = 1 → (all \ I).card = 4*D) ∧
      (A.card = 2 → ∃ h, 1 ≤ h ∧ h ≤ 3*r-1 ∧ (all \ I).card + h = 4*D) := by
  classical
  intro I all
  obtain ⟨C,A,cSize,cDis,card,dis,classify⟩ := one_or_two_critical feasible cap large bad cls X family
  let T := univ.biUnion X ∪ C
  let J (u : V) := (insert u T,G.inducedEdges (insert u T))
  have minimal {u : V} (hu : u ∈ A) : G.MinimalObstruction D (J u) := (classify _).mpr ⟨u,hu,rfl⟩
  have outside {u : V} (hu : u ∈ A) : u ∉ T := fun h => disjoint_left.mp dis h hu
  have allmem (e : E) : e ∈ all ↔ ∀ u ∈ A, e ∈ G.inducedEdges (insert u T) := by
    change e ∈ G.commonCriticalEdges D ↔ _
    simp only [commonCriticalEdges,mem_filter,mem_univ,true_and]
    constructor
    · exact fun h u hu => h _ (minimal hu)
    · intro h U crit
      obtain ⟨u,hu,rfl⟩ := (classify U).mp crit
      exact h u hu
  have sub : I ⊆ all := by
    intro e he
    obtain ⟨a,b⟩ := G.mem_inducedEdges.mp (interiorCopies_subset X he)
    exact (allmem e).mpr fun _ _ => G.mem_inducedEdges.mpr
      ⟨mem_insert_of_mem (mem_union_left _ a),mem_insert_of_mem (mem_union_left _ b)⟩
  have one (card₁ : A.card = 1) : (all \ I).card = 4*D := by
    obtain ⟨u,hu⟩ := card_eq_one.mp card₁
    have mem : u ∈ A := hu ▸ mem_singleton_self u
    have edgeSet : all = G.inducedEdges (insert u T) := by
      ext e
      rw [allmem,hu]
      simp
    have count := described_edges_outside_interiors family ((cls.2 _ family (J u)).mp (minimal mem))
    have sum := card_sdiff_add_card_eq_card sub
    rw [edgeSet] at sum ⊢
    change (G.inducedEdges (insert u T)).card = I.card+4*D at count
    omega
  have two (card₂ : A.card = 2) : ∃ h, 1 ≤ h ∧ h ≤ 3*r-1 ∧ (all \ I).card + h = 4*D := by
    obtain ⟨u,v,ne,pair⟩ := card_eq_two.mp card₂
    have hu : u ∈ A := pair ▸ mem_insert_self _ _
    have hv : v ∈ A := pair ▸ mem_insert_of_mem (mem_singleton_self _)
    have edgeSet : all = G.inducedEdges T := by
      ext e
      rw [allmem,pair]
      constructor
      · intro hit
        have first := G.mem_inducedEdges.mp (hit u (mem_insert_self ..))
        have second := G.mem_inducedEdges.mp (hit v (mem_insert_of_mem (mem_singleton_self v)))
        simp only [mem_insert] at first second
        apply G.mem_inducedEdges.mpr
        grind
      · intro hit a _
        exact G.mem_inducedEdges.mpr ⟨mem_insert_of_mem (G.mem_inducedEdges.mp hit).1,
          mem_insert_of_mem (G.mem_inducedEdges.mp hit).2⟩
    rw [edgeSet]
    obtain ⟨h,pos,small,_,count⟩ := two_shore_common_count hr large feasible cap family cSize cDis u v ne
      (outside hu) (outside hv) ((cls.2 _ family (J u)).mp (minimal hu)) ((cls.2 _ family (J v)).mp (minimal hv)) (minimal hu)
    exact ⟨h,pos,small,count⟩
  refine ⟨?_,C,A,cSize,cDis,card,dis,classify,one,two⟩
  let q := evenOrder D r hr
  have qmin : 2 ≤ q := evenOrder_two_le D hr
  have cardB : 4*(q-1) ≤ (univ.biUnion X).card := by
    rw [card_biUnion (fun i _ j _ ne => family.2 i j ne)]
    simpa using sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ => size_of_tight_family hr cap family i)
  have size := G.interiorCopies_identity family
  change 2*I.card+4*D = _ at size
  have capacity := Nat.mul_le_mul_right D cardB
  have expand : 4*(q-1)*D = 4*(q-2)*D+4*D := by rw [← Nat.add_mul]; congr 1
  rw [expand] at capacity
  have inner : 2*(q-2)*D ≤ I.card := by nlinarith only [capacity,size]
  have sum := card_sdiff_add_card_eq_card sub
  have qD : 2*q*D = 2*(q-2)*D+4*D := by rw [← Nat.add_mul]; congr 1
  change 2*q*D-3*r+1 ≤ all.card
  rw [qD]
  rcases card with c | c
  · have := one c
    omega
  · obtain ⟨h,_,small,count⟩ := two c
    omega

end Overfull.V64.Multigraph
