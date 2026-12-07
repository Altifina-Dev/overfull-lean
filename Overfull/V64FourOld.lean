import Overfull.V64RegularStructure
import Overfull.V64EdgesBetween
import Overfull.V64InducedTransfer
import Overfull.V64PetersenNeighbors
import Overfull.V64OriginalDeficiency
import Overfull.V64FiveTight
import Overfull.V64Main

/-! Claim 11.2 and the resulting proof of Theorem 1.1.
A multigraph without an edge `Δ`-coloring in the range of Theorem 1.4(2) is
completed to a regular multigraph by Lemma 7.2. The regular case gives five
tight odd sets there. One of them contains at least two new vertices, and
all vertices outside it are old. They include four tight odd sets and five
further vertices, which bounds the order and the total deficiency. The four
tight sets, the tight set they form with the five vertices, and its Petersen
quotient are carried back to the original graph. -/

namespace Overfull.V64

open Finset
open scoped Classical

/-- More than ten vertices outside `Y` put two of them in one of five sets
that omit exactly five vertices. -/
theorem exists_set_with_two_new {V : Type} [Fintype V] (X : Fin 5 → Finset V) (Y : Finset V)
    (five : ((univ : Finset V) \ univ.biUnion X).card = 5) (many : 10 < Yᶜ.card) :
    ∃ i, 2 ≤ (X i \ Y).card := by
  by_contra none
  have one (i : Fin 5) : (X i \ Y).card ≤ 1 := by
    by_contra h
    exact none ⟨i,by omega⟩
  have cover : Yᶜ ⊆ (univ.biUnion fun i => X i \ Y) ∪ (univ \ univ.biUnion X) := by
    intro v hv
    by_cases h : v ∈ univ.biUnion X
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact mem_union.mpr (Or.inl (mem_biUnion.mpr
        ⟨i,mem_univ _,mem_sdiff.mpr ⟨hi,mem_compl.mp hv⟩⟩))
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨mem_univ _,h⟩))
  have bound := (card_le_card cover).trans (card_union_le _ _)
  have small : (univ.biUnion fun i => X i \ Y).card ≤ 5 := by
    refine card_biUnion_le.trans ?_
    calc ∑ i : Fin 5, (X i \ Y).card ≤ ∑ _i : Fin 5, 1 := sum_le_sum fun i _ => one i
      _ = 5 := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega

/-- In a regular multigraph with the structure of Theorem 1.4(1), a vertex
`w` outside one of the five tight sets is joined by at least two copies to
the other vertices outside that set: its class in the quotient keeps two
neighbors in the Petersen graph when the vertex of that tight set is
deleted. -/
theorem two_edges_outside_tight_set {V E : Type} [Fintype V] [Fintype E] (K : Multigraph V E)
    {D : ℕ} (reg : K.Regular D) {X : Fin 5 → Finset V} (family : K.TightFamily D X)
    {b : ℕ} {R : Multigraph PetersenVertex (Fin b)} (petersen : PetersenObstruction R D)
    (quotient : K.PetersenQuotient univ X R none) (i₀ : Fin 5) {w : V} (hw : w ∉ X i₀) :
    2 ≤ (K.edgesBetween {w} ((X i₀)ᶜ.erase w)).card := by
  obtain ⟨π,labels,clauseA,clauseB,clauseC⟩ := quotient
  obtain ⟨ρ,hρ⟩ : ∃ ρ : V → PetersenVertex, ∀ v (h : v ∈ univ), π ⟨v,h⟩ = ρ v :=
    ⟨fun v => π ⟨v,mem_univ v⟩,fun v h => rfl⟩
  have memX (i : Fin 5) (v : V) : v ∈ X i ↔ ρ v = labels i := by
    rw [(clauseA i).2,mem_filter]
    constructor
    · rintro ⟨_,h,eq⟩
      rw [← hρ v h]
      exact eq
    · intro eq
      exact ⟨mem_univ _,mem_univ _,(hρ v (mem_univ v)).trans eq⟩
  have tz : ρ w ≠ labels i₀ := fun h => hw ((memX i₀ w).mpr h)
  obtain ⟨n₁,n₂,ne,n₁z,n₂z,n₁t,n₂t,adj₁,adj₂⟩ := petersen_two_neighbors (ρ w) (labels i₀) tz
  have edge (n : PetersenVertex) (nt : n ≠ ρ w) (adj : PetersenAdjacent (ρ w) n) :
      ∃ e, (ρ (K.ends e).1 = ρ w ∧ ρ (K.ends e).2 = n) ∨
        (ρ (K.ends e).1 = n ∧ ρ (K.ends e).2 = ρ w) := by
    have pos : 0 < R.multiplicity (ρ w) n := (petersen.2.2.1 (ρ w) n).mpr adj
    rw [← clauseC (ρ w) n nt.symm (Option.some_ne_none _) (Option.some_ne_none _)] at pos
    obtain ⟨e,he⟩ := card_pos.mp pos
    obtain ⟨h₁,h₂,pair⟩ := (mem_filter.mp he).2
    refine ⟨e,?_⟩
    rw [← hρ _ h₁,← hρ _ h₂]
    rcases pair with h | h
    · exact Or.inl ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
    · exact Or.inr ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  obtain ⟨e₁,pair₁⟩ := edge n₁ n₁t adj₁
  obtain ⟨e₂,pair₂⟩ := edge n₂ n₂t adj₂
  obtain ⟨T,hT⟩ : ∃ T : Finset V, ∀ v, v ∈ T ↔ ρ v = ρ w :=
    ⟨univ.filter fun v => ρ v = ρ w,fun v => by
      rw [mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩⟩
  have wT : w ∈ T := (hT w).mpr rfl
  have sub : T ⊆ (X i₀)ᶜ := by
    intro v hv
    rw [mem_compl,memX]
    rw [(hT v).mp hv]
    exact tz
  have cutT : (K.boundaryEdges T).card = D := by
    by_cases hr : ρ w ∈ Set.range labels
    · obtain ⟨i,hi⟩ := hr
      have same : T = X i := by
        ext v
        rw [hT,memX,hi]
      rw [same]
      exact K.boundary_of_tight_regular reg (family.1 i).2
    · have one : T.card = 1 := by
        have h := clauseB (ρ w) hr
        rw [ite_eq_right (Option.some_ne_none _)] at h
        rw [← h]
        symm
        apply card_bij (fun (v : (univ : Finset V)) _ => v.val)
        · intro v hv
          exact (hT v.val).mpr ((hρ v.val v.property).symm.trans (mem_filter.mp hv).2)
        · intro a _ c _ h
          exact Subtype.ext h
        · intro v hv
          exact ⟨⟨v,mem_univ v⟩,
            mem_filter.mpr ⟨mem_univ _,(hρ v (mem_univ v)).trans ((hT v).mp hv)⟩,rfl⟩
      obtain ⟨a,ha⟩ := card_eq_one.mp one
      have aw : w = a := by
        rw [ha] at wT
        exact mem_singleton.mp wT
      rw [ha,← aw,K.boundary_singleton,reg w]
  have inRest {n : PetersenVertex} (nz : n ≠ labels i₀) (nt : n ≠ ρ w) {v : V} (hn : ρ v = n) :
      v ∈ (X i₀)ᶜ \ T := by
    refine mem_sdiff.mpr ⟨mem_compl.mpr fun hB => nz (hn.symm.trans ((memX i₀ v).mp hB)),
      fun hv => nt (hn.symm.trans ((hT v).mp hv))⟩
  have between {n : PetersenVertex} (nz : n ≠ labels i₀) (nt : n ≠ ρ w) {e : E}
      (pair : (ρ (K.ends e).1 = ρ w ∧ ρ (K.ends e).2 = n) ∨
        (ρ (K.ends e).1 = n ∧ ρ (K.ends e).2 = ρ w)) :
      e ∈ K.edgesBetween T ((X i₀)ᶜ \ T) := by
    apply K.mem_edgesBetween.mpr
    rcases pair with h | h
    · exact Or.inl ⟨(hT _).mpr h.1,inRest nz nt h.2⟩
    · exact Or.inr ⟨inRest nz nt h.1,(hT _).mpr h.2⟩
  have distinct : e₁ ≠ e₂ := by
    rintro rfl
    rcases pair₁ with h | h <;> rcases pair₂ with k | k
    · exact ne (h.2.symm.trans k.2)
    · exact n₂t (k.1.symm.trans h.1)
    · exact n₁t (h.1.symm.trans k.1)
    · exact ne (h.1.symm.trans k.1)
  have two : 2 ≤ (K.edgesBetween T ((X i₀)ᶜ \ T)).card := by
    rw [← card_pair distinct]
    exact card_le_card (insert_subset_iff.mpr
      ⟨between n₁z n₁t pair₁,singleton_subset_iff.mpr (between n₂z n₂t pair₂)⟩)
  exact two.trans (K.edges_to_rest_le reg wT sub cutT)

/-- The complement of a tight odd set in a regular multigraph of even order
is tight. -/
theorem Multigraph.tight_compl {V E : Type*} [Fintype V] [Fintype E] (K : Multigraph V E)
    {D : ℕ} (reg : K.Regular D) (even : Even (Fintype.card V)) {B : Finset V}
    (tight : K.Tight D B) : K.Tight D Bᶜ := by
  have cut := K.boundary_of_tight_regular reg tight
  have shore := K.sum_degree_shore Bᶜ
  rw [sum_congr rfl (fun v _ => reg v),sum_const,smul_eq_mul,K.boundaryEdges_compl,cut] at shore
  obtain ⟨a,ha⟩ := even
  obtain ⟨c,hc⟩ := tight.1
  have le := card_le_univ B
  have size : Bᶜ.card = Fintype.card V - B.card := card_compl B
  refine ⟨⟨a - c - 1,by omega⟩,?_⟩
  obtain ⟨m,hm⟩ : ∃ m, Bᶜ.card = m + 1 := ⟨Bᶜ.card - 1,by omega⟩
  rw [hm,Nat.add_mul,Nat.one_mul] at shore
  rw [hm,Nat.add_sub_cancel,Nat.mul_comm D m]
  omega

/-- The order and deficiency bounds of Claim 11.2, from a regular completion
in which all vertices outside one of the five tight sets are old. -/
theorem four_old_counts {V E V' E' : Type} [Fintype V] [Fintype E] [Fintype V'] [Fintype E']
    {L : Multigraph V E} {K : Multigraph V' E'} {Y : Finset V'} {D r : ℕ} (hr : 0 < r)
    (induced : L.InducedAt K Y) (old : Y.card = Fintype.card V) (reg : K.Regular D)
    (Kcap : K.MultiplicityLE r) {X : Fin 5 → Finset V'} (family : K.TightFamily D X)
    (missing : ((univ : Finset V') \ univ.biUnion X).card = 5) {i₀ : Fin 5}
    (allOld : (X i₀)ᶜ ⊆ Y) :
    4 * evenOrder D r hr + 1 ≤ Fintype.card V ∧
    L.deficiency D + 4 * evenOrder D r hr * D ≤ Fintype.card V * D := by
  obtain ⟨i,j,eq⟩ := induced
  have q2 := evenOrder_two_le D hr
  have cutB : (K.boundaryEdges (X i₀)).card = D :=
    K.boundary_of_tight_regular reg (family.1 i₀).2
  have lower (k : Fin 5) : evenOrder D r hr - 1 ≤ (X k).card :=
    Multigraph.size_of_tight_family hr Kcap family k
  have total : (∑ k, (X k).card) + 5 = Fintype.card V' := by
    have union : (univ.biUnion X).card = ∑ k, (X k).card :=
      card_biUnion fun k _ l _ ne => family.2 k l ne
    have split := card_sdiff_add_card_eq_card (subset_univ (univ.biUnion X))
    rw [missing,card_univ,union] at split
    omega
  have rest := card_nsmul_le_sum (univ.erase i₀) (fun k => (X k).card) (evenOrder D r hr - 1)
    (fun k _ => lower k)
  have four : (univ.erase i₀).card = 4 := by
    rw [card_erase_of_mem (mem_univ i₀),card_univ,Fintype.card_fin]
  rw [four,smul_eq_mul] at rest
  have split := add_sum_erase univ (fun k => (X k).card) (mem_univ i₀)
  have compl : (X i₀)ᶜ.card = Fintype.card V' - (X i₀).card := card_compl _
  have inY := card_le_card allOld
  have leB := card_le_univ (X i₀)
  have first : 4 * evenOrder D r hr + 1 ≤ (X i₀)ᶜ.card := by omega
  refine ⟨by omega,?_⟩
  have defEq : L.deficiency D = (K.boundaryEdges Y).card := by
    have h := (K.completion_necessary reg Y).1
    rw [← eq,Multigraph.reindex_deficiency] at h
    exact h
  have cutY : (K.boundaryEdges Y).card ≤ D + (Y.card - (X i₀)ᶜ.card) * D := by
    have cover : K.boundaryEdges Y ⊆
        K.boundaryEdges (X i₀)ᶜ ∪ (Y \ (X i₀)ᶜ).biUnion K.incidentEdges := by
      intro e he
      have cross := (K.crosses_iff_ends Y e).mp (mem_filter.mp he).2
      have crossing {u v : V'} (hu : u ∈ Y) (hv : v ∉ Y)
          (ends : (u = (K.ends e).1 ∧ v = (K.ends e).2) ∨ (u = (K.ends e).2 ∧ v = (K.ends e).1)) :
          e ∈ K.boundaryEdges (X i₀)ᶜ ∪ (Y \ (X i₀)ᶜ).biUnion K.incidentEdges := by
        by_cases inside : u ∈ (X i₀)ᶜ
        · apply mem_union.mpr
          left
          apply mem_filter.mpr
          refine ⟨mem_univ _,(K.crosses_iff_ends _ e).mpr ?_⟩
          rcases ends with ⟨h1,h2⟩ | ⟨h1,h2⟩
          · exact ⟨Or.inl (h1 ▸ inside),fun both => hv (allOld (h2 ▸ both.2))⟩
          · exact ⟨Or.inr (h1 ▸ inside),fun both => hv (allOld (h2 ▸ both.1))⟩
        · apply mem_union.mpr
          right
          refine mem_biUnion.mpr ⟨u,mem_sdiff.mpr ⟨hu,inside⟩,K.mem_incidentEdges.mpr ?_⟩
          rcases ends with ⟨h1,_⟩ | ⟨h1,_⟩
          · exact Or.inl h1
          · exact Or.inr h1
      by_cases first : (K.ends e).1 ∈ Y
      · have second : (K.ends e).2 ∉ Y := fun h => cross.2 ⟨first,h⟩
        exact crossing first second (Or.inl ⟨rfl,rfl⟩)
      · have second : (K.ends e).2 ∈ Y := cross.1.resolve_left first
        exact crossing second first (Or.inr ⟨rfl,rfl⟩)
    have bound := (card_le_card cover).trans (card_union_le _ _)
    have incident : ((Y \ (X i₀)ᶜ).biUnion K.incidentEdges).card ≤ (Y \ (X i₀)ᶜ).card * D := by
      have degree (v : V') : (K.incidentEdges v).card = D := reg v
      refine card_biUnion_le.trans ?_
      rw [sum_congr rfl (fun v _ => degree v),sum_const,smul_eq_mul]
    rw [K.boundaryEdges_compl,cutB] at bound
    have sd : (Y \ (X i₀)ᶜ).card = Y.card - (X i₀)ᶜ.card := card_sdiff_of_subset allOld
    rw [sd] at incident
    omega
  have key : (Y.card - (X i₀)ᶜ.card + 1 + 4 * evenOrder D r hr) * D ≤ Fintype.card V * D :=
    Nat.mul_le_mul_right D (by omega)
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at key
  omega

/-- The four tight odd sets of Claim 11.2 in the original graph. In the
regular completion, the vertices outside one of the five tight sets are old.
The other four tight sets, the tight complement and the Petersen quotient
are carried back along the induced copy. -/
theorem four_old_structure {V E V' E' : Type} [Fintype V] [Fintype E] [Fintype V']
    [Fintype E'] {L : Multigraph V E} {K : Multigraph V' E'} {Y : Finset V'} {D : ℕ}
    (induced : L.InducedAt K Y) (reg : K.Regular D) (even : Even (Fintype.card V'))
    {X : Fin 5 → Finset V'} (family : K.TightFamily D X)
    (missing : ((univ : Finset V') \ univ.biUnion X).card = 5)
    {b : ℕ} {R : Multigraph PetersenVertex (Fin b)} (petersen : PetersenObstruction R D)
    (quotient : K.PetersenQuotient univ X R none) {i₀ : Fin 5} (allOld : (X i₀)ᶜ ⊆ Y) :
    ∃ (X₄ : Fin 4 → Finset V) (U : Finset V), L.TightFamily D X₄ ∧
      L.DescribedObstruction D X₄ (U,L.inducedEdges U) := by
  obtain ⟨ι,κ,hι,hκ,range,onto,ends,full⟩ := induced.exists_maps
  obtain ⟨π,labels,clauseA,clauseB,clauseC⟩ := quotient
  obtain ⟨ρ,hρ⟩ : ∃ ρ : V' → PetersenVertex, ∀ v (h : v ∈ univ), π ⟨v,h⟩ = ρ v :=
    ⟨fun v => π ⟨v,mem_univ v⟩,fun v h => rfl⟩
  have memX (l : Fin 5) (v : V') : v ∈ X l ↔ ρ v = labels l := by
    rw [(clauseA l).2,mem_filter]
    constructor
    · rintro ⟨_,h,eq⟩
      rw [← hρ v h]
      exact eq
    · intro eq
      exact ⟨mem_univ _,mem_univ _,(hρ v (mem_univ v)).trans eq⟩
  have σne (k : Fin 4) : i₀.succAbove k ≠ i₀ := Fin.succAbove_ne i₀ k
  have σinj : Function.Injective i₀.succAbove := Fin.succAbove_right_injective
  have subB (l : Fin 5) (h : l ≠ i₀) : X l ⊆ (X i₀)ᶜ := by
    intro v hv
    exact mem_compl.mpr fun hB => disjoint_left.mp (family.2 l i₀ h) hv hB
  have subY (l : Fin 5) (h : l ≠ i₀) : X l ⊆ Y := (subB l h).trans allOld
  have outB {v : V'} : v ∈ (X i₀)ᶜ ↔ ρ v ≠ labels i₀ := by
    rw [mem_compl,memX]
  refine ⟨fun k => univ.filter fun v => ι v ∈ X (i₀.succAbove k),
    univ.filter fun v => ι v ∈ (X i₀)ᶜ,⟨?_,?_⟩,rfl,?_,?_,?_,b,R,labels i₀,petersen,?_⟩
  · intro k
    refine ⟨?_,Multigraph.tight_pull hι hκ onto ends full (subY _ (σne k)) (family.1 _).2⟩
    rw [Multigraph.card_pull hι onto (subY _ (σne k))]
    exact (family.1 _).1
  · intro k l ne
    rw [disjoint_left]
    intro v hk hl
    exact disjoint_left.mp (family.2 _ _ (fun h => ne (σinj h))) (mem_filter.mp hk).2
      (mem_filter.mp hl).2
  · exact Multigraph.tight_pull hι hκ onto ends full allOld
      (K.tight_compl reg even (family.1 i₀).2)
  · intro v hv
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hv
    exact mem_filter.mpr ⟨mem_univ _,subB _ (σne k) (mem_filter.mp hk).2⟩
  · have same : (univ.filter fun v => ι v ∈ (X i₀)ᶜ) \
        univ.biUnion (fun k : Fin 4 => univ.filter fun v => ι v ∈ X (i₀.succAbove k)) =
        univ.filter fun v => ι v ∈ (univ : Finset V') \ univ.biUnion X := by
      ext v
      constructor
      · intro hv
        obtain ⟨hU,hX⟩ := mem_sdiff.mp hv
        have hB : ι v ∈ (X i₀)ᶜ := (mem_filter.mp hU).2
        refine mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨mem_univ _,fun hin => ?_⟩⟩
        obtain ⟨l,_,hl⟩ := mem_biUnion.mp hin
        by_cases h : l = i₀
        · exact mem_compl.mp hB (h ▸ hl)
        · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
          exact hX (mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨mem_univ _,hl⟩⟩)
      · intro hv
        have out := (mem_sdiff.mp (mem_filter.mp hv).2).2
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,mem_compl.mpr fun hB =>
          out (mem_biUnion.mpr ⟨i₀,mem_univ _,hB⟩)⟩,fun hin => ?_⟩
        obtain ⟨k,_,hk⟩ := mem_biUnion.mp hin
        exact out (mem_biUnion.mpr ⟨_,mem_univ _,(mem_filter.mp hk).2⟩)
    have sub : (univ : Finset V') \ univ.biUnion X ⊆ Y := fun v hv =>
      allOld (mem_compl.mpr fun hB => (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨i₀,mem_univ _,hB⟩))
    change ((univ.filter fun v => ι v ∈ (X i₀)ᶜ) \
      univ.biUnion (fun k : Fin 4 => univ.filter fun v => ι v ∈ X (i₀.succAbove k))).card = 5
    rw [same,Multigraph.card_pull hι onto sub,missing]
  · refine ⟨fun v => ρ (ι v.val),
      ⟨fun k => labels (i₀.succAbove k),fun k l h => σinj (labels.injective h)⟩,?_,?_,?_⟩
    · intro k
      refine ⟨fun h => σne k (labels.injective (Option.some.inj h)),?_⟩
      ext v
      rw [mem_filter,mem_filter]
      constructor
      · rintro ⟨_,hv⟩
        have inB : v ∈ univ.filter fun v => ι v ∈ (X i₀)ᶜ :=
          mem_filter.mpr ⟨mem_univ v,subB _ (σne k) hv⟩
        exact ⟨inB,inB,(memX _ _).mp hv⟩
      · rintro ⟨_,_,h⟩
        exact ⟨mem_univ _,(memX _ _).mpr h⟩
    · intro u hu
      by_cases uz : u = labels i₀
      · rw [ite_eq_left (congrArg some uz),card_eq_zero]
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        have inB : ι v.val ∈ (X i₀)ᶜ := (mem_filter.mp v.property).2
        exact outB.mp inB ((mem_filter.mp hv).2.trans uz)
      · rw [ite_eq_right (fun h => uz (Option.some.inj h))]
        have away : u ∉ Set.range labels := by
          rintro ⟨l,rfl⟩
          by_cases h : l = i₀
          · exact uz (congrArg labels h)
          · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
            exact hu (Set.mem_range.mpr ⟨k,rfl⟩)
        have one := clauseB u away
        rw [ite_eq_right (Option.some_ne_none u)] at one
        obtain ⟨a,ha⟩ := card_eq_one.mp one
        have ρa : ρ a.val = u := by
          have mem : a ∈ (univ : Finset (univ : Finset V')).filter (fun v => π v = u) := by
            rw [ha]
            exact mem_singleton_self a
          exact (hρ a.val a.property).symm.trans (mem_filter.mp mem).2
        have aB : a.val ∈ (X i₀)ᶜ := outB.mpr (by rw [ρa]; exact uz)
        obtain ⟨v₀,hv₀⟩ := onto a.val (allOld aB)
        apply card_eq_one.mpr
        refine ⟨⟨v₀,mem_filter.mpr ⟨mem_univ _,by rw [hv₀]; exact aB⟩⟩,?_⟩
        ext v
        rw [mem_filter,mem_singleton]
        constructor
        · rintro ⟨_,h⟩
          have inK : (⟨ι v.val,mem_univ _⟩ : (univ : Finset V')) ∈
              (univ : Finset (univ : Finset V')).filter (fun w => π w = u) :=
            mem_filter.mpr ⟨mem_univ _,(hρ _ _).trans h⟩
          rw [ha,mem_singleton] at inK
          have eqι : ι v.val = a.val := congrArg Subtype.val inK
          exact Subtype.ext (hι (eqι.trans hv₀.symm))
        · rintro rfl
          refine ⟨mem_univ _,?_⟩
          change ρ (ι v₀) = u
          rw [hv₀]
          exact ρa
    · intro u v ne uz vz
      have uz' : u ≠ labels i₀ := fun h => uz (congrArg some h)
      have vz' : v ≠ labels i₀ := fun h => vz (congrArg some h)
      rw [← clauseC u v ne (Option.some_ne_none _) (Option.some_ne_none _)]
      apply card_bij (fun e _ => κ e)
      · intro e he
        obtain ⟨_,h₁,h₂,pair⟩ := mem_filter.mp he
        have k1 : π ⟨(K.ends (κ e)).1,mem_univ _⟩ = ρ (ι (L.ends e).1) := by
          rw [hρ,ends e]
        have k2 : π ⟨(K.ends (κ e)).2,mem_univ _⟩ = ρ (ι (L.ends e).2) := by
          rw [hρ,ends e]
        refine mem_filter.mpr ⟨K.mem_inducedEdges.mpr ⟨mem_univ _,mem_univ _⟩,
          mem_univ _,mem_univ _,?_⟩
        rcases pair with h | h
        · exact Or.inl (Prod.ext (k1.trans (congrArg Prod.fst h))
            (k2.trans (congrArg Prod.snd h)))
        · exact Or.inr (Prod.ext (k1.trans (congrArg Prod.fst h))
            (k2.trans (congrArg Prod.snd h)))
      · intro a _ c _ h
        exact hκ h
      · intro f hf
        obtain ⟨_,h₁,h₂,pair⟩ := mem_filter.mp hf
        have pair' : (ρ (K.ends f).1 = u ∧ ρ (K.ends f).2 = v) ∨
            (ρ (K.ends f).1 = v ∧ ρ (K.ends f).2 = u) := by
          rw [← hρ _ h₁,← hρ _ h₂]
          rcases pair with h | h
          · exact Or.inl ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
          · exact Or.inr ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
        have in1 : (K.ends f).1 ∈ (X i₀)ᶜ := by
          apply outB.mpr
          rcases pair' with h | h
          · rw [h.1]
            exact uz'
          · rw [h.1]
            exact vz'
        have in2 : (K.ends f).2 ∈ (X i₀)ᶜ := by
          apply outB.mpr
          rcases pair' with h | h
          · rw [h.2]
            exact vz'
          · rw [h.2]
            exact uz'
        obtain ⟨e,rfl⟩ := full f (allOld in1) (allOld in2)
        rw [ends e] at in1 in2 pair'
        have m1 : (L.ends e).1 ∈ univ.filter fun v => ι v ∈ (X i₀)ᶜ :=
          mem_filter.mpr ⟨mem_univ _,in1⟩
        have m2 : (L.ends e).2 ∈ univ.filter fun v => ι v ∈ (X i₀)ᶜ :=
          mem_filter.mpr ⟨mem_univ _,in2⟩
        refine ⟨e,mem_filter.mpr ⟨L.mem_inducedEdges.mpr ⟨m1,m2⟩,m1,m2,?_⟩,rfl⟩
        rcases pair' with h | h
        · exact Or.inl (Prod.ext h.1 h.2)
        · exact Or.inr (Prod.ext h.1 h.2)

/-- The regular completion in the proof of Claim 11.2. A multigraph in the
range of the claim whose total deficiency allows the completion of Lemma 7.2
is induced in a regular multigraph with the structure of Theorem 1.4(1) in
which one of the five tight sets contains all new vertices. -/
theorem completion_with_old_complement (fiveTight : FiveTightTheorem)
    (ten : PlantholtTipnisTen) :
    ∀ c : ℝ, 0 < c → c < 1 → ∃ lam₁ : ℕ, ∀ (D r : ℕ) (hr : 0 < r), 0 < D → lam₁ * r ≤ D →
      ∀ (V E : Type) [Fintype V] [Fintype E] (L : Multigraph V E), L.Feasible D →
        L.MultiplicityLE r → ¬ L.Colorable D → (r:ℝ) * Fintype.card V ≤ (5-c)*D →
        L.deficiency D ≤ completionOrder D r hr (Fintype.card V) * D →
        ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (K : Multigraph V' E')
          (Y : Finset V') (X : Fin 5 → Finset V') (i₀ : Fin 5) (b : ℕ)
          (R : Multigraph PetersenVertex (Fin b)),
          L.InducedAt K Y ∧ Y.card = Fintype.card V ∧ K.Regular D ∧ K.Feasible D ∧
          K.MultiplicityLE r ∧ K.TightFamily D X ∧
          ((univ : Finset V') \ univ.biUnion X).card = 5 ∧ PetersenObstruction R D ∧
          K.PetersenQuotient univ X R none ∧ (X i₀)ᶜ ⊆ Y := by
  intro c cp c1
  obtain ⟨n₀,_,regular⟩ :=
    regular_structure fiveTight ten (c/2) (by linarith) (by linarith)
  obtain ⟨lam₀,complete⟩ := regular_completion
  refine ⟨max (max 99 n₀) (max lam₀ (Nat.ceil (6/c))),?_⟩
  intro D r hr hD large V E _ _ L feasible cap noColor dense deficit
  have scale {a : ℕ} (h : a ≤ max (max 99 n₀) (max lam₀ (Nat.ceil (6/c)))) : a * r ≤ D :=
    (Nat.mul_le_mul_right r h).trans large
  have l99 : 99 * r ≤ D := scale ((le_max_left _ _).trans (le_max_left _ _))
  have ln₀ : n₀ * r ≤ D := scale ((le_max_right _ _).trans (le_max_left _ _))
  have llam₀ : lam₀ * r ≤ D := scale ((le_max_left _ _).trans (le_max_right _ _))
  have lc : Nat.ceil (6/c) * r ≤ D := scale ((le_max_right _ _).trans (le_max_right _ _))
  have capacity := evenOrder_capacity D hr
  have pred := evenOrder_predecessor D hr
  have ql {a : ℕ} (h : a * r ≤ D) : a ≤ evenOrder D r hr - 1 := by
    have both : r * a ≤ r * (evenOrder D r hr - 1) := by
      rw [Nat.mul_comm]
      exact h.trans capacity
    exact Nat.le_of_mul_le_mul_left both hr
  have q99 := ql l99
  have q100 : 100 ≤ evenOrder D r hr := by omega
  have rpos : (0:ℝ) < r := by exact_mod_cast hr
  have Dpos : (0:ℝ) < D := by exact_mod_cast hD
  obtain ⟨V',E',instV,instE,K,Y,induced,count,reg,Kfeasible,Kcap,prop1,prop2⟩ :=
    complete D r hr hD q100 V E L feasible cap deficit
  obtain ⟨i,j,eq⟩ := induced
  have old : Y.card = Fintype.card V := by
    rw [← Fintype.card_coe Y]
    exact (Fintype.card_congr i).symm
  have order : Fintype.card V' =
      Fintype.card V + completionOrder D r hr (Fintype.card V) := by
    rw [← card_add_card_compl Y,old,count]
  have tLow : evenOrder D r hr - 1 ≤ completionOrder D r hr (Fintype.card V) := by
    unfold completionOrder
    split_ifs <;> omega
  have tHigh : completionOrder D r hr (Fintype.card V) ≤ evenOrder D r hr := by
    unfold completionOrder
    split_ifs <;> omega
  have KnoColor : ¬ K.Colorable D := by
    intro col
    have restricted := K.colorable_inducedOn col Y
    rw [← eq] at restricted
    exact noColor ((L.reindex_colorable i j).mp restricted)
  have Kdense : (r:ℝ) * Fintype.card V' ≤ (6 - c/2) * D := by
    have h1 : (r:ℝ) * completionOrder D r hr (Fintype.card V) ≤ D + 3 * r := by
      have nat : r * completionOrder D r hr (Fintype.card V) ≤ D + 3 * r := by
        have step := Nat.mul_le_mul_left r tHigh
        nlinarith only [step,pred]
      exact_mod_cast nat
    have h2 : 6 * (r:ℝ) ≤ c * D := by
      have ceil : (6/c : ℝ) ≤ Nat.ceil (6/c) := Nat.le_ceil _
      have nat : ((Nat.ceil (6/c) * r : ℕ) : ℝ) ≤ D := by exact_mod_cast lc
      push_cast at nat
      have step : (6/c) * (r:ℝ) ≤ D := (mul_le_mul_of_nonneg_right ceil rpos.le).trans nat
      rw [div_mul_eq_mul_div,div_le_iff₀ cp] at step
      linarith
    rw [order]
    push_cast
    linarith
  have Nlarge : n₀ ≤ Fintype.card V' := by
    have := ql ln₀
    omega
  obtain ⟨X,family,missing,_,b,R,petersen,quotient⟩ :=
    regular D r hr V' E' K Nlarge hD Kfeasible Kcap KnoColor reg Kdense
  have many : 10 < Yᶜ.card := by
    rw [count]
    omega
  obtain ⟨i₀,two⟩ := exists_set_with_two_new X Y missing many
  have cutB : (K.boundaryEdges (X i₀)).card = D :=
    K.boundary_of_tight_regular reg (family.1 i₀).2
  have fewOutside : ((X i₀)ᶜ \ Y).card ≤ 1 := by
    by_contra h
    have big := prop1 (X i₀) two (by omega)
    omega
  have Keven : Even (Fintype.card V') := K.even_order_of_regular_noOverfull hD reg Kfeasible.2
  have fiveD : r * Fintype.card V < 5 * D := by
    have real : (r:ℝ) * Fintype.card V < 5 * D := by
      have cD := mul_pos cp Dpos
      linarith
    exact_mod_cast real
  have allOld : (X i₀)ᶜ ⊆ Y := by
    intro w hw
    by_contra new
    have subY : (X i₀)ᶜ.erase w ⊆ Y := by
      intro v hv
      by_contra out
      have pair : ({v,w} : Finset V') ⊆ (X i₀)ᶜ \ Y := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_sdiff.mpr ⟨(mem_erase.mp hv).2,out⟩
        · rw [mem_singleton.mp hx]
          exact mem_sdiff.mpr ⟨hw,new⟩
      have size := card_le_card pair
      rw [card_pair (mem_erase.mp hv).1] at size
      omega
    have evenS : Even ((X i₀)ᶜ.erase w).card := by
      obtain ⟨a',ha'⟩ := Keven
      obtain ⟨b',hb'⟩ := (family.1 i₀).2.1
      have le := card_le_univ (X i₀)
      have cS : ((X i₀)ᶜ.erase w).card = Fintype.card V' - (X i₀).card - 1 := by
        rw [card_erase_of_mem hw,card_compl]
      exact ⟨a' - b' - 1,by omega⟩
    have cutS : (K.boundaryEdges (insert w ((X i₀)ᶜ.erase w))).card = D := by
      rw [insert_erase hw,K.boundaryEdges_compl]
      exact cutB
    have atMost := prop2 fiveD llam₀ ((X i₀)ᶜ.erase w) w subY evenS new cutS
    have atLeast := two_edges_outside_tight_set K reg family petersen quotient i₀
      (mem_compl.mp hw)
    omega
  exact ⟨V',E',instV,instE,K,Y,X,i₀,b,R,⟨i,j,eq⟩,old,reg,Kfeasible,Kcap,family,missing,
    petersen,quotient,allOld⟩

/-- Claim 11.2. A feasible multigraph `H` of multiplicity at most `r` and
order `m ≤ (5-c)Δ/r` without an edge `Δ`-coloring has four disjoint
nontrivial tight odd sets which, with five further vertices, form a tight
odd set `U`; contracting the four sets in `H[U]` gives `R₀ - z` for some
`R₀ ∈ ℛ_Δ`. Moreover `m ≥ 4q+1` and `df(H) ≤ (m-4q)Δ`. If the deficiency
exceeded the bound of Lemma 7.2, Lemma 7.1 would add edges until equality,
which contradicts the last estimate. -/
theorem four_old (fiveTight : FiveTightTheorem)
    (ten : PlantholtTipnisTen) :
    ∀ c : ℝ, 0 < c → c < 1 → ∃ lam₁ : ℕ, ∀ (D r : ℕ) (hr : 0 < r), 0 < D → lam₁ * r ≤ D →
      ∀ (V E : Type) [Fintype V] [Fintype E] (H : Multigraph V E), H.Feasible D →
        H.MultiplicityLE r → ¬ H.Colorable D → (r:ℝ) * Fintype.card V ≤ (5-c)*D →
        (∃ (X : Fin 4 → Finset V) (U : Finset V), H.TightFamily D X ∧
          H.DescribedObstruction D X (U,H.inducedEdges U)) ∧
        4 * evenOrder D r hr + 1 ≤ Fintype.card V ∧
        H.deficiency D + 4 * evenOrder D r hr * D ≤ Fintype.card V * D := by
  intro c cp c1
  obtain ⟨lam₁,core⟩ := completion_with_old_complement fiveTight ten c cp c1
  refine ⟨lam₁,?_⟩
  intro D r hr hD large V E _ _ H feasible cap noColor dense
  have bounded : ∀ (V E : Type) [Fintype V] [Fintype E] (L : Multigraph V E), L.Feasible D →
      L.MultiplicityLE r → ¬ L.Colorable D → (r:ℝ) * Fintype.card V ≤ (5-c)*D →
      L.deficiency D ≤ completionOrder D r hr (Fintype.card V) * D →
      (∃ (X : Fin 4 → Finset V) (U : Finset V), L.TightFamily D X ∧
        L.DescribedObstruction D X (U,L.inducedEdges U)) ∧
      4 * evenOrder D r hr + 1 ≤ Fintype.card V ∧
      L.deficiency D + 4 * evenOrder D r hr * D ≤ Fintype.card V * D := by
    intro V E _ _ L feasible cap noColor dense deficit
    obtain ⟨V',E',instV,instE,K,Y,X,i₀,b,R,induced,old,reg,Kfeasible,Kcap,family,missing,
      petersen,quotient,allOld⟩ := core D r hr hD large V E L feasible cap noColor dense deficit
    exact ⟨four_old_structure induced reg
      (K.even_order_of_regular_noOverfull hD reg Kfeasible.2) family missing petersen quotient
      allOld,four_old_counts hr induced old reg Kcap family missing allOld⟩
  by_cases small : H.deficiency D ≤ completionOrder D r hr (Fintype.card V) * D
  · exact bounded V E H feasible cap noColor dense small
  · exfalso
    have capacity := evenOrder_capacity D hr
    have q2 := evenOrder_two_le D hr
    obtain ⟨b,hb⟩ := evenOrder_even D hr
    have tLow : evenOrder D r hr - 1 ≤ completionOrder D r hr (Fintype.card V) := by
      unfold completionOrder
      split_ifs <;> omega
    have parity : H.order % 2 = completionOrder D r hr (Fintype.card V) % 2 := by
      unfold completionOrder Multigraph.order
      split_ifs with h
      · obtain ⟨a,ha⟩ := h
        omega
      · obtain ⟨a,ha⟩ := Nat.not_even_iff_odd.mp h
        omega
    obtain ⟨F,instF,L,j,Lfeasible,Lcap,Ldef,ends⟩ :=
      Multigraph.augment_to_capacity H hr hD cap feasible
        (capacity.trans (Nat.mul_le_mul_left r tLow)) (by omega) parity
    have LnoColor : ¬ L.Colorable D := fun col =>
      noColor (Multigraph.restrict_coloring_of_preserved_labels H L j ends col)
    have result := (bounded V F L Lfeasible Lcap LnoColor dense Ldef.le).2.2
    rw [Ldef,← Nat.add_mul] at result
    have sum := Nat.le_of_mul_le_mul_right result hD
    have Dpos : (0:ℝ) < D := by exact_mod_cast hD
    have fiveD : r * Fintype.card V < 5 * D := by
      have real : (r:ℝ) * Fintype.card V < 5 * D := by
        have cD := mul_pos cp Dpos
        linarith
      exact_mod_cast real
    have short : Fintype.card V < 5 * (evenOrder D r hr - 1) := by
      have h : r * Fintype.card V < r * (5 * (evenOrder D r hr - 1)) :=
        calc r * Fintype.card V < 5 * D := fiveD
          _ ≤ 5 * (r * (evenOrder D r hr - 1)) := Nat.mul_le_mul_left 5 capacity
          _ = r * (5 * (evenOrder D r hr - 1)) := Nat.mul_left_comm 5 r _
      exact Nat.lt_of_mul_lt_mul_left h
    omega

/-- The prescribed-degree form of Theorem 1.1, from Theorem 6.1 and the
theorem of Plantholt and Tipnis on ten vertices: four tight odd sets
of at least `q-1` vertices and five further vertices do not fit into the
order allowed by the degree bound. -/
theorem prescribedDegree_of_fiveTight (fiveTight : FiveTightTheorem)
    (ten : PlantholtTipnisTen) :
    PrescribedDegreeColoring := by
  obtain ⟨lam₁,bound⟩ := four_old fiveTight ten (1/2)
    (by norm_num) (by norm_num)
  refine ⟨max 165 (8 * lam₁ + 32),by omega,?_⟩
  intro r n m D hr hn G cap feasible threshold
  have hD : 0 < D := Nat.zero_lt_of_lt threshold
  by_contra bad
  have n165 : 165 ≤ n := (le_max_left _ _).trans hn
  have nlam : 8 * lam₁ + 32 ≤ n := (le_max_right _ _).trans hn
  have density := general_density hD hr n165 threshold
  have dense : (r:ℝ) * Fintype.card (Fin n) ≤ (5-(1/2:ℝ))*D := by
    have realDensity : (2:ℝ)*n*r < 9*D := by exact_mod_cast density
    rw [Fintype.card_fin]
    linarith
  have large : lam₁ * r ≤ D := by
    have h : lam₁ ≤ 2 * ((n-1)/8) - 1 := by omega
    calc lam₁ * r = r * lam₁ := Nat.mul_comm _ _
      _ ≤ r * (2 * ((n-1)/8) - 1) := Nat.mul_le_mul_left r h
      _ ≤ D := threshold.le
  have lower := (bound D r hr hD large (Fin n) (Fin m) G feasible cap bad dense).2.1
  rw [Fintype.card_fin] at lower
  have q2 := evenOrder_two_le D hr
  exact general_count_impossible hD hr threshold (by omega)

/-- Theorem 1.1, from Theorem 6.1 and the theorem of Plantholt and Tipnis
on ten vertices. -/
theorem general_of_fiveTight (fiveTight : FiveTightTheorem)
    (ten : PlantholtTipnisTen) :
    GeneralCharacterization := by
  obtain ⟨N,pos,color⟩ := prescribedDegree_of_fiveTight fiveTight ten
  refine ⟨N,pos,?_⟩
  intro r n m hr hn G cap threshold
  rw [G.chromaticIndex_eq_maxDegree_iff]
  exact ⟨fun h => G.noOverfull_of_colorable h,
    fun no => color r n m G.maxDegree hr hn G cap ⟨G.degree_le_maxDegree,no⟩ threshold⟩

/-- Theorem 1.1, from Theorem 4.1 and the theorem of Plantholt and Tipnis
on ten vertices. -/
theorem general_of_boundary (boundary : BoundaryAlternativeTheorem)
    (ten : PlantholtTipnisTen) :
    GeneralCharacterization :=
  general_of_fiveTight (fiveTight_of_boundary boundary) ten

end Overfull.V64
