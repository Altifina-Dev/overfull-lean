import Overfull.Saturation
import Overfull.Corollaries
import Overfull.Critical

/-! A spanning two-factor through a prescribed edge of a just-overfull critical graph. -/

namespace Overfull.CriticalTwoFactor
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] {d : ℕ}

private def mono (H : SimpleGraph V) (f : H.lineGraph.Coloring (Fin d)) (c : Fin d) :
    SimpleGraph V where
  Adj x y := ∃ h : H.Adj x y, f ⟨s(x,y),h⟩=c
  symm := ⟨by
    rintro x y ⟨h,hc⟩
    refine ⟨h.symm,?_⟩
    exact (congrArg f (Subtype.ext (Sym2.eq_swap : s(y,x)=s(x,y)))).trans hc⟩
  loopless := ⟨by rintro x ⟨h,_⟩; exact h.ne rfl⟩

private theorem mono_degree (H : SimpleGraph V) [DecidableRel H.Adj]
    (f : H.lineGraph.Coloring (Fin d)) (c : Fin d) (v : V) :
    Nat.card ((mono H f c).neighborSet v) = if c ∈ missingColors H f v then 0 else 1 := by
  classical
  let M := mono H f c
  have only {x y} (hx : M.Adj v x) (hy : M.Adj v y) : x=y := by
    obtain ⟨ex,xc⟩ := hx
    obtain ⟨ey,yc⟩ := hy
    have eq := incidentColor_injective H f v (a₁:=⟨s(v,x),ex,Sym2.mem_mk_left ..⟩)
      (a₂:=⟨s(v,y),ey,Sym2.mem_mk_left ..⟩) (xc.trans yc.symm)
    have same := congrArg Subtype.val eq
    simpa [ey.ne] using same
  have miss : c ∈ missingColors H f v ↔ ¬ ∃ w, M.Adj v w := by
    rw [mem_missingColors]
    apply not_congr
    constructor
    · rintro ⟨⟨e,he,ve⟩,eq⟩
      obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp ve
      exact ⟨w,he,eq⟩
    · rintro ⟨w,h,eq⟩
      exact ⟨⟨s(v,w),h,Sym2.mem_mk_left ..⟩,eq⟩
  rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
  change M.degree v = _
  rw [← M.card_neighborFinset_eq_degree]
  by_cases no : c ∈ missingColors H f v
  · have empty : M.neighborFinset v=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun w hw => miss.mp no ⟨w,(M.mem_neighborFinset v w).mp hw⟩
    simp [empty,no]
  · obtain ⟨w,hw⟩ := not_not.mp (mt miss.mpr no)
    have one : M.neighborFinset v={w} := by
      ext z
      rw [mem_singleton,M.mem_neighborFinset]
      exact ⟨fun hz => only hz hw,fun eq => eq ▸ hw⟩
    simp [one,no]

private theorem degree_sup (A B : SimpleGraph V)
    (dis : ∀ u v, A.Adj u v → ¬B.Adj u v) (v : V) :
    Nat.card ((A⊔B).neighborSet v)=Nat.card (A.neighborSet v)+Nat.card (B.neighborSet v) := by
  classical
  have h : Disjoint (A.neighborFinset v) (B.neighborFinset v) := by
    apply Finset.disjoint_left.mpr
    intro w ha hb
    exact dis v w ((A.mem_neighborFinset v w).mp ha) ((B.mem_neighborFinset v w).mp hb)
  simp only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
  simp only [← card_neighborFinset_eq_degree,neighborFinset_sup,card_union_of_disjoint h]

private theorem single_degree {x y : V} (ne : x≠y) (v : V) :
    Nat.card ((edge x y).neighborSet v)=if v=x ∨ v=y then 1 else 0 := by
  classical
  rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
  rw [← card_neighborFinset_eq_degree]
  by_cases vx : v=x
  · subst v
    have hs : (edge x y).neighborFinset x={y} := by
      ext w
      simp [mem_neighborFinset,edge_adj,ne]
      grind
    simp [hs]
  by_cases vy : v=y
  · subst v
    have hs : (edge x y).neighborFinset y={x} := by
      ext w
      simp [mem_neighborFinset,edge_adj,Ne.symm ne]
      grind
    simp [hs]
  · have hs : (edge x y).neighborFinset v=∅ := by
      ext w
      simp [mem_neighborFinset,edge_adj,vx,vy]
    simp [hs,vx,vy]

private theorem intrinsic_degree {W : Type*} (K : SimpleGraph W) (v : W) (I : Fintype (K.neighborSet v)) :
    @SimpleGraph.degree W K v I=Nat.card (K.neighborSet v) := by
  let _ := I
  exact (K.card_neighborSet_eq_degree v).symm.trans Nat.card_eq_fintype_card.symm

/-- Tightness after deleting the edge makes each colour miss one vertex.
Two colours missing at its endpoints give a spanning two-factor through it. -/
theorem through_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    (minimal : EdgeMinimal G G.maxDegree) (odd : Odd (Fintype.card V))
    (just : Nat.card G.edgeSet=G.maxDegree*(Fintype.card V/2)+1) {x y : V} (xy : G.Adj x y) :
    ∃ K : SimpleGraph V, K≤G ∧ K.Adj x y ∧ K.IsRegularOfDegree 2 := by
  classical
  let H := G.deleteEdges {s(x,y)}
  have sub : H≤G := G.deleteEdges_le _
  have no : ¬H.Adj x y := fun h => (deleteEdges_adj.mp h).2 (Set.mem_singleton _)
  have strict : H<G := lt_of_le_of_ne sub (fun eq => no (eq.symm ▸ xy))
  obtain ⟨f⟩ := minimal.2 H strict
  have size : H.edgeFinset.card=G.maxDegree*(Fintype.card V/2) := by
    rw [Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet] at just
    have erase : H.edgeFinset=G.edgeFinset.erase s(x,y) := by
      ext e
      simp only [mem_edgeFinset,mem_erase,H,edgeSet_deleteEdges,Set.mem_sdiff,Set.mem_singleton_iff]
      tauto
    rw [erase,card_erase_of_mem (mem_edgeFinset.mpr xy)]
    omega
  have fewer {v w} (g : G.Adj v w) (h : ¬H.Adj v w) : H.degree v<G.maxDegree := by
    apply lt_of_lt_of_le _ (G.degree_le_maxDegree v)
    rw [←H.card_neighborFinset_eq_degree,←G.card_neighborFinset_eq_degree]
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => (G.mem_neighborFinset v z).mpr (sub ((H.mem_neighborFinset v z).mp hz)),?_⟩
    intro eq
    exact h ((H.mem_neighborFinset v w).mp (eq ▸ (G.mem_neighborFinset v w).mpr g))
  have missing v (small : H.degree v<G.maxDegree) : (missingColors H f v).Nonempty :=
    card_pos.mp (by rw [card_missingColors]; omega)
  obtain ⟨a,ha⟩ := missing x (fewer xy no)
  obtain ⟨b,hb⟩ := missing y (fewer xy.symm (fun h => no h.symm))
  have unique c v (hc : c ∈ missingColors H f v) w : c ∈ missingColors H f w ↔ w=v := by
    obtain ⟨z,_,uniq⟩ := Saturation.unique_missing H f odd size c
    exact ⟨fun hw => (uniq w hw).trans (uniq v hc).symm,fun eq => eq ▸ hc⟩
  have ab : a≠b := fun eq => xy.ne ((unique b y hb x).mp (eq ▸ ha))
  let A := mono H f a
  let B := mono H f b
  let E := edge x y
  have abdis u v (ea : A.Adj u v) (eb : B.Adj u v) : False := by
    obtain ⟨_,ca⟩ := ea
    obtain ⟨_,cb⟩ := eb
    exact ab (ca.symm.trans cb)
  have sm : A⊔B ≤ H := sup_le (fun _ _ h => h.choose) (fun _ _ h => h.choose)
  have edis u v (h : (A⊔B).Adj u v) (e : E.Adj u v) : False := by
    have hu := sm h
    rcases (edge_adj _ _ _ _).mp e with ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,_⟩
    · exact no hu
    · exact no hu.symm
  have eG : E≤G := (edge_le_iff G).mpr (Or.inr xy)
  refine ⟨(A⊔B)⊔E,sup_le (sm.trans sub) eG,Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,xy.ne⟩),?_⟩
  intro v
  apply Eq.trans (b := Nat.card (((A⊔B)⊔E).neighborSet v))
  · apply intrinsic_degree
  rw [degree_sup _ _ edis,degree_sup _ _ abdis]
  change Nat.card ((mono H f a).neighborSet v)+Nat.card ((mono H f b).neighborSet v)+Nat.card ((edge x y).neighborSet v)=2
  rw [mono_degree,mono_degree,single_degree xy.ne]
  have hva := unique a x ha v
  have hvb := unique b y hb v
  have ne := xy.ne
  split_ifs <;> grind

/-- Corollary 1.8 with the threshold and hypotheses inherited from
the just-overfull conclusion of the general characterization. -/
theorem two_factor_of_general (main : GeneralCharacterization) :
    ∃ n₀ : ℕ, 0<n₀ ∧ ∀ n≥n₀, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2*((n-1)/8)≤G.maxDegree → EdgeMinimal G G.maxDegree →
      (∀ v, ∃ w, G.Adj v w) → ∀ x y, G.Adj x y →
      ∃ K : SimpleGraph (Fin n), K≤G ∧ K.Adj x y ∧ K.IsRegularOfDegree 2 := by
  obtain ⟨n₀,pos,critical⟩ := just_overfull_of_general main
  refine ⟨n₀,pos,?_⟩
  intro n hn G _ threshold minimal neigh x y adj
  obtain ⟨odd,just⟩ := critical n hn G threshold minimal neigh
  exact through_edge G minimal (by simpa only [Fintype.card_fin] using odd)
    (by simpa only [Fintype.card_fin] using just) adj

end Overfull.CriticalTwoFactor
