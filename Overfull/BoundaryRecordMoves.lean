import Overfull.BoundaryRecords
import Overfull.BalancePaletteCounts

/-! Whole colour classes and simultaneous vertex reassignments in §4.2. -/

namespace Overfull.BoundaryRecords

open Finset SimpleGraph
open scoped Classical

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    {J : SimpleGraph V} [DecidableRel J.Adj] {d : ℕ}

noncomputable def crossingColors (f : J.lineGraph.Coloring (Fin d)) (lab : V → L) (R : Finset (Fin d)) (x : V) :=
  R.filter fun c => ∃ y, ∃ h : J.Adj x y, lab x≠lab y ∧ f ⟨s(x,y),h⟩=c

noncomputable def record (f : J.lineGraph.Coloring (Fin d)) (lab : V → L) (T : Finset V) (c : Fin d) :=
  (T ×ˢ (univ : Finset L)).filter fun (z : V×L) => ∃ y, ∃ h : J.Adj z.1 y, lab z.1≠lab y ∧ lab y=z.2 ∧ f ⟨s(z.1,y),h⟩=c

omit [Fintype V] [DecidableRel J.Adj] in
private theorem same_neighbor (f : J.lineGraph.Coloring (Fin d)) {x y z : V}
    (hy : J.Adj x y) (hz : J.Adj x z) (eq : f ⟨s(x,y),hy⟩=f ⟨s(x,z),hz⟩) : y=z := by
  by_contra ne
  have e : J.lineGraph.Adj ⟨s(x,y),hy⟩ ⟨s(x,z),hz⟩ := lineGraph_adj_iff_exists.mpr
    ⟨fun h => ne (Sym2.congr_right.mp (congrArg (fun e : J.edgeSet => e.val) h)),x,Sym2.mem_mk_left ..,Sym2.mem_mk_left ..⟩
  exact f.valid e eq

/-- A record gives at most one destination for a given vertex. -/
theorem record_unique (f : J.lineGraph.Coloring (Fin d)) (lab : V → L) (T : Finset V)
    {c : Fin d} {x : V} {i j : L} (hi : (x,i)∈record f lab T c) (hj : (x,j)∈record f lab T c) : i=j := by
  obtain ⟨y,hy,_,yi,col⟩ := (mem_filter.mp hi).2
  obtain ⟨z,hz,_,zj,col'⟩ := (mem_filter.mp hj).2
  exact yi.symm.trans ((congrArg lab (same_neighbor f hy hz (col.trans col'.symm))).trans zj)

/-- At a vertex not moved by the common record, at most five small entry
frequencies contribute to the initial crossing degree. -/
theorem few_crossing_at_unmoved (f : J.lineGraph.Coloring (Fin d)) (lab : V → L) (T : Finset V)
    (A : Finset (V×L)) (R : Finset (Fin d)) (frequency : ∀ e∉A,
      800*(R.filter fun c => e∈record f lab T c).card ≤ R.card) {x : V} (xt : x∈T)
    (notMoved : x∉A.image Prod.fst) :
    800*(crossingColors f lab R x).card ≤ Fintype.card L * R.card := by
  let rows (i : L) := R.filter (fun c => (x,i)∈record f lab T c)
  have cover : crossingColors f lab R x ⊆ univ.biUnion rows := by
    intro c hc
    obtain ⟨cr,y,h,neq,eq⟩ := mem_filter.mp hc
    refine mem_biUnion.mpr ⟨lab y,mem_univ _,mem_filter.mpr ⟨cr,mem_filter.mpr ⟨?_,y,h,neq,rfl,eq⟩⟩⟩
    exact mem_product.mpr ⟨xt,mem_univ _⟩
  have localB (i : L) : 800*(rows i).card≤R.card :=
    frequency _ (fun h => notMoved (mem_image_of_mem Prod.fst h))
  have sum := sum_le_sum (s := univ) (fun i _ => localB i)
  rw [←mul_sum,sum_const,card_univ,nsmul_eq_mul] at sum
  exact (Nat.mul_le_mul_left 800 ((card_le_card cover).trans card_biUnion_le)).trans sum

private noncomputable def forbiddenColors (f : J.lineGraph.Coloring (Fin d)) (U : Finset V) :=
  (univ.filter (fun e : J.edgeSet => e.val.toFinset ⊆ U)).image f

private theorem forbidden_bound (f : J.lineGraph.Coloring (Fin d)) (U : Finset V) :
    (forbiddenColors f U).card ≤ U.card.choose 2 := by
  let inner := univ.filter (fun e : J.edgeSet => e.val.toFinset ⊆ U)
  let assign (e : J.edgeSet) := e.val.toFinset
  have maps : Set.MapsTo assign (↑inner) (↑(U.powersetCard 2)) := by
    intro e he
    exact mem_powersetCard.mpr ⟨(mem_filter.mp he).2,
      Sym2.card_toFinset_of_not_isDiag _ (J.not_isDiag_of_mem_edgeSet e.property)⟩
  have inj : Function.Injective assign := by
    rintro ⟨e,he⟩ ⟨q,hq⟩ eq
    apply Subtype.ext
    induction e using Sym2.inductionOn with
    | _ x y =>
      induction q using Sym2.inductionOn with
      | _ a b =>
        change s(x,y).toFinset = s(a,b).toFinset at eq
        have sx : x∈s(a,b) := Sym2.mem_toFinset.mp (eq ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y))
        have sy : y∈s(a,b) := Sym2.mem_toFinset.mp (eq ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y))
        have ne := (show J.Adj x y from he).ne
        apply Sym2.eq_iff.mpr
        rcases Sym2.mem_iff.mp sx with h|h <;> rcases Sym2.mem_iff.mp sy with h'|h' <;> grind
  exact card_image_le.trans ((card_le_card_of_injOn assign maps inj.injOn).trans_eq (card_powersetCard ..))

/-- Reassign all the vertices of the common record. Removing the colours of
edges between moved vertices makes each moved vertex internal in every
remaining colour. A vertex outside the moved set gains at most one crossing
colour for each moved vertex. -/
theorem reassign_records (f : J.lineGraph.Coloring (Fin d)) (lab : V → L) (T : Finset V)
    (A : Finset (V×L)) (R : Finset (Fin d)) (nonempty : R.Nonempty)
    (shared : ∀ c∈R, A⊆record f lab T c) :
    let U := A.image Prod.fst
    ∃ (newLab : V → L) (retained : Finset (Fin d)), retained ⊆ R ∧
      R.card ≤ retained.card+U.card.choose 2 ∧
      (∀ x∉U,newLab x=lab x) ∧ (∀ x∈U, crossingColors f newLab retained x=∅) ∧
      ∀ x∉U, (crossingColors f newLab retained x).card ≤ (crossingColors f lab retained x).card+U.card := by
  classical
  intro U
  let moved (x : V) := ∃ i, (x,i)∈A
  let newLab (x : V) := if h : moved x then h.choose else lab x
  have isMoved (x : V) : x∈U ↔ moved x := by
    simp only [U,mem_image,moved,Prod.exists]
    grind
  have dest {x : V} {i : L} (m : (x,i)∈A) : newLab x=i := by
    have yes : moved x := ⟨i,m⟩
    obtain ⟨c,hc⟩ := nonempty
    simp only [newLab,dite_eq_left yes]
    exact record_unique f lab T (shared c hc yes.choose_spec) (shared c hc m)
  have fixed (x : V) (no : x∉U) : newLab x=lab x := by
    simp [newLab,mt (isMoved x).mpr no]
  let retained := R \ forbiddenColors f U
  have count : R.card ≤ retained.card+U.card.choose 2 := by
    have eq := card_sdiff_add_card_inter R (forbiddenColors f U)
    have extra := (card_le_card (inter_subset_right (s₁ := R) (s₂ := forbiddenColors f U))).trans (forbidden_bound f U)
    change R.card ≤ (R \ forbiddenColors f U).card+U.card.choose 2
    omega
  refine ⟨newLab,retained,sdiff_subset,count,fixed,?_,?_⟩
  · intro x hx
    apply eq_empty_iff_forall_notMem.mpr
    intro c hc
    obtain ⟨cr,y,xy,diff,col⟩ := mem_filter.mp hc
    obtain ⟨i,hi⟩ := (isMoved x).mp hx
    obtain ⟨z,xz,_,zi,col'⟩ := (mem_filter.mp (shared c (mem_sdiff.mp cr).1 hi)).2
    obtain rfl := same_neighbor f xy xz (col.trans col'.symm)
    have outside : y∉U := by
      intro hy
      apply (mem_sdiff.mp cr).2
      refine mem_image.mpr ⟨⟨s(x,y),xy⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,col⟩
      rw [Sym2.toFinset_mk_eq]
      exact insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
    exact diff ((dest hi).trans (zi.symm.trans (fixed y outside).symm))
  · intro x outside
    let toColor (y : V) : Option (Fin d) := if h : J.Adj x y then some (f ⟨s(x,y),h⟩) else none
    let added := (crossingColors f newLab retained x) \ (crossingColors f lab retained x)
    have sub : added.map Function.Embedding.some ⊆ U.image toColor := by
      intro o ho
      obtain ⟨c,hc,rfl⟩ := mem_map.mp ho
      obtain ⟨now,before⟩ := mem_sdiff.mp hc
      obtain ⟨cr,y,xy,diff,col⟩ := mem_filter.mp now
      have inside : y∈U := by
        by_contra no
        exact before (mem_filter.mpr ⟨cr,y,xy,by simpa [fixed _ outside,fixed _ no] using diff,col⟩)
      exact mem_image.mpr ⟨y,inside,by simp [toColor,xy,col]⟩
    have extra := (card_le_card sub).trans card_image_le
    rw [card_map] at extra
    have union := card_sdiff_add_card_inter (crossingColors f newLab retained x) (crossingColors f lab retained x)
    have both := card_le_card (inter_subset_right (s₁ := crossingColors f newLab retained x) (s₂ := crossingColors f lab retained x))
    change ((crossingColors f newLab retained x) \ (crossingColors f lab retained x)).card ≤ U.card at extra
    omega

end Overfull.BoundaryRecords
