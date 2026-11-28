import Overfull.BipartitePackingHost
import Overfull.PaletteNativeBalance

/-! Fractional weights for a residual palette on its original unordered edges.
In the bipartite case, the two finite shores may have different cardinalities. -/
namespace Overfull.NativeResidualWeights
open Finset SimpleGraph SparsePaletteWeights
open scoped Classical

private noncomputable def shoreEquiv {V : Type} [Fintype V] [DecidableEq V]
    (A B : Finset V) (dis : Disjoint A B) (cover : A ∪ B=univ) : (↥A ⊕ ↥B) ≃ V :=
  Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) (by
    constructor
    · rintro (a|b) (a'|b') h
      · exact congrArg Sum.inl (Subtype.ext h)
      · change a.val=b'.val at h
        exact (Finset.disjoint_left.mp dis (h ▸ a.property) b'.property).elim
      · change b.val=a'.val at h
        exact (Finset.disjoint_left.mp dis a'.property (h ▸ b.property)).elim
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro v
      rcases mem_union.mp (cover.symm ▸ mem_univ v) with h|h
      · exact ⟨.inl ⟨v,h⟩,rfl⟩
      · exact ⟨.inr ⟨v,h⟩,rfl⟩)

private theorem filter_subtype {V : Type} [DecidableEq V] (A : Finset V) (p : V → Prop)
    [DecidablePred p] : (univ.filter (fun v : A => p v.val)).card=(A.filter p).card := by
  classical
  rw [←card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext v
  simp [and_comm]

private theorem allowed_endpoints {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Finset C) (e : G.edgeSet) (c : C) :
    c∈OrdinaryWeights.allowed G P e ↔ ∀ v∈e.val, c∈P v := by
  simpa only [PalettePacking.allowedTiles,mem_filter,mem_univ,true_and] using
    PalettePacking.allowed_iff G P (e,c)

/-- Relabel a fractional solution along a graph isomorphism. The support
condition and the incident sums use the actual unordered edge equivalence. -/
theorem along_iso {U V C : Type} [Fintype U] [Fintype V] [Fintype C]
    [DecidableEq U] [DecidableEq V] [DecidableEq C]
    (J : SimpleGraph U) [DecidableRel J.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : J ≃g G) (P : V → Finset C) (frac : OrdinaryFractional J (fun u => P (e u))) :
    OrdinaryFractional G P := by
  classical
  let f := e.mapEdgeSet
  have incident (u : U) (a : J.edgeSet) : e u∈(f a).val ↔ u∈a.val := by
    change e u∈a.val.map (fun x => e x) ↔ u∈a.val
    obtain ⟨⟨x,y⟩,eq⟩ := Sym2.mk_surjective a.val
    rw [←eq]
    simp [Sym2.mem_iff]
  have allowed (a : J.edgeSet) (c : C) :
      c∈OrdinaryWeights.allowed G P (f a) ↔ c∈OrdinaryWeights.allowed J (fun u => P (e u)) a := by
    rw [allowed_endpoints,allowed_endpoints]
    constructor
    · exact fun h u hu => h _ ((incident u a).mpr hu)
    · intro h v hv
      obtain ⟨u,rfl⟩ := e.surjective v
      exact h u ((incident u a).mp hv)
  obtain ⟨w,rows,cols,bounds⟩ := frac
  refine ⟨fun a c => w (f.symm a) c,?_,?_,?_⟩
  · intro a
    obtain ⟨b,rfl⟩ := f.surjective a
    simp only [Equiv.symm_apply_apply]
    exact ⟨(rows b).1,fun c h => (rows b).2 _ (mt (allowed b c).mpr h)⟩
  · intro v c hc
    obtain ⟨u,rfl⟩ := e.surjective v
    rw [OrdinaryWeights.star,sum_filter,←f.sum_comp]
    simp only [Equiv.symm_apply_apply,incident]
    simpa only [OrdinaryWeights.star,sum_filter] using cols u c hc
  · intro a c hc
    obtain ⟨b,rfl⟩ := f.surjective a
    simpa only [Equiv.symm_apply_apply] using bounds b c ((allowed b c).mp hc)

/-- A common omission tolerance works in either native geometry. In the
bipartite case walk density is measured at the order of the larger shore. -/
theorem fractional (j : ℕ) (hj : 1≤j) {β : ℝ} (hβ : 0<β) :
    ∃ ε : ℝ, 0<ε ∧ ∀ (V C : Type) [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
      [Nonempty V] [Nonempty C] (H : SimpleGraph V) [DecidableRel H.Adj] (P : V → Finset C)
      (s : CoreShape V), s.fits H →
      (∀ A B, s = .bipartite A B → A.Nonempty ∧ B.Nonempty) →
      (∀ x y, s.admissible x y → β*(s.size : ℝ)^(2*j) ≤ ((H.finsetWalkLength (2*j+1) x y).card : ℝ)) →
      (∀ x, (P x).card=H.degree x) → (∀ x, ((P x)ᶜ.card : ℝ) ≤ ε*s.size) →
      (∀ c, ((univ.filter (fun x => c∉P x)).card : ℝ) ≤ ε*s.size) →
      PaletteRequests.validColors s P → OrdinaryFractional H P := by
  obtain ⟨εo,ho,ordinary⟩ := ordinary_of_walks.{0,0} j hj hβ
  obtain ⟨εb,hb,bip⟩ := bipartite_of_walks.{0,0,0} j hj hβ
  refine ⟨min εo εb,lt_min ho hb,?_⟩
  intro V C _ _ _ _ _ _ H _ P s fits shores many sizes holes missing valid
  classical
  have bound (t : ℝ) (ht : min εo εb≤t) : min εo εb*s.size≤t*s.size :=
    mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)
  cases s with
  | ordinary =>
    exact ordinary V C H P (fun x y => many x y trivial) sizes
      (fun x => (holes x).trans (bound _ (min_le_left ..)))
      (fun c => (missing c).trans (bound _ (min_le_left ..)))
  | bipartite A B =>
    obtain ⟨dis,cover,cross⟩ := fits
    obtain ⟨ha,hb'⟩ := shores A B rfl
    let : Nonempty ↥A := ⟨⟨ha.choose,ha.choose_spec⟩⟩
    let : Nonempty ↥B := ⟨⟨hb'.choose,hb'.choose_spec⟩⟩
    let E := shoreEquiv A B dis cover
    let J := H.comap (fun u => E u)
    let : DecidableRel J.Adj := Classical.decRel _
    let e : J ≃g H := SimpleGraph.Iso.comap E H
    let Q : (↥A ⊕ ↥B) → Finset C := fun u => P (e u)
    let m : ℝ := max (Fintype.card ↥A) (Fintype.card ↥B)
    have sm : (((CoreShape.bipartite A B).size : ℕ) : ℝ)=m := by
      simp only [CoreShape.size,m,Fintype.card_coe,Nat.cast_max]
    have left (x y : ↥A) : ¬J.Adj (.inl x) (.inl y) := by
      intro h
      rcases cross x.val y.val h with h'|h'
      · exact disjoint_left.mp dis y.property h'.2
      · exact disjoint_left.mp dis x.property h'.1
    have right (x y : ↥B) : ¬J.Adj (.inr x) (.inr y) := by
      intro h
      rcases cross x.val y.val h with h'|h'
      · exact disjoint_left.mp dis h'.1 x.property
      · exact disjoint_left.mp dis h'.2 y.property
    apply along_iso J H e P
    apply PalettePacking.fractional_of_bipartite J Q left right
    apply bip ↥A ↥B C J Q left right
    · intro a b
      have same : (J.finsetWalkLength (2*j+1) (.inl a) (.inr b)).card =
          (H.finsetWalkLength (2*j+1) (e (.inl a)) (e (.inr b))).card := by
        rw [←J.card_set_walk_length_eq,←H.card_set_walk_length_eq]
        exact Fintype.card_congr (DoubleCover.walksIso J e _ _ _)
      change β*m^(2*j) ≤ ((J.finsetWalkLength (2*j+1) (.inl a) (.inr b)).card : ℝ)
      rw [same,←sm]
      exact many _ _ ⟨a.property,b.property⟩
    · intro x
      exact (sizes (e x)).trans (e.degree_eq x)
    · intro x
      change ((Q x)ᶜ.card : ℝ)≤εb*m
      rw [←sm]
      exact (holes (e x)).trans (bound _ (min_le_right ..))
    · intro c
      change ((univ.filter (fun v : A => c∉P v.val)).card : ℝ)≤εb*m
      rw [filter_subtype A (fun v => c∉P v),←sm]
      have le : (A.filter (fun v => c∉P v)).card≤(univ.filter (fun v => c∉P v)).card :=
        card_le_card (filter_subset_filter _ (subset_univ _))
      exact (Nat.cast_le.mpr le).trans ((missing c).trans (bound _ (min_le_right ..)))
    · intro c
      change ((univ.filter (fun v : B => c∉P v.val)).card : ℝ)≤εb*m
      rw [filter_subtype B (fun v => c∉P v),←sm]
      have le : (B.filter (fun v => c∉P v)).card≤(univ.filter (fun v => c∉P v)).card :=
        card_le_card (filter_subset_filter _ (subset_univ _))
      exact (Nat.cast_le.mpr le).trans ((missing c).trans (bound _ (min_le_right ..)))
    · intro c
      change (univ.filter (fun v : A => c∈P v.val)).card=(univ.filter (fun v : B => c∈P v.val)).card
      rw [filter_subtype A (fun v => c∈P v),filter_subtype B (fun v => c∈P v)]
      exact valid c

end Overfull.NativeResidualWeights
