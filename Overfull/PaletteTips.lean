import Overfull.PalettePackingApplied

namespace Overfull.PalettePacking
open Finset SimpleGraph PhysicalPieces SwitchAssembly Reserve
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Finset C)

/-- A legal third vertex. Requiring a colour in the triangle rules out the
all-original triangles of an ordinary core. -/
noncomputable def tips (e : Sym2 (V ⊕ C)) : Finset (V ⊕ C) := univ.filter (fun z =>
  z∉e.toFinset ∧ (∀ u∈e, (host G P).Adj u z) ∧ (∃ c : C, (Sum.inr c)∈e ∨ z=.inr c))

omit [DecidableRel G.Adj] in
theorem tips_sides (e : Sym2 (V ⊕ C)) (z : V ⊕ C) (hz : z∈tips G P e) :
    z∉e.toFinset ∧ sides Sym2.toFinset e z ⊆ (host G P).edgeFinset := by
  obtain ⟨h,adj,_⟩ := (mem_filter.mp hz).2
  refine ⟨h,?_⟩
  rintro f hf
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hf
  exact (host G P).mem_edgeFinset.mpr ((host G P).mem_edgeSet.mpr (adj u (Sym2.mem_toFinset.mp hu)))

omit [DecidableRel G.Adj] in
private theorem color_tip (x y : V) (c : C) (hx : c∈P x) (hy : c∈P y) :
    Sum.inr c ∈ tips G P s(Sum.inl x,Sum.inl y) := by
  refine mem_filter.mpr ⟨mem_univ _,by simp,?_,c,Or.inr rfl⟩
  intro u hu
  rcases Sym2.mem_iff.mp hu with rfl|rfl
  exacts [hx,hy]

omit [DecidableRel G.Adj] in
private theorem vertex_tip (x y : V) (c : C) (adj : G.Adj x y) (hy : c∈P y) :
    Sum.inl y ∈ tips G P s(Sum.inl x,Sum.inr c) := by
  refine mem_filter.mpr ⟨mem_univ _,by simpa using adj.ne.symm,?_,c,Or.inl (Sym2.mem_mk_right _ _)⟩
  intro u hu
  rcases Sym2.mem_iff.mp hu with rfl|rfl
  exacts [adj,hy]

/-- In either geometry, a colour edge can use the original neighbours
admitting that colour. An original edge can use the common palette. -/
theorem many_tips (t s : ℕ) (colors : s+2*t≤Fintype.card C)
    (degree : ∀ v, s+t≤G.degree v) (row : ∀ v, (P v)ᶜ.card≤t)
    (column : ∀ c, (univ.filter (fun v => c∉P v)).card≤t) :
    ∀ e∈(host G P).edgeFinset, s≤(tips G P e).card := by
  classical
  have atOld (x y : V) : s ≤ (tips G P s(Sum.inl x,Sum.inl y)).card := by
    have small := (card_union_le (P x)ᶜ (P y)ᶜ).trans (Nat.add_le_add (row x) (row y))
    have split : ((P x)ᶜ ∪ (P y)ᶜ).card+(P x ∩ P y).card=Fintype.card C := by
      rw [← Finset.compl_inter,card_compl]
      exact Nat.sub_add_cancel (card_le_univ _)
    have h : s≤(P x ∩ P y).card := by omega
    apply h.trans
    rw [← card_image_of_injective (P x ∩ P y) (Sum.inr_injective (α:=V))]
    exact card_le_card (image_subset_iff.mpr (fun c hc => color_tip G P x y c (mem_inter.mp hc).1 (mem_inter.mp hc).2))
  have atColor (x : V) (c : C) : s ≤ (tips G P s(Sum.inl x,Sum.inr c)).card := by
    let N := G.neighborFinset x
    let M := univ.filter (fun v => c∉P v)
    have hmiss := card_le_card (inter_subset_right (s₁:=N) (s₂:=M))
    have hsum := card_sdiff_add_card_inter N M
    have hh := degree x
    rw [← G.card_neighborFinset_eq_degree x] at hh
    change s+t≤N.card at hh
    have Mc : M.card≤t := column c
    have h : s≤(N \ M).card := by omega
    apply h.trans
    rw [← card_image_of_injective (N \ M) (Sum.inl_injective (β:=C))]
    apply card_le_card (image_subset_iff.mpr ?_)
    intro y hy
    have good : c∈P y := by
      by_contra no
      exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ _,no⟩)
    exact vertex_tip G P x y c ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hy).1) good
  intro e he
  obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective e
  rcases x with x|c <;> rcases y with y|d
  · exact atOld x y
  · exact atColor x d
  · change s≤(tips G P s(Sum.inr c,Sum.inl y)).card
    rw [Sym2.eq_swap]
    exact atColor y c
  · exact ((host G P).mem_edgeSet.mp ((host G P).mem_edgeFinset.mp he)).elim

theorem pairs_eq_image (t : LegalTile G P) : pairs G P t=(support G t.val).image (physical G) := by
  ext f
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    obtain ⟨a,_,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨a.val,a.property,rfl⟩
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    let w : (host G P).edgeSet := ⟨physical G a,support_host G P t.val t.property a ha⟩
    exact mem_image.mpr ⟨w,(mem_triangle G P t w a rfl).mpr ha,rfl⟩

private theorem tile_for (x y : V) (c : C) (xy : G.Adj x y) (xc : c∈P x) (yc : c∈P y) :
    ∃ t : LegalTile G P, pairs G P t=
      {s(Sum.inl x,Sum.inl y),s(Sum.inl x,Sum.inr c),s(Sum.inl y,Sum.inr c)} := by
  let e : G.edgeSet := ⟨s(x,y),G.mem_edgeSet.mpr xy⟩
  have h : (e,c)∈allowedTiles G P := (allowed_iff G P _).mpr (by
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl|rfl <;> assumption)
  refine ⟨⟨(e,c),h⟩,?_⟩
  rw [pairs_eq_image]
  simp [support,e,physical,Sym2.toFinset_mk_eq]

/-- Real-edge targets and colour-incidence targets give precisely the
same allowed palette triangles when packed from the reserve. -/
theorem tip_to_tile (e : Sym2 (V ⊕ C)) (he : e∈(host G P).edgeFinset)
    (z : V ⊕ C) (hz : z∈tips G P e) :
    ∃ t : LegalTile G P, pairs G P t=insert e (sides Sym2.toFinset e z) := by
  have perm (a b c : V ⊕ C) :
      insert s(a,b) (sides Sym2.toFinset s(a,b) c)={s(a,b),s(a,c),s(b,c)} := by
    simp [sides,Sym2.toFinset_mk_eq]
  have old (x y : V) (c : C) (f : G.Adj x y)
      (tip : Sum.inr c∈tips G P s(Sum.inl x,Sum.inl y)) := by
    have h := (mem_filter.mp tip).2.2.1
    exact tile_for G P x y c f (h _ (Sym2.mem_mk_left _ _)) (h _ (Sym2.mem_mk_right _ _))
  have color (x y : V) (c : C) (xc : c∈P x)
      (tip : Sum.inl y∈tips G P s(Sum.inl x,Sum.inr c)) :
      ∃ t : LegalTile G P, pairs G P t=insert s(Sum.inl x,Sum.inr c) (sides Sym2.toFinset s(Sum.inl x,Sum.inr c) (.inl y)) := by
    have h := (mem_filter.mp tip).2.2.1
    obtain ⟨t,eq⟩ := tile_for G P x y c (h _ (Sym2.mem_mk_left _ _)) xc (h _ (Sym2.mem_mk_right _ _))
    refine ⟨t,?_⟩
    rw [eq,perm,show s(Sum.inr c,Sum.inl y)=s(Sum.inl y,Sum.inr c) by exact Sym2.eq_swap ..]
    exact Finset.insert_comm ..
  induction e using Sym2.inductionOn with
  | _ a b =>
    have adj := (host G P).mem_edgeSet.mp ((host G P).mem_edgeFinset.mp he)
    rcases a with x|c <;> rcases b with y|d
    · cases z with
      | inl u =>
        obtain ⟨a,h|h⟩ := (mem_filter.mp hz).2.2.2
        · simp at h
        · cases h
      | inr a => rw [perm]; exact old x y a adj hz
    · cases z with
      | inl v => exact color x v d adj hz
      | inr c => exact ((mem_filter.mp hz).2.2.1 _ (Sym2.mem_mk_right _ _)).elim
    · rw [Sym2.eq_swap] at hz ⊢
      cases z with
      | inl v => exact color y v c adj hz
      | inr d => exact ((mem_filter.mp hz).2.2.1 _ (Sym2.mem_mk_right _ _)).elim
    · exact adj.elim

end Overfull.PalettePacking
