import Overfull.V64CrossingsParity
import Mathlib.Data.Sym.Card

/-! The categories of the crossing edges (TeX lines 2290–2295). The crossing
edges that do not have both ends in `W` are partitioned into categories.
Two edges with exactly one end in `W` belong to the same category if they
have the same endpoint in `W` and their other endpoints have the same
label. Two edges avoiding `W` belong to the same category if they join the
same unordered pair of labels. There are at most `5|W|` and ten categories
of the two kinds. Whether an edge lies in an edge cut of labels depends
only on its category. -/

namespace Overfull.V64.Crossings

open Finset
open scoped Classical

variable {V E L : Type*}

/-- A category: a vertex of `W` with the label of the other endpoint, or an
unordered pair of labels (lines 2291–2295). -/
abbrev Cat (V L : Type*) := (V × L) ⊕ Sym2 L

/-- "The crossing edges of `J*` that do not have both ends in `W`" (line
2290). These are the edges that have a category. -/
def Categorized (G : Multigraph V E) (lab : V → L) (W : Finset V) (e : E) : Prop :=
  Crossing G lab e ∧ ¬ ((G.ends e).1 ∈ W ∧ (G.ends e).2 ∈ W)

/-- The category of an edge (lines 2291–2295). -/
noncomputable def category (G : Multigraph V E) (lab : V → L) (W : Finset V) (e : E) :
    Cat V L :=
  if (G.ends e).1 ∈ W then Sum.inl ((G.ends e).1,lab (G.ends e).2)
  else if (G.ends e).2 ∈ W then Sum.inl ((G.ends e).2,lab (G.ends e).1)
  else Sum.inr s(lab (G.ends e).1,lab (G.ends e).2)

theorem category_of_fst {G : Multigraph V E} {lab : V → L} {W : Finset V} {e : E}
    (h : (G.ends e).1 ∈ W) :
    category G lab W e = Sum.inl ((G.ends e).1,lab (G.ends e).2) := by
  unfold category
  rw [ite_eq_left h]

theorem category_of_snd {G : Multigraph V E} {lab : V → L} {W : Finset V} {e : E}
    (h1 : (G.ends e).1 ∉ W) (h2 : (G.ends e).2 ∈ W) :
    category G lab W e = Sum.inl ((G.ends e).2,lab (G.ends e).1) := by
  unfold category
  rw [ite_eq_right h1,ite_eq_left h2]

theorem category_of_avoid {G : Multigraph V E} {lab : V → L} {W : Finset V} {e : E}
    (h1 : (G.ends e).1 ∉ W) (h2 : (G.ends e).2 ∉ W) :
    category G lab W e = Sum.inr s(lab (G.ends e).1,lab (G.ends e).2) := by
  unfold category
  rw [ite_eq_right h1,ite_eq_right h2]

theorem otherEnd_fst (G : Multigraph V E) (e : E) :
    otherEnd G e (G.ends e).1 = (G.ends e).2 := by
  unfold otherEnd
  rw [ite_eq_left rfl]

theorem otherEnd_snd (G : Multigraph V E) (e : E) :
    otherEnd G e (G.ends e).2 = (G.ends e).1 := by
  unfold otherEnd
  rw [ite_eq_right fun eq => G.loopless e eq.symm]

/-- The edges of the category `(w,j)` meeting `W` are the edges at `w ∈ W`
whose other endpoint has label `j`. -/
theorem category_eq_inl_iff {G : Multigraph V E} {lab : V → L} {W : Finset V} {e : E}
    (hc : Categorized G lab W e) {w : V} {j : L} :
    category G lab W e = Sum.inl (w,j) ↔
      G.Incident w e ∧ w ∈ W ∧ lab (otherEnd G e w) = j := by
  by_cases h1 : (G.ends e).1 ∈ W
  · have h2 : (G.ends e).2 ∉ W := fun h2 => hc.2 ⟨h1,h2⟩
    rw [category_of_fst h1]
    constructor
    · intro eq
      have pair := Sum.inl.inj eq
      have ew : (G.ends e).1 = w := congrArg Prod.fst pair
      have ej : lab (G.ends e).2 = j := congrArg Prod.snd pair
      rw [← ew,otherEnd_fst]
      exact ⟨Or.inl rfl,h1,ej⟩
    · rintro ⟨inc,wW,lj⟩
      rcases inc with eq | eq
      · rw [eq,otherEnd_fst] at lj
        rw [← eq,lj]
      · exact (h2 (eq ▸ wW)).elim
  · by_cases h2 : (G.ends e).2 ∈ W
    · rw [category_of_snd h1 h2]
      constructor
      · intro eq
        have pair := Sum.inl.inj eq
        have ew : (G.ends e).2 = w := congrArg Prod.fst pair
        have ej : lab (G.ends e).1 = j := congrArg Prod.snd pair
        rw [← ew,otherEnd_snd]
        exact ⟨Or.inr rfl,h2,ej⟩
      · rintro ⟨inc,wW,lj⟩
        rcases inc with eq | eq
        · exact (h1 (eq ▸ wW)).elim
        · rw [eq,otherEnd_snd] at lj
          rw [← eq,lj]
    · rw [category_of_avoid h1 h2]
      constructor
      · intro eq
        cases eq
      · rintro ⟨inc,wW,_⟩
        rcases inc with eq | eq
        · exact (h1 (eq ▸ wW)).elim
        · exact (h2 (eq ▸ wW)).elim

/-- The edges of a category avoiding `W` have both ends outside `W`, and the
category is the unordered pair of their labels. -/
theorem category_eq_inr_iff {G : Multigraph V E} {lab : V → L} {W : Finset V} {e : E}
    {s : Sym2 L} :
    category G lab W e = Sum.inr s ↔
      (G.ends e).1 ∉ W ∧ (G.ends e).2 ∉ W ∧ s = s(lab (G.ends e).1,lab (G.ends e).2) := by
  by_cases h1 : (G.ends e).1 ∈ W
  · rw [category_of_fst h1]
    constructor
    · intro eq
      cases eq
    · rintro ⟨n1,_,_⟩
      exact (n1 h1).elim
  · by_cases h2 : (G.ends e).2 ∈ W
    · rw [category_of_snd h1 h2]
      constructor
      · intro eq
        cases eq
      · rintro ⟨_,n2,_⟩
        exact (n2 h2).elim
    · rw [category_of_avoid h1 h2]
      constructor
      · intro eq
        exact ⟨h1,h2,(Sum.inr.inj eq).symm⟩
      · rintro ⟨_,_,eq⟩
        rw [eq]

/-- Whether the edges of a category lie in the edge cut of the set `S` of
labels. -/
def catInCut (lab : V → L) (S : Finset L) : Cat V L → Prop
  | Sum.inl z => ¬ (lab z.1 ∈ S ↔ z.2 ∈ S)
  | Sum.inr s => ∃ a b, s = s(a,b) ∧ ¬ (a ∈ S ↔ b ∈ S)

/-- "Each category lies wholly in an edge cut or is disjoint from it,
because its endpoint labels are fixed" (lines 2500–2501). -/
theorem inCut_iff_category (G : Multigraph V E) (lab : V → L) (W : Finset V) (S : Finset L)
    (e : E) : InCut G lab S e ↔ catInCut lab S (category G lab W e) := by
  by_cases h1 : (G.ends e).1 ∈ W
  · rw [category_of_fst h1]
    exact Iff.rfl
  · by_cases h2 : (G.ends e).2 ∈ W
    · rw [category_of_snd h1 h2]
      exact not_congr Iff.comm
    · rw [category_of_avoid h1 h2]
      constructor
      · intro h
        exact ⟨_,_,rfl,h⟩
      · rintro ⟨a,b,eq,h⟩
        rcases Sym2.eq_iff.mp eq with ⟨ea,eb⟩ | ⟨ea,eb⟩
        · unfold InCut
          rw [ea,eb]
          exact h
        · unfold InCut
          rw [ea,eb]
          exact fun both => h both.symm

/-- The edges of a category. -/
noncomputable def catClass [Fintype E] (G : Multigraph V E) (lab : V → L) (W : Finset V)
    (A : Cat V L) : Finset E :=
  univ.filter fun e => Categorized G lab W e ∧ category G lab W e = A

theorem mem_catClass [Fintype E] {G : Multigraph V E} {lab : V → L} {W : Finset V}
    {A : Cat V L} {e : E} :
    e ∈ catClass G lab W A ↔ Categorized G lab W e ∧ category G lab W e = A := by
  rw [catClass,mem_filter]
  exact and_iff_right (mem_univ e)

/-- The categories meeting `W`. -/
noncomputable def wCats [Fintype L] (W : Finset V) : Finset (Cat V L) :=
  (W ×ˢ (univ : Finset L)).image Sum.inl

/-- The categories avoiding `W`: the unordered pairs of distinct labels. -/
noncomputable def fCats (V : Type*) {L : Type*} [Fintype L] : Finset (Cat V L) :=
  (univ.filter fun s : Sym2 L => ¬ s.IsDiag).image Sum.inr

theorem mem_wCats [Fintype L] {W : Finset V} {A : Cat V L} :
    A ∈ wCats (L := L) W ↔ ∃ w j, w ∈ W ∧ A = Sum.inl (w,j) := by
  unfold wCats
  rw [mem_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z.1,z.2,(mem_product.mp hz).1,rfl⟩
  · rintro ⟨w,j,hw,rfl⟩
    exact ⟨(w,j),mem_product.mpr ⟨hw,mem_univ j⟩,rfl⟩

theorem mem_fCats [Fintype L] {A : Cat V L} :
    A ∈ fCats V (L := L) ↔ ∃ s : Sym2 L, ¬ s.IsDiag ∧ A = Sum.inr s := by
  unfold fCats
  rw [mem_image]
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨s,(mem_filter.mp hs).2,rfl⟩
  · rintro ⟨s,hs,rfl⟩
    exact ⟨s,mem_filter.mpr ⟨mem_univ s,hs⟩,rfl⟩

/-- The category of an edge with an end in `W` meets `W`, and the category
of an edge avoiding `W` is a pair of distinct labels. -/
theorem category_mem [Fintype L] {G : Multigraph V E} {lab : V → L} {W : Finset V} {e : E}
    (hc : Categorized G lab W e) :
    (((G.ends e).1 ∈ W ∨ (G.ends e).2 ∈ W) ∧ category G lab W e ∈ wCats W) ∨
    (((G.ends e).1 ∉ W ∧ (G.ends e).2 ∉ W) ∧ category G lab W e ∈ fCats V) := by
  by_cases h1 : (G.ends e).1 ∈ W
  · left
    rw [category_of_fst h1]
    exact ⟨Or.inl h1,mem_wCats.mpr ⟨_,_,h1,rfl⟩⟩
  · by_cases h2 : (G.ends e).2 ∈ W
    · left
      rw [category_of_snd h1 h2]
      exact ⟨Or.inr h2,mem_wCats.mpr ⟨_,_,h2,rfl⟩⟩
    · right
      rw [category_of_avoid h1 h2]
      exact ⟨⟨h1,h2⟩,mem_fCats.mpr ⟨_,fun diag => hc.1 (Sym2.mk_isDiag_iff.mp diag),rfl⟩⟩

/-- "There are at most `5|W|` categories" meeting `W` (line 2301). -/
theorem card_wCats_le [Fintype L] (hL : Fintype.card L ≤ 5) (W : Finset V) :
    (wCats (L := L) W).card ≤ 5 * W.card := by
  calc (wCats (L := L) W).card ≤ (W ×ˢ (univ : Finset L)).card := card_image_le
    _ = W.card * Fintype.card L := by rw [card_product,card_univ]
    _ ≤ W.card * 5 := Nat.mul_le_mul_left _ hL
    _ = 5 * W.card := Nat.mul_comm _ _

/-- There are at most "ten categories" avoiding `W` (line 2302). -/
theorem card_fCats_le [Fintype L] (hL : Fintype.card L ≤ 5) :
    (fCats V (L := L)).card ≤ 10 := by
  have c1 : (univ.filter fun s : Sym2 L => ¬ s.IsDiag).card = (Fintype.card L).choose 2 := by
    rw [← Fintype.card_subtype]
    convert Sym2.card_subtype_not_diag (α := L)
  calc (fCats V (L := L)).card ≤ (univ.filter fun s : Sym2 L => ¬ s.IsDiag).card :=
        card_image_le
    _ = (Fintype.card L).choose 2 := c1
    _ ≤ (5).choose 2 := Nat.choose_le_choose 2 hL
    _ = 10 := by decide

end Overfull.V64.Crossings
