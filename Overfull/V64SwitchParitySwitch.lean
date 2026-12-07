import Overfull.V64SwitchHelperCount

/-! The parity correction in the proof of Theorem 4.1 (TeX lines 2087–2151),
for an arbitrary multigraph with an exceptional set `U`, labels on the other
vertices, and the properties of the detached graph as hypotheses:

"an edge `ij` of `Q₀` permits the following parity correction in any proper
edge `Δ`-coloring of the detached graph `J*`: for two prescribed distinct
colors `c_1,c_2`, toggle their coverage parities at both `i,j`, preserving
every other color–label parity."

The coverage parity of a color `x` at a label `l` is the parity of
`H.coverCount f x (fun w => lab w = some l)`, the number of vertices with
label `l` that are incident with a copy of color `x`. -/

set_option autoImplicit false

namespace Overfull.V64

open Finset
open scoped Classical

namespace Kempe

variable {W F : Type*} [Fintype W] [Fintype F] {H : Multigraph W F} {k D : ℕ}

omit [Fintype W] in
/-- "First fix `u` with `a_i(u)a_j(u) > 100a`. ... Thus both links have private
ends. Choose helper colors `c_3,c_4`, distinct from `c_1,c_2`, on the links
from `u` to `i,j`, respectively. The edges of the two links are distinct and
incident with `u`, so properness gives `c_3 ≠ c_4`" (TeX lines 2094–2099),
together with the two alternating paths at `u` (TeX lines 2126–2131). -/
theorem helperPair_sites (f : Coloring H (Fin D)) (lab : W → Option (Fin k)) {a : ℝ}
    (one : 1 ≤ a * D) (full : ∀ u, lab u = none → H.degree u = D)
    (priv : H.PrivateEnds lab a D) {i j : Fin k} (ij : i ≠ j) {c₁ c₂ c₃ c₄ : Fin D} {u : W}
    (hu : lab u = none) (ok : HelperPair f lab a i j c₁ c₂ u (c₃,c₄)) :
    c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧ c₁ ≠ c₄ ∧ c₂ ≠ c₄ ∧ c₃ ≠ c₄ ∧
      ∃ e₃ e₄, Site f lab u c₁ c₃ i e₃ ∧ Site f lab u c₂ c₄ j e₄ := by
  obtain ⟨Dpos,apos⟩ := pos_of_one_le_mul one
  obtain ⟨active,h₃,h₄⟩ := ok
  have h₃' : c₃ ∈ ((H.link lab u i).image fun e => f e) \
      ({c₁,c₂} ∪ blocked f lab a (mate f u c₁)) := h₃
  have h₄' : c₄ ∈ ((H.link lab u j).image fun e => f e) \
      ({c₁,c₂} ∪ blocked f lab a (mate f u c₂)) := h₄
  obtain ⟨in₃,out₃⟩ := mem_sdiff.mp h₃'
  obtain ⟨in₄,out₄⟩ := mem_sdiff.mp h₄'
  obtain ⟨e₃,l₃,col₃⟩ := mem_image.mp in₃
  obtain ⟨e₄,l₄,col₄⟩ := mem_image.mp in₄
  have n13 : c₁ ≠ c₃ := by
    intro eq
    apply out₃
    rw [← eq]
    exact mem_union_left _ (mem_insert_self _ _)
  have n23 : c₂ ≠ c₃ := by
    intro eq
    apply out₃
    rw [← eq]
    exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
  have n14 : c₁ ≠ c₄ := by
    intro eq
    apply out₄
    rw [← eq]
    exact mem_union_left _ (mem_insert_self _ _)
  have n24 : c₂ ≠ c₄ := by
    intro eq
    apply out₄
    rw [← eq]
    exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
  have largeI := H.largeLink_of_product lab Dpos apos.le (full u hu) active
  have active' : 100 * a < H.linkWeight lab D u j * H.linkWeight lab D u i := by
    rw [mul_comm (H.linkWeight lab D u j)]
    exact active
  have largeJ := H.largeLink_of_product lab Dpos apos.le (full u hu) active'
  have s₃ := helper_site f lab full priv hu largeI n13 l₃ col₃
    (fun m => out₃ (mem_union_right _ m))
  have s₄ := helper_site f lab full priv hu largeJ n24 l₄ col₄
    (fun m => out₄ (mem_union_right _ m))
  have n34 : c₃ ≠ c₄ := by
    intro eq
    have same : e₃ = e₄ := f.proper s₃.atHub s₄.atHub (col₃.trans (eq.trans col₄.symm))
    have li := s₃.label
    rw [same,s₄.label] at li
    exact ij (Option.some.inj li).symm
  exact ⟨n13,n23,n14,n24,n34,e₃,e₄,s₃,s₄⟩

/-- The parity correction for a proper coloring given as a structure. -/
theorem parity_switch_coloring (f : Coloring H (Fin D)) (lab : W → Option (Fin k)) {a : ℝ}
    (one : 1 ≤ a * D) (full : ∀ u, lab u = none → H.degree u = D)
    (low : ∀ v, lab v ≠ none → (H.degree v : ℝ) ≤ a * D) (priv : H.PrivateEnds lab a D)
    (few : ∀ u, lab u = none → ((H.outsideLarge lab a D u).card : ℝ) ≤ 41 * a * D)
    {i j : Fin k} (edge : (H.switchGraph lab a D).Adj i j) {c₁ c₂ : Fin D} (ne : c₁ ≠ c₂) :
    ∃ g : Coloring H (Fin D), ∀ (x : Fin D) (l : Fin k),
      H.coverCount g x (fun w => lab w = some l) % 2 =
        (H.coverCount f x (fun w => lab w = some l) +
          if (x = c₁ ∨ x = c₂) ∧ (l = i ∨ l = j) then 1 else 0) % 2 := by
  have ij : i ≠ j := ((H.switchGraph_adj lab).mp edge).1
  -- a fixed pair of helper colors that works at more than `3k²` vertices
  obtain ⟨⟨c₃,c₄⟩,many⟩ := exists_helper_pair f lab one low few edge c₁ c₂
  obtain ⟨A,hA⟩ : ∃ A : Finset W, A = (univ.filter fun u => lab u = none).filter
      fun u => HelperPair f lab a i j c₁ c₂ u (c₃,c₄) := ⟨_,rfl⟩
  rw [← hA] at many
  have inA (u : W) (hu : u ∈ A) : lab u = none ∧ HelperPair f lab a i j c₁ c₂ u (c₃,c₄) := by
    rw [hA] at hu
    exact ⟨(mem_filter.mp (mem_filter.mp hu).1).2,(mem_filter.mp hu).2⟩
  have sites (u : W) (hu : u ∈ A) :=
    helperPair_sites f lab one full priv ij (inA u hu).1 (inA u hu).2
  -- four of them have the same ordered pair of far-end labels
  obtain ⟨t,ht⟩ : ∃ t : Finset (Option (Fin k) × Option (Fin k)),
      t = univ.image fun q : Fin k × Fin k => (some q.1,some q.2) := ⟨_,rfl⟩
  have tcard : t.card ≤ k * k := by
    rw [ht]
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_prod,Fintype.card_fin]
  have maps : ∀ u ∈ A,
      (lab (farEnd f lab u c₁ c₃),lab (farEnd f lab u c₂ c₄)) ∈ t := by
    intro u hu
    obtain ⟨_,_,_,_,_,e₃,e₄,s₃,s₄⟩ := sites u hu
    obtain ⟨l₁,h₁⟩ := Option.ne_none_iff_exists'.mp s₃.far
    obtain ⟨l₂,h₂⟩ := Option.ne_none_iff_exists'.mp s₄.far
    rw [ht,h₁,h₂]
    exact mem_image.mpr ⟨(l₁,l₂),mem_univ _,rfl⟩
  have size : t.card * 3 < A.card := by
    have square : 3 * k^2 = k * k * 3 := by ring
    omega
  obtain ⟨y,_,bucket⟩ := exists_lt_card_fiber A t
    (fun u => (lab (farEnd f lab u c₁ c₃),lab (farEnd f lab u c₂ c₄))) maps size
  -- choose one of the four, and a second one outside its two paths
  obtain ⟨u,uB⟩ := card_pos.mp (lt_trans (by norm_num) bucket)
  obtain ⟨u',u'B,u'out⟩ := exists_mem_outside _ {u,mate f u c₁,mate f u c₂}
    (lt_of_le_of_lt card_le_three bucket)
  obtain ⟨uA,uy⟩ := mem_filter.mp uB
  obtain ⟨u'A,u'y⟩ := mem_filter.mp u'B
  have u'U := (inA u' u'A).1
  obtain ⟨n13,n23,n14,_,n34,e₃,e₄,X₁,X₂⟩ := sites u uA
  obtain ⟨_,_,_,_,_,e₃',e₄',Y₁,Y₂⟩ := sites u' u'A
  have same := uy.trans u'y.symm
  have far₁ : lab (farEnd f lab u c₁ c₃) = lab (farEnd f lab u' c₁ c₃) :=
    congrArg Prod.fst same
  have far₂ : lab (farEnd f lab u c₂ c₄) = lab (farEnd f lab u' c₂ c₄) :=
    congrArg Prod.snd same
  have notX : u' ≠ u ∧ u' ≠ mate f u c₁ ∧ u' ≠ mate f u c₂ := by
    simpa using u'out
  have free₁ : u' ∉ pathSet f lab u c₁ c₃ := by
    intro m
    rcases X₁.exceptional u' m u'U with h | h
    · exact notX.1 h
    · exact notX.2.1 h
  have free₂ : u' ∉ pathSet f lab u c₂ c₄ := by
    intro m
    rcases X₂.exceptional u' m u'U with h | h
    · exact notX.1 h
    · exact notX.2.2 h
  -- the switches on the paths of the two chosen vertices
  obtain ⟨g₁,par₁,at₁,other₁⟩ := switch_two_arms f X₁.arm Y₁.arm free₁ lab
    (X₁.label.trans Y₁.label.symm) far₁
  have X₂' := X₂.arm.transport (other₁ c₂ ne.symm n23) (other₁ c₄ n14.symm n34.symm)
  have Y₂' := Y₂.arm.transport (other₁ c₂ ne.symm n23) (other₁ c₄ n14.symm n34.symm)
  obtain ⟨g₂,par₂,at₂,other₂⟩ := switch_two_arms g₁ X₂' Y₂' free₂ lab
    (X₂.label.trans Y₂.label.symm) far₂
  -- the two helper copies at the first vertex now have the colors `c₁` and `c₂`
  have col₃ : g₂ e₃ = c₁ := (other₂ c₁ ne n14 e₃).mpr (at₁ e₃ X₁.atHub X₁.color)
  have col₄ : g₂ e₄ = c₂ :=
    at₂ e₄ X₂.atHub ((other₁ c₄ n14.symm n34.symm e₄).mpr X₂.color)
  -- the final two-edge path
  obtain ⟨g₃,par₃⟩ := leaf_switch g₂ ne X₁.leaf X₂.leaf (H.otherEnd_incident u e₃) X₁.atHub
    (H.otherEnd_incident u e₄) X₂.atHub col₃ col₄ lab
  refine ⟨g₃,fun x l => ?_⟩
  have h1 := par₁ x (some l)
  have h2 := par₂ x (some l)
  have h3 := par₃ x (some l)
  rw [X₁.label,X₂.label] at h3
  by_cases hx : x = c₁ ∨ x = c₂
  · rw [ite_eq_left hx] at h3
    by_cases li : l = i
    · have nj : ¬ some j = some l := fun h => ij (li.symm.trans (Option.some.inj h).symm)
      have cond : (x = c₁ ∨ x = c₂) ∧ (l = i ∨ l = j) := ⟨hx,Or.inl li⟩
      rw [ite_eq_left (congrArg some li.symm),ite_eq_right nj] at h3
      rw [ite_eq_left cond]
      omega
    · have ni : ¬ some i = some l := fun h => li (Option.some.inj h).symm
      by_cases lj : l = j
      · have cond : (x = c₁ ∨ x = c₂) ∧ (l = i ∨ l = j) := ⟨hx,Or.inr lj⟩
        rw [ite_eq_right ni,ite_eq_left (congrArg some lj.symm)] at h3
        rw [ite_eq_left cond]
        omega
      · have nj : ¬ some j = some l := fun h => lj (Option.some.inj h).symm
        have cond : ¬ ((x = c₁ ∨ x = c₂) ∧ (l = i ∨ l = j)) := fun h => h.2.elim li lj
        rw [ite_eq_right ni,ite_eq_right nj] at h3
        rw [ite_eq_right cond]
        omega
  · have cond : ¬ ((x = c₁ ∨ x = c₂) ∧ (l = i ∨ l = j)) := fun h => hx h.1
    rw [ite_eq_right hx] at h3
    rw [ite_eq_right cond]
    omega

end Kempe

namespace Multigraph

variable {W F : Type*} [Fintype W] [Fintype F] (H : Multigraph W F) {k : ℕ}
  (lab : W → Option (Fin k))

/-- The parity correction along the edges of a graph `Q` on the labels, as a
property of a multigraph with labels: in every proper coloring with `D`
colors, for every edge `ij` of `Q` and all distinct colors `c₁`, `c₂`, some
proper coloring has the old coverage parity at every pair of a color `x` and
a label `l`, toggled if and only if `x ∈ {c₁,c₂}` and `l ∈ {i,j}`. -/
def ParityCorrection (D : ℕ) (Q : SimpleGraph (Fin k)) : Prop :=
  ∀ f : F → Fin D, H.Proper f → ∀ i j, Q.Adj i j → ∀ c₁ c₂ : Fin D, c₁ ≠ c₂ →
    ∃ f' : F → Fin D, H.Proper f' ∧ ∀ (x : Fin D) (l : Fin k),
      H.coverCount f' x (fun w => lab w = some l) % 2 =
        (H.coverCount f x (fun w => lab w = some l) +
          if (x = c₁ ∨ x = c₂) ∧ (l = i ∨ l = j) then 1 else 0) % 2

omit [Fintype F] in
/-- The same property with the edge of `Q` named first and with the
condition on the label before the condition on the color. -/
theorem ParityCorrection.label_first {D : ℕ} {Q : SimpleGraph (Fin k)}
    (h : H.ParityCorrection lab D Q) :
    ∀ i j, Q.Adj i j → ∀ c : F → Fin D, H.Proper c → ∀ c₁ c₂ : Fin D, c₁ ≠ c₂ →
      ∃ c' : F → Fin D, H.Proper c' ∧ ∀ (x : Fin D) (l : Fin k),
        H.coverCount c' x (fun w => lab w = some l) % 2 =
          (H.coverCount c x (fun w => lab w = some l) +
            if (l = i ∨ l = j) ∧ (x = c₁ ∨ x = c₂) then 1 else 0) % 2 := by
  intro i j edge c proper c₁ c₂ ne
  obtain ⟨c',proper',change⟩ := h c proper i j edge c₁ c₂ ne
  refine ⟨c',proper',fun x l => ?_⟩
  have hxl := change x l
  by_cases cond : (x = c₁ ∨ x = c₂) ∧ (l = i ∨ l = j)
  · have cond' : (l = i ∨ l = j) ∧ (x = c₁ ∨ x = c₂) := ⟨cond.2,cond.1⟩
    rw [ite_eq_left cond] at hxl
    rw [ite_eq_left cond']
    exact hxl
  · have cond' : ¬ ((l = i ∨ l = j) ∧ (x = c₁ ∨ x = c₂)) := fun both => cond ⟨both.2,both.1⟩
    rw [ite_eq_right cond] at hxl
    rw [ite_eq_right cond']
    exact hxl

/-- The parity correction (TeX lines 2087–2151) for an arbitrary multigraph
with an exceptional set all of whose vertices have degree `Δ`, labels on the
other vertices, and the properties of the detached graph as hypotheses: the
other vertices have degree at most `aΔ`, the ends outside the exceptional set
of the copies of the large links have degree one, at most `41aΔ` copies at
each exceptional vertex lie outside the large links, and `aΔ ≥ 1`. For an
edge `ij` of `Q₀` and two distinct colors `c₁`, `c₂`, every proper coloring
can be changed to a proper coloring whose coverage parity at `(x,l)` is the
old one, toggled if and only if `x ∈ {c₁,c₂}` and `l ∈ {i,j}`. -/
theorem parity_switch {D : ℕ} {a : ℝ} (one : 1 ≤ a * D)
    (full : ∀ u, lab u = none → H.degree u = D)
    (low : ∀ v, lab v ≠ none → (H.degree v : ℝ) ≤ a * D) (priv : H.PrivateEnds lab a D)
    (few : ∀ u, lab u = none → ((H.outsideLarge lab a D u).card : ℝ) ≤ 41 * a * D)
    {i j : Fin k} (edge : (H.switchGraph lab a D).Adj i j) (f : F → Fin D)
    (proper : H.Proper f) {c₁ c₂ : Fin D} (ne : c₁ ≠ c₂) :
    ∃ f' : F → Fin D, H.Proper f' ∧ ∀ (x : Fin D) (l : Fin k),
      H.coverCount f' x (fun w => lab w = some l) % 2 =
        (H.coverCount f x (fun w => lab w = some l) +
          if (x = c₁ ∨ x = c₂) ∧ (l = i ∨ l = j) then 1 else 0) % 2 := by
  obtain ⟨g,hg⟩ := Kempe.parity_switch_coloring ⟨f,proper⟩ lab one full low priv few edge ne
  exact ⟨g,g.proper,hg⟩

/-- The parity correction along the edges of `Q₀`, as a single property. -/
theorem parityCorrection {D : ℕ} {a : ℝ} (one : 1 ≤ a * D)
    (full : ∀ u, lab u = none → H.degree u = D)
    (low : ∀ v, lab v ≠ none → (H.degree v : ℝ) ≤ a * D) (priv : H.PrivateEnds lab a D)
    (few : ∀ u, lab u = none → ((H.outsideLarge lab a D u).card : ℝ) ≤ 41 * a * D) :
    H.ParityCorrection lab D (H.switchGraph lab a D) :=
  fun f proper _ _ edge _ _ ne => H.parity_switch lab one full low priv few edge f proper ne

/-- The conclusion of the parity correction in terms of evenness: the new
count has the parity of the old one exactly when the pair is not toggled. -/
theorem toggle_iff_even {n n' : ℕ} {P : Prop} [Decidable P] :
    n' % 2 = (n + if P then 1 else 0) % 2 ↔ ((Even n' ↔ Even n) ↔ ¬ P) := by
  rw [Nat.even_iff,Nat.even_iff]
  by_cases h : P
  · rw [ite_eq_left h]
    have right : ((n' % 2 = 0 ↔ n % 2 = 0) ↔ ¬ P) ↔ ¬ (n' % 2 = 0 ↔ n % 2 = 0) :=
      ⟨fun iff both => iff.mp both h,
        fun no => ⟨fun both => (no both).elim,fun np => (np h).elim⟩⟩
    rw [right]
    omega
  · rw [ite_eq_right h,Nat.add_zero]
    have right : ((n' % 2 = 0 ↔ n % 2 = 0) ↔ ¬ P) ↔ (n' % 2 = 0 ↔ n % 2 = 0) :=
      ⟨fun iff => iff.mpr h,fun both => ⟨fun _ => h,fun _ => both⟩⟩
    rw [right]
    omega

/-- The parity correction with its conclusion in terms of evenness: the
coverage count at `(x,l)` keeps its parity exactly when the pair is not one
of the four pairs `(c₁,i)`, `(c₁,j)`, `(c₂,i)`, `(c₂,j)`. -/
theorem parity_switch_even {D : ℕ} {a : ℝ} (one : 1 ≤ a * D)
    (full : ∀ u, lab u = none → H.degree u = D)
    (low : ∀ v, lab v ≠ none → (H.degree v : ℝ) ≤ a * D) (priv : H.PrivateEnds lab a D)
    (few : ∀ u, lab u = none → ((H.outsideLarge lab a D u).card : ℝ) ≤ 41 * a * D)
    {i j : Fin k} (edge : (H.switchGraph lab a D).Adj i j) (f : F → Fin D)
    (proper : H.Proper f) {c₁ c₂ : Fin D} (ne : c₁ ≠ c₂) :
    ∃ f' : F → Fin D, H.Proper f' ∧ ∀ (x : Fin D) (l : Fin k),
      ((Even (H.coverCount f' x (fun w => lab w = some l)) ↔
          Even (H.coverCount f x (fun w => lab w = some l))) ↔
        ¬ ((x = c₁ ∨ x = c₂) ∧ (l = i ∨ l = j))) := by
  obtain ⟨f',proper',h⟩ := H.parity_switch lab one full low priv few edge f proper ne
  exact ⟨f',proper',fun x l => toggle_iff_even.mp (h x l)⟩

end Multigraph

end Overfull.V64
