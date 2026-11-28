import Overfull.Absorption
import Overfull.Walks

/-! The two decompositions of a local matching piece in Section 5.2. -/

namespace Overfull.PathAbsorber

open Finset SimpleGraph

variable {V C : Type*} (G : SimpleGraph V)

/-- The three obstructions to choosing an internal path vertex or edge in the
local construction. Endpoints are distinct and stay fixed. -/
theorem path_avoiding [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (D : SimpleGraph V) [DecidableRel D.Adj] (m d k : ℕ) (x y : V) (distinct : x ≠ y)
    (Z : Finset V) (maxdeg : ∀ v, G.degree v ≤ m) (baddeg : ∀ v, D.degree v ≤ d)
    (many : (k+1)*Z.card*m^k + (k+2)*d*m^k + (k+1)*(k+2)*m^k <
      (G.finsetWalkLength (k+2) x y).card) :
    ∃ p : G.Walk x y, p.length = k+2 ∧
      Function.Injective (fun i : Fin (k+3) => p.getVert i.val) ∧
      (∀ i : Fin (k+1), p.getVert (i.val+1) ∉ Z) ∧ (∀ e ∈ p.edges, e ∉ D.edgeSet) := by
  classical
  let all := G.finsetWalkLength (k+2) x y
  let blocked := all.filter (fun p => ∃ i : Fin (k+1), p.getVert (i.val+1) ∈ Z)
  let edges := walksUsingEdge G D (k+2) x y
  let rep := walksWithRepetition G (k+2) x y
  have count : ((blocked ∪ edges) ∪ rep).card < all.card := by
    apply lt_of_le_of_lt _ many
    apply (card_union_le _ _).trans
    exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      (walkCount_meeting_internal_set_le G m maxdeg k x y Z)
      (walkCount_using_deleted_edge_le G D m d maxdeg baddeg k x y)))
      (walkCount_with_repetition_le G m maxdeg k x y)
  obtain ⟨p, hp, free⟩ := exists_mem_notMem_of_card_lt_card count
  have len := mem_finsetWalkLength_iff.mp hp
  have noRep : ¬internalRepetition G p :=
    fun h => free (mem_union_right _ (mem_filter.mpr ⟨hp,h⟩ : p ∈ rep))
  have strict (i j : Fin (k+3)) (lt : i.val < j.val) : p.getVert i.val ≠ p.getVert j.val := by
    intro eq
    by_cases bound : 0 < i.val ∨ j.val < p.length
    · exact noRep ⟨i.val,j.val,lt,by have := j.isLt; omega,bound,eq⟩
    · have hi : i.val = 0 := by omega
      have hj : j.val = p.length := by have := j.isLt; omega
      rw [hi,hj] at eq
      exact distinct (by simpa using eq)
  refine ⟨p,len,?_,?_,?_⟩
  · intro i j eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact strict i j lt eq
    · exact strict j i gt eq.symm
  · intro i hi
    exact free (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,i,hi⟩)))
  · intro e he hd
    have used : p ∈ edges := by
      simp only [edges,walksUsingEdge,mem_filter]
      exact ⟨hp,e,he,hd⟩
    exact free (mem_union_left _ (mem_union_right _ used))

/-- A matching with exactly the indicated endpoint set. -/
def Matches (M : Set G.edgeSet) (X : Set V) : Prop :=
  (∀ e ∈ M, ∀ v ∈ e.val, v ∈ X) ∧ ∀ v ∈ X, ∃! e : G.edgeSet, e ∈ M ∧ v ∈ e.val

/-- The original edges and the one color edge required at each vertex. -/
def band (M : Set G.edgeSet) (X : Set V) (q : V → C) : Set (G.edgeSet ⊕ (V × C))
  | .inl e => e ∈ M
  | .inr (v,c) => v ∈ X ∧ c = q v

private theorem matching_band (P : V → Set C) (M : Set G.edgeSet) (X : Set V) (q : V → C)
    (mat : Matches G M X) (avail : ∀ v ∈ X, q v ∈ P v)
    (constant : ∀ e ∈ M, ∀ v ∈ e.val, ∀ w ∈ e.val, q v = q w) :
    Decomposable (triangleSupport G) (allowedTriangle G P) (band G M X q) := by
  let use (t : G.edgeSet × C) := t.1 ∈ M ∧ ∀ v ∈ t.1.val, t.2 = q v
  have end_mem (e : G.edgeSet) : e.val.out.1 ∈ e.val := by
    have h : e.val.out.1 ∈ s(e.val.out.1,e.val.out.2) := Sym2.mem_mk_left _ _
    simpa only [e.val.out_eq] using h
  refine ⟨use,?_,?_,?_⟩
  · intro t h v hv
    rw [h.2 v hv]
    exact avail v (mat.1 t.1 h.1 v hv)
  · rintro t ht (e | ⟨v,c⟩) he
    · exact (show e = t.1 from he) ▸ ht.1
    · exact ⟨mat.1 t.1 ht.1 v he.1, he.2.trans (ht.2 v he.1)⟩
  · rintro (e | ⟨v,c⟩) he
    · refine ⟨(e,q e.val.out.1),⟨⟨he,fun v hv => constant e he _ (end_mem e) v hv⟩,rfl⟩,?_⟩
      rintro ⟨f,a⟩ ⟨h,ef⟩
      change e = f at ef
      subst f
      exact Prod.ext rfl (h.2 _ (end_mem e))
    · obtain ⟨e, ⟨hem,hve⟩, unique⟩ := mat.2 v he.1
      refine ⟨(e,c), ⟨⟨hem,fun w hw => he.2.trans (constant e hem v hve w hw)⟩,hve,rfl⟩,?_⟩
      rintro ⟨f,a⟩ ⟨h,hit⟩
      exact Prod.ext (unique f ⟨h.1,hit.1⟩) hit.2.symm

private theorem union_decomposable {E T : Type*} (support : T → Set E) (allowed : T → Prop)
    {S U : Set E} (apart : Disjoint S U)
    (s : Decomposable support allowed S) (u : Decomposable support allowed U) :
    Decomposable support allowed (S ∪ U) := by
  obtain ⟨useS,ls,cs⟩ := s
  obtain ⟨useU,lu,cu⟩ := u
  refine ⟨fun t => useS t ∨ useU t,fun t h => h.elim (ls t) (lu t),?_,?_⟩
  · rintro t (ht | ht) e he
    · exact Or.inl (cs.1 t ht he)
    · exact Or.inr (cu.1 t ht he)
  · rintro e (he | he)
    · obtain ⟨t,⟨ht,hit⟩,uniq⟩ := cs.2 e he
      refine ⟨t,⟨Or.inl ht,hit⟩,?_⟩
      rintro t' ⟨hs | hu, hmem⟩
      · exact uniq t' ⟨hs,hmem⟩
      · exact (Set.disjoint_left.mp apart he (cu.1 t' hu hmem)).elim
    · obtain ⟨t,⟨ht,hit⟩,uniq⟩ := cu.2 e he
      refine ⟨t,⟨Or.inr ht,hit⟩,?_⟩
      rintro t' ⟨hs | hu, hmem⟩
      · exact (Set.disjoint_left.mp apart (cs.1 t' hs hmem) he).elim
      · exact uniq t' ⟨hu,hmem⟩

private theorem band_disjoint {M N : Set G.edgeSet} {X Y : Set V} {p q : V → C}
    (hm : Disjoint M N) (hc : ∀ v ∈ X, v ∈ Y → p v ≠ q v) :
    Disjoint (band G M X p) (band G N Y q) := by
  apply Set.disjoint_left.mpr
  rintro (e | ⟨v,c⟩) h h'
  · exact Set.disjoint_left.mp hm h h'
  · exact hc v h.1 h'.1 (h.2.symm.trans h'.2)

/-- The two actual triangle covers of a local piece. The first and second
path-edge matchings are the alternating positions along the odd paths. The
third matching is the original matching of the piece, with its color edge
at an endpoint determined by the prescribed path pair. -/
theorem switch (P : V → Set C) (red blue old : Set G.edgeSet) (inside ends : Set V)
    (q : V → C) (c₀ : C) (mr : Matches G red (inside ∪ ends)) (mb : Matches G blue inside)
    (mo : Matches G old ends) (rb : Disjoint red blue) (ro : Disjoint red old)
    (bo : Disjoint blue old) (separate : Disjoint inside ends)
    (distinct : ∀ v ∈ inside ∪ ends, q v ≠ c₀)
    (common : ∀ v ∈ inside ∪ ends, c₀ ∈ P v) (paired : ∀ v ∈ inside ∪ ends, q v ∈ P v)
    (redLabel : ∀ e ∈ red, ∀ v ∈ e.val, ∀ w ∈ e.val, q v = q w)
    (blueLabel : ∀ e ∈ blue, ∀ v ∈ e.val, ∀ w ∈ e.val, q v = q w) :
    let R := band G red (inside ∪ ends) (fun _ => c₀) ∪ band G blue inside q
    let J := band G old ends q
    Disjoint R J ∧ Decomposable (triangleSupport G) (allowedTriangle G P) R ∧
      Decomposable (triangleSupport G) (allowedTriangle G P) (R ∪ J) := by
  intro R J
  have off := union_decomposable (triangleSupport G) (allowedTriangle G P)
    (band_disjoint G rb (fun v h _ => (distinct v h).symm))
    (matching_band G P _ _ _ mr common (by intros; rfl))
    (matching_band G P _ _ _ mb (fun v hv => paired v (Or.inl hv)) blueLabel)
  have tail := union_decomposable (triangleSupport G) (allowedTriangle G P)
    (band_disjoint G bo (fun v h h' => (Set.disjoint_left.mp separate h h').elim))
    (matching_band G P _ _ (fun _ => c₀) mb (fun v hv => common v (Or.inl hv)) (by intros; rfl))
    (matching_band G P _ _ (fun _ => c₀) mo (fun v hv => common v (Or.inr hv)) (by intros; rfl))
  have on := union_decomposable (triangleSupport G) (allowedTriangle G P)
    (Set.disjoint_union_right.mpr ⟨band_disjoint G rb (fun v h _ => distinct v h),
      band_disjoint G ro (fun v h _ => distinct v h)⟩)
    (matching_band G P _ _ q mr paired redLabel) tail
  have identity : R ∪ J = band G red (inside ∪ ends) q ∪
      (band G blue inside (fun _ => c₀) ∪ band G old ends (fun _ => c₀)) := by
    ext e
    rcases e with e | ⟨v,c⟩
    · change (e ∈ red ∨ e ∈ blue) ∨ e ∈ old ↔ e ∈ red ∨ e ∈ blue ∨ e ∈ old
      tauto
    · change (((v ∈ inside ∨ v ∈ ends) ∧ c = c₀) ∨ v ∈ inside ∧ c = q v) ∨
        v ∈ ends ∧ c = q v ↔
          ((v ∈ inside ∨ v ∈ ends) ∧ c = q v) ∨ (v ∈ inside ∧ c = c₀) ∨ v ∈ ends ∧ c = c₀
      tauto
  exact ⟨Set.disjoint_union_left.mpr ⟨band_disjoint G ro (fun v h _ => (distinct v h).symm),
    band_disjoint G bo (fun v h h' => (Set.disjoint_left.mp separate h h').elim)⟩,off,identity ▸ on⟩

variable {I T : Type*}

private def edgeAt (endpt : T × Bool → V)
    (adj : ∀ i, G.Adj (endpt (i,false)) (endpt (i,true))) (i : T) : G.edgeSet :=
  ⟨s(endpt (i,false),endpt (i,true)),G.mem_edgeSet.mpr (adj i)⟩

private theorem at_mem (endpt : T × Bool → V)
    (adj : ∀ i, G.Adj (endpt (i,false)) (endpt (i,true))) (i : T) (v : V) :
    v ∈ (edgeAt G endpt adj i).val ↔ ∃ b : Bool, endpt (i,b) = v := by
  change v ∈ s(endpt (i,false),endpt (i,true)) ↔ _
  rw [Sym2.mem_iff]
  constructor
  · rintro (h | h)
    · exact ⟨false,h.symm⟩
    · exact ⟨true,h.symm⟩
  · rintro ⟨b,h⟩
    cases b
    · exact Or.inl h.symm
    · exact Or.inr h.symm

private theorem matches_positions (endpt : T × Bool → V) (inj : Function.Injective endpt)
    (adj : ∀ i, G.Adj (endpt (i,false)) (endpt (i,true))) :
    Matches G (Set.range (edgeAt G endpt adj)) (Set.range endpt) := by
  constructor
  · rintro _ ⟨i,rfl⟩ v hv
    obtain ⟨b,h⟩ := (at_mem G endpt adj i v).mp hv
    exact ⟨(i,b),h⟩
  · rintro _ ⟨⟨i,b⟩,rfl⟩
    refine ⟨edgeAt G endpt adj i,⟨⟨i,rfl⟩,(at_mem G endpt adj i _).mpr ⟨b,rfl⟩⟩,?_⟩
    rintro _ ⟨⟨j,rfl⟩,hv⟩
    obtain ⟨d,eq⟩ := (at_mem G endpt adj j _).mp hv
    exact congrArg (edgeAt G endpt adj) (congrArg Prod.fst (inj eq))

/-- A path of odd length `2*k+1` has `2*k+2` vertex positions. -/
abbrev Positions (I : Type*) (k : ℕ) := I × Fin (2*k+2)

private def redPos (k : ℕ) (t : (I × Fin (k+1)) × Bool) : Positions I k :=
  (t.1.1,⟨2*t.1.2.val+t.2.toNat, by have h := t.1.2.isLt; cases t.2 <;> simp <;> omega⟩)

private def bluePos (k : ℕ) (t : (I × Fin k) × Bool) : Positions I k :=
  (t.1.1,⟨2*t.1.2.val+1+t.2.toNat, by have h := t.1.2.isLt; cases t.2 <;> simp⟩)

def endPos (k : ℕ) (t : I × Bool) : Positions I k :=
  (t.1,if t.2 then ⟨2*k+1,by omega⟩ else 0)

private theorem red_injective (k : ℕ) : Function.Injective (redPos (I := I) k) := by
  rintro ⟨⟨i,n⟩,b⟩ ⟨⟨j,m⟩,c⟩ eq
  have hi : i = j := congrArg Prod.fst eq
  subst j
  have hn := congrArg (fun s : Positions I k => s.2.val) eq
  cases b <;> cases c <;> simp [redPos] at hn <;> simp_all [Fin.ext_iff] <;> omega

private theorem blue_injective (k : ℕ) : Function.Injective (bluePos (I := I) k) := by
  rintro ⟨⟨i,n⟩,b⟩ ⟨⟨j,m⟩,c⟩ eq
  have hi : i = j := congrArg Prod.fst eq
  subst j
  have hn := congrArg (fun s : Positions I k => s.2.val) eq
  cases b <;> cases c <;> simp [bluePos] at hn <;> simp_all [Fin.ext_iff] <;> omega

private theorem red_surjective (k : ℕ) : Function.Surjective (redPos (I := I) k) := by
  rintro ⟨i,j⟩
  let t : Fin (k+1) := ⟨j.val/2, by have h := j.isLt; omega⟩
  by_cases h : j.val % 2 = 0
  · exact ⟨((i,t),false),Prod.ext rfl (Fin.ext (by simp [redPos,t]; omega))⟩
  · exact ⟨((i,t),true),Prod.ext rfl (Fin.ext (by simp [redPos,t]; omega))⟩

private theorem blue_interior (k : ℕ) (t : (I × Fin k) × Bool) :
    0 < (bluePos k t).2.val ∧ (bluePos k t).2.val < 2*k+1 := by
  have h := t.1.2.isLt
  cases h' : t.2 <;> simp [bluePos,h']
  omega

private theorem blue_of_interior (k : ℕ) (p : Positions I k) (lo : 0 < p.2.val)
    (hi : p.2.val < 2*k+1) : p ∈ Set.range (bluePos (I := I) k) := by
  let t : Fin k := ⟨(p.2.val-1)/2,by omega⟩
  by_cases h : p.2.val % 2 = 1
  · exact ⟨((p.1,t),false),Prod.ext rfl (Fin.ext (by simp [bluePos,t]; omega))⟩
  · exact ⟨((p.1,t),true),Prod.ext rfl (Fin.ext (by simp [bluePos,t]; omega))⟩

private theorem end_iff (k : ℕ) (p : Positions I k) :
    p ∈ Set.range (endPos (I := I) k) ↔ p.2.val = 0 ∨ p.2.val = 2*k+1 := by
  constructor
  · rintro ⟨⟨i,b⟩,rfl⟩
    cases b <;> simp [endPos]
  · rintro (h | h)
    · exact ⟨(p.1,false),Prod.ext rfl (Fin.ext h.symm)⟩
    · exact ⟨(p.1,true),Prod.ext rfl (Fin.ext h.symm)⟩

private noncomputable def label {k : ℕ} (v : Positions I k ↪ V) (col : I → C) (c₀ : C) (x : V) : C := by
  classical
  exact if h : ∃ t, v t = x then col h.choose.1 else c₀

private theorem label_at {k : ℕ} (v : Positions I k ↪ V) (col : I → C) (c₀ : C)
    (p : Positions I k) : label v col c₀ (v p) = col p.1 := by
  classical
  simp [label]

/-- The matching piece before its auxiliary paths are added. Its incidence
colors use the pairing of endpoints at each occurrence of a color. -/
def piece (old : Set G.edgeSet) (ends : I × Bool → V) (col : I → C) :
    Set (G.edgeSet ⊕ (V × C))
  | .inl e => e ∈ old
  | .inr (v,c) => ∃ i b, ends (i,b) = v ∧ c = col i

private theorem label_constant {k : ℕ} (v : Positions I k ↪ V) (col : I → C) (c₀ : C)
    (slot : T × Bool → Positions I k) (owner : T → I) (same : ∀ i b, (slot (i,b)).1 = owner i)
    (adj : ∀ i, G.Adj (v (slot (i,false))) (v (slot (i,true)))) :
    ∀ e ∈ Set.range (edgeAt G (fun t => v (slot t)) adj), ∀ x ∈ e.val, ∀ y ∈ e.val,
      label v col c₀ x = label v col c₀ y := by
  rintro _ ⟨i,rfl⟩ x hx y hy
  obtain ⟨b,rfl⟩ := (at_mem G _ adj i x).mp hx
  obtain ⟨c,rfl⟩ := (at_mem G _ adj i y).mp hy
  simp only [label_at, same]

/-- Build the switch directly from vertex-disjoint odd paths in the host.
The matching supplied by the piece may pair any two terminal vertices,
including the two termini of the same path. -/
theorem absorb_paths (P : V → Set C) (k : ℕ) (hk : 1 ≤ k) (v : Positions I k ↪ V)
    (step : ∀ i (j : Fin (2*k+1)), G.Adj (v (i,j.castSucc)) (v (i,j.succ)))
    (old : Set G.edgeSet) (matching : Matches G old (Set.range (fun t => v (endPos k t))))
    (c₀ : C) (col : I → C) (distinct : ∀ i, col i ≠ c₀)
    (avail : ∀ p : Positions I k, c₀ ∈ P (v p) ∧ col p.1 ∈ P (v p))
    (F : Set (G.edgeSet ⊕ (V × C)))
    (avoidsEdge : ∀ i (j : Fin (2*k+1)) (e : G.edgeSet),
      e.val = s(v (i,j.castSucc),v (i,j.succ)) → Sum.inl e ∉ F)
    (avoidsCommon : ∀ p : Positions I k, Sum.inr (v p,c₀) ∉ F)
    (avoidsPaired : ∀ p : Positions I k, 0 < p.2.val → p.2.val < 2*k+1 →
      Sum.inr (v p,col p.1) ∉ F) :
    let J := piece G old (fun t => v (endPos k t)) col
    ∃ R, Disjoint R F ∧ Disjoint R J ∧ Decomposable (triangleSupport G) (allowedTriangle G P) R ∧
      Decomposable (triangleSupport G) (allowedTriangle G P) (R ∪ J) := by
  intro J
  let re (t : (I × Fin (k+1)) × Bool) := v (redPos k t)
  let be (t : (I × Fin k) × Bool) := v (bluePos k t)
  let ee (t : I × Bool) := v (endPos k t)
  let ra (i : I × Fin (k+1)) : G.Adj (re (i,false)) (re (i,true)) :=
    step i.1 ⟨2*i.2.val,by have := i.2.isLt; omega⟩
  let ba (i : I × Fin k) : G.Adj (be (i,false)) (be (i,true)) :=
    step i.1 ⟨2*i.2.val+1,by have := i.2.isLt; omega⟩
  let red := Set.range (edgeAt G re ra)
  let blue := Set.range (edgeAt G be ba)
  let inside := Set.range be
  let ends := Set.range ee
  let q := label v col c₀
  have all : Set.range re = inside ∪ ends := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      let p := redPos k t
      by_cases h : p.2.val = 0 ∨ p.2.val = 2*k+1
      · obtain ⟨s,hs⟩ := (end_iff k p).mpr h
        exact Or.inr ⟨s,congrArg (fun z => v z) hs⟩
      · obtain ⟨s,hs⟩ := blue_of_interior k p (by omega) (by have := p.2.isLt; omega)
        exact Or.inl ⟨s,congrArg (fun z => v z) hs⟩
    · rintro (⟨s,rfl⟩ | ⟨s,rfl⟩)
      · obtain ⟨t,ht⟩ := red_surjective k (bluePos k s)
        exact ⟨t,congrArg (fun z => v z) ht⟩
      · obtain ⟨t,ht⟩ := red_surjective k (endPos k s)
        exact ⟨t,congrArg (fun z => v z) ht⟩
  have separate : Disjoint inside ends := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,ht⟩
    have h := (end_iff k (bluePos k s)).mp ⟨t,v.injective ht⟩
    have bounds := blue_interior k s
    omega
  have rb : Disjoint red blue := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨r,rfl⟩ ⟨b,h⟩
    have eq : s(be (b,false),be (b,true)) = s(re (r,false),re (r,true)) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp eq with eq | eq
    all_goals
      have eq₁ := congrArg (fun p : Positions I k => p.2.val) (v.injective eq.1)
      have eq₂ := congrArg (fun p : Positions I k => p.2.val) (v.injective eq.2)
      simp [redPos,bluePos] at eq₁ eq₂
      omega
  have bo : Disjoint blue old := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ho
    have hit := (at_mem G be ba i _).mpr ⟨false,rfl⟩
    exact Set.disjoint_left.mp separate ⟨(i,false),rfl⟩ (matching.1 _ ho _ hit)
  have ro : Disjoint red old := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ho
    have both (b : Bool) :
        ¬(0 < (redPos k (i,b)).2.val ∧ (redPos k (i,b)).2.val < 2*k+1) := by
      intro bounds
      obtain ⟨s,hs⟩ := blue_of_interior k (redPos k (i,b)) bounds.1 bounds.2
      have hit := (at_mem G re ra i _).mpr ⟨b,rfl⟩
      exact Set.disjoint_left.mp separate ⟨s,congrArg (fun z => v z) hs⟩ (matching.1 _ ho _ hit)
    have f := both false
    have t := both true
    have lim := i.2.isLt
    change ¬(0 < 2*i.2.val ∧ 2*i.2.val < 2*k+1) at f
    change ¬(0 < 2*i.2.val+1 ∧ 2*i.2.val+1 < 2*k+1) at t
    omega
  have available (x : V) (hx : x ∈ inside ∪ ends) : c₀ ∈ P x ∧ q x ∈ P x ∧ q x ≠ c₀ := by
    obtain ⟨p,rfl⟩ := all.symm ▸ hx
    simp only [q, re, label_at]
    exact ⟨(avail _).1,(avail _).2,distinct _⟩
  have mr : Matches G red (inside ∪ ends) := all ▸ matches_positions G re
    (v.injective.comp (red_injective k)) ra
  have mb := matches_positions G be (v.injective.comp (blue_injective k)) ba
  have sr := label_constant G v col c₀ (redPos k) Prod.fst (fun _ _ => rfl) ra
  have sb := label_constant G v col c₀ (bluePos k) Prod.fst (fun _ _ => rfl) ba
  have two := switch G P red blue old inside ends q c₀ mr mb matching rb ro bo separate
    (fun x hx => (available x hx).2.2) (fun x hx => (available x hx).1)
    (fun x hx => (available x hx).2.1) sr sb
  have pieceEq : J = band G old ends q := by
    ext a
    rcases a with e | ⟨x,c⟩
    · rfl
    · constructor
      · rintro ⟨i,b,rfl,h⟩
        exact ⟨⟨(i,b),rfl⟩,h.trans (label_at v col c₀ (endPos k (i,b))).symm⟩
      · rintro ⟨⟨⟨i,b⟩,rfl⟩,h⟩
        exact ⟨i,b,rfl,h.trans (label_at v col c₀ (endPos k (i,b)))⟩
  rw [pieceEq]
  refine ⟨_,?_,two⟩
  apply Set.disjoint_left.mpr
  rintro (e | ⟨x,c⟩) he hf
  · rcases he with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact avoidsEdge i.1 ⟨2*i.2.val,by have := i.2.isLt; omega⟩ _ rfl hf
    · exact avoidsEdge i.1 ⟨2*i.2.val+1,by have := i.2.isLt; omega⟩ _ rfl hf
  · rcases he with he | he
    · obtain ⟨t,rfl⟩ := all.symm ▸ he.1
      have hc : c = c₀ := he.2
      subst c
      exact avoidsCommon (redPos k t) hf
    · obtain ⟨t,rfl⟩ := he.1
      have eq := he.2.trans (label_at v col c₀ (bluePos k t))
      exact avoidsPaired _ (blue_interior k t).1 (blue_interior k t).2 (eq ▸ hf)

/-- One row of path positions with the prescribed endpoints. Internal
vertices avoid the full set of prescribed endpoints. -/
structure Row (n : ℕ) (ends : I × Bool ↪ V) (i : I) (r : Fin (n+1) → V) : Prop where
  injective : Function.Injective r
  first : r 0 = ends (i,false)
  last : r (Fin.last n) = ends (i,true)
  internal : ∀ t : Fin (n+1), 0 < t.val → t.val < n → r t ∉ Set.range ends

private theorem row_endpoint {n : ℕ} {ends : I × Bool ↪ V} {i : I} {r : Fin (n+1) → V}
    (h : Row n ends i r) (t : Fin (n+1)) (z : I × Bool) (eq : r t = ends z) : i = z.1 := by
  by_cases start : t.val = 0
  · have ht : t = 0 := Fin.ext start
    exact congrArg Prod.fst (ends.injective (h.first.symm.trans (ht ▸ eq)))
  by_cases stop : t.val = n
  · have ht : t = Fin.last n := Fin.ext stop
    exact congrArg Prod.fst (ends.injective (h.last.symm.trans (ht ▸ eq)))
  have lower : 0 < t.val := by omega
  have upper : t.val < n := by have := t.isLt; omega
  exact (h.internal t lower upper ⟨z,eq.symm⟩).elim

/-- Sequentially select the rows, avoiding already chosen rows at every
internal position. Each test excludes at most `|I|*(n+1)` previously chosen
vertices. The result is a single embedding of all positions. -/
theorem choose_disjoint_rows [Fintype I] [DecidableEq V] (n : ℕ) (ends : I × Bool ↪ V)
    (good : I → (Fin (n+1) → V) → Prop)
    (supply : ∀ i (used : Finset V), used.card ≤ Fintype.card I*(n+1) →
      ∃ r : Fin (n+1) → V, Row n ends i r ∧ good i r ∧
        ∀ t : Fin (n+1), 0 < t.val → t.val < n → r t ∉ used) :
    ∃ pos : (I × Fin (n+1)) ↪ V, ∀ i, Row n ends i (fun t => pos (i,t)) ∧ good i (fun t => pos (i,t)) := by
  classical
  have chooseSet (s : Finset I) : ∃ rows : I → Fin (n+1) → V,
      (∀ i ∈ s, Row n ends i (rows i) ∧ good i (rows i)) ∧
      (s : Set I).PairwiseDisjoint (fun i => Set.range (rows i)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun i _ => ends (i,false),by simp,by simp⟩
    | @insert i s fresh ih =>
      obtain ⟨rows,valid,apart⟩ := ih
      let used := s.biUnion (fun j => univ.image (rows j))
      have size : used.card ≤ Fintype.card I*(n+1) :=
        (card_biUnion_le_card_mul s _ (n+1) (fun j _ => card_image_le.trans (by simp))).trans
          (Nat.mul_le_mul_right _ (card_le_univ s))
      obtain ⟨r,hr,hgood,avoids⟩ := supply i used size
      have split (j : I) (hj : j ∈ s) : Disjoint (Set.range r) (Set.range (rows j)) := by
        apply Set.disjoint_left.mpr
        rintro _ ⟨t,rfl⟩ ⟨u,eq⟩
        have ne : j ≠ i := fun h => fresh (h ▸ hj)
        by_cases start : t.val = 0
        · have ht : t = 0 := Fin.ext start
          exact ne (row_endpoint (valid j hj).1 u (i,false) (eq.trans (ht ▸ hr.first)))
        by_cases stop : t.val = n
        · have ht : t = Fin.last n := Fin.ext stop
          exact ne (row_endpoint (valid j hj).1 u (i,true) (eq.trans (ht ▸ hr.last)))
        apply avoids t (by omega) (by have := t.isLt; omega)
        exact mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨u,mem_univ _,eq⟩⟩
      let next j := if j=i then r else rows j
      have newRow : next i = r := by simp [next]
      have keep (j) (hj : j ∈ s) : next j = rows j := by
        have hn : j ≠ i := fun h => fresh (h ▸ hj)
        simp [next,hn]
      refine ⟨next,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · rw [newRow]; exact ⟨hr,hgood⟩
        · rw [keep j hj]; exact valid j hj
      · intro a ha b hb ne
        change Disjoint (Set.range (next a)) (Set.range (next b))
        by_cases eq : a=i
        · subst a
          have inS := (mem_insert.mp hb).resolve_left ne.symm
          rw [newRow,keep b inS]
          exact split b inS
        · have aS := (mem_insert.mp ha).resolve_left eq
          by_cases eq' : b=i
          · subst b
            rw [keep a aS,newRow]; exact (split a aS).symm
          · have bS := (mem_insert.mp hb).resolve_left eq'
            rw [keep a aS,keep b bS]; exact apart aS bS ne
  obtain ⟨rows,valid,apart⟩ := chooseSet univ
  let pos : I × Fin (n+1) ↪ V := ⟨fun t => rows t.1 t.2,by
    rintro ⟨i,t⟩ ⟨j,u⟩ eq
    by_cases h : i=j
    · subst j; exact Prod.ext rfl ((valid i (mem_univ _)).1.injective eq)
    · exact (Set.disjoint_left.mp (apart (mem_univ i) (mem_univ j) h) ⟨t,rfl⟩ ⟨u,eq.symm⟩).elim⟩
  exact ⟨pos,fun i => valid i (mem_univ _)⟩

/-- Choose the path positions in the original graph from its native walk
counts. The cost includes the forbidden vertices for the current color,
every prescribed endpoint and at most `|I|*(2*k+2)` earlier path vertices. -/
theorem host_positions [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (m d k : ℕ) (hk : 1 ≤ k)
    (ends : I × Bool ↪ V) (Z : I → Finset V)
    (maxdeg : ∀ v, G.degree v ≤ m) (baddeg : ∀ v, D.degree v ≤ d)
    (many : ∀ i, (2*k)*((Z i).card + Fintype.card I*2 + Fintype.card I*(2*k+2))*m^(2*k-1) +
      (2*k+1)*d*m^(2*k-1) + (2*k)*(2*k+1)*m^(2*k-1) <
        (G.finsetWalkLength (2*k+1) (ends (i,false)) (ends (i,true))).card) :
    ∃ v : Positions I k ↪ V,
      (∀ i b, v (endPos k (i,b)) = ends (i,b)) ∧
      (∀ i (t : Fin (2*k+1)), G.Adj (v (i,t.castSucc)) (v (i,t.succ)) ∧
        s(v (i,t.castSucc),v (i,t.succ)) ∉ D.edgeSet) ∧
      ∀ p : Positions I k, 0 < p.2.val → p.2.val < 2*k+1 → v p ∉ Z p.1 := by
  classical
  let n := 2*k+1
  let low := 2*k-1
  have a : low+1 = 2*k := by dsimp [low]; omega
  have b : low+2 = n := by dsimp [n]; omega
  have c : low+3 = n+1 := by omega
  let good (i : I) (r : Fin (n+1) → V) :=
    (∀ t : Fin n, G.Adj (r t.castSucc) (r t.succ) ∧ s(r t.castSucc,r t.succ) ∉ D.edgeSet) ∧
    ∀ t : Fin (n+1), 0 < t.val → t.val < n → r t ∉ Z i
  let allEnds := univ.image (fun z : I × Bool => ends z)
  have endsize : allEnds.card ≤ Fintype.card I*2 := card_image_le.trans (by simp)
  have supply (i : I) (used : Finset V) (size : used.card ≤ Fintype.card I*(n+1)) :
      ∃ r : Fin (n+1) → V, Row n ends i r ∧ good i r ∧
        ∀ t : Fin (n+1), 0 < t.val → t.val < n → r t ∉ used := by
    let ban := (Z i ∪ allEnds) ∪ used
    have bound : ban.card ≤ (Z i).card + Fintype.card I*2 + Fintype.card I*(n+1) :=
      (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left endsize _)) size)
    have plenty : (low+1)*ban.card*m^low + (low+2)*d*m^low + (low+1)*(low+2)*m^low <
        (G.finsetWalkLength (low+2) (ends (i,false)) (ends (i,true))).card := by
      rw [a,b]
      apply lt_of_le_of_lt _ (many i)
      gcongr
    have ne : ends (i,false) ≠ ends (i,true) := by
      intro eq
      simpa using congrArg Prod.snd (ends.injective eq)
    obtain ⟨p,len,inj,avoid,edges⟩ := path_avoiding G D m d low _ _ ne ban maxdeg baddeg plenty
    rw [b] at len
    rw [c] at inj
    let r (t : Fin (n+1)) := p.getVert t.val
    have clean (t : Fin (n+1)) (lo : 0 < t.val) (hi : t.val < n) : r t ∉ ban := by
      let j : Fin (low+1) := ⟨t.val-1,by omega⟩
      have eq : j.val+1 = t.val := by dsimp [j]; omega
      simpa only [r,← eq] using avoid j
    refine ⟨r,⟨inj,p.getVert_zero,?_,?_⟩,⟨?_,?_⟩,?_⟩
    · change p.getVert n = _
      rw [← len,p.getVert_length]
    · intro t lo hi h
      obtain ⟨z,hz⟩ := h
      exact clean t lo hi (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨z,mem_univ _,hz⟩)))
    · intro t
      have ht : t.val < p.length := by rw [len]; exact t.isLt
      refine ⟨p.adj_getVert_succ ht,?_⟩
      exact edges _ (p.mk_mem_edges_iff_exists.mpr ⟨t.val,ht,rfl⟩)
    · intro t lo hi hz
      exact clean t lo hi (mem_union_left _ (mem_union_left _ hz))
    · intro t lo hi hz
      exact clean t lo hi (mem_union_right _ hz)
  obtain ⟨v,valid⟩ := choose_disjoint_rows n ends good supply
  refine ⟨v,?_,fun i => (valid i).2.1,fun p => (valid p.1).2.2 p.2⟩
  intro i b'
  cases b'
  · exact (valid i).1.first
  · exact (valid i).1.last

/-- Pick the common color after the endpoint palettes, unavailable
incidences and colors already appearing in the piece have been counted. -/
theorem common_color [Fintype C] [DecidableEq C] (X : Finset V) (P used : V → Finset C)
    (colors : Finset C) (t d : ℕ) (holes : ∀ v ∈ X, (P v)ᶜ.card ≤ t)
    (blocked : ∀ v ∈ X, (used v).card ≤ d)
    (space : colors.card + X.card*(t+d) < Fintype.card C) :
    ∃ c ∉ colors, ∀ v ∈ X, c ∈ P v ∧ c ∉ used v := by
  classical
  let bad := colors ∪ X.biUnion (fun v => (P v)ᶜ ∪ used v)
  have size : bad.card < (univ : Finset C).card := by
    apply lt_of_le_of_lt (card_union_le _ _) _
    apply lt_of_le_of_lt (Nat.add_le_add_left (card_biUnion_le_card_mul X _ (t+d) (fun v hv =>
      (card_union_le _ _).trans (Nat.add_le_add (holes v hv) (blocked v hv)))) _) _
    simpa using space
  obtain ⟨c,_,free⟩ := exists_mem_notMem_of_card_lt_card size
  refine ⟨c,fun h => free (mem_union_left _ h),?_⟩
  intro v hv
  have clearAt : c ∉ (P v)ᶜ ∪ used v := fun h => free (mem_union_right _ (mem_biUnion.mpr ⟨v,hv,h⟩))
  simpa using clearAt

/-- The graph of original edges already reserved or forbidden at this step. -/
def forbiddenOriginals (F : Set (G.edgeSet ⊕ (V × C))) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (Subtype.val '' {e : G.edgeSet | Sum.inl e ∈ F})

noncomputable instance (F : Set (G.edgeSet ⊕ (V × C))) : DecidableRel (forbiddenOriginals G F).Adj :=
  fun _ _ => Classical.propDecidable _

private theorem forbidden_original {F : Set (G.edgeSet ⊕ (V × C))} (e : G.edgeSet)
    (h : Sum.inl e ∈ F) : e.val ∈ (forbiddenOriginals G F).edgeSet := by
  rw [forbiddenOriginals, SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨⟨e,h,rfl⟩,G.not_isDiag_of_mem_edgeSet e.property⟩

/-- The full local construction of Section 5.2, Step 3, in a finite host. The
endpoints are paired at their prescribed colors and the old original edges
match these endpoints. Degree and omission bounds suffice to choose the common
color and every new path. The resulting auxiliary edges avoid the previously
reserved set and have both required decompositions into actual allowed triangles. -/
theorem absorb_matching_piece [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype C] [DecidableEq C] [Fintype I]
    (P : V → Finset C) (ends : I × Bool ↪ V) (col : I → C)
    (old : Set G.edgeSet) (matching : Matches G old (Set.range ends))
    (requested : ∀ i b, col i ∈ P (ends (i,b)))
    (F : Finset (G.edgeSet ⊕ (V × C))) (busyV : Finset V) (busyC : Finset C)
    (k m d holes : ℕ) (hk : 1 ≤ k) (maxdeg : ∀ v, G.degree v ≤ m)
    (baddeg : ∀ v, (forbiddenOriginals G (F : Set (G.edgeSet ⊕ (V × C)))).degree v ≤ d)
    (rowHoles : ∀ v, (P v)ᶜ.card ≤ holes)
    (colHoles : ∀ c : C, (univ.filter (fun v => c ∉ P v)).card ≤ holes)
    (rowUsed : ∀ v : V, (univ.filter (fun c : C => Sum.inr (v,c) ∈ F)).card ≤ d)
    (colUsed : ∀ c : C, (univ.filter (fun v : V => Sum.inr (v,c) ∈ F)).card ≤ d)
    (colorSpace : busyC.card + Fintype.card I + (Fintype.card I*2)*(holes+d) < Fintype.card C)
    (walkSpace : ∀ i,
      (2*k)*(busyV.card+2*(holes+d) + Fintype.card I*2 + Fintype.card I*(2*k+2))*m^(2*k-1) +
        (2*k+1)*d*m^(2*k-1) + (2*k)*(2*k+1)*m^(2*k-1) <
        (G.finsetWalkLength (2*k+1) (ends (i,false)) (ends (i,true))).card) :
    let J := piece G old ends col
    ∃ R, Disjoint R (F : Set (G.edgeSet ⊕ (V × C))) ∧ Disjoint R J ∧
      Decomposable (triangleSupport G) (allowedTriangle G (fun v => P v)) R ∧
      Decomposable (triangleSupport G) (allowedTriangle G (fun v => P v)) (R ∪ J) := by
  classical
  intro J
  let X := univ.image (fun t : I × Bool => ends t)
  let avoid := busyC ∪ univ.image col
  let used (x : V) := univ.filter (fun c : C => Sum.inr (x,c) ∈ F)
  have Xsize : X.card ≤ Fintype.card I*2 := card_image_le.trans (by simp)
  have Asize : avoid.card ≤ busyC.card+Fintype.card I :=
    (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans (by simp)) _)
  obtain ⟨c₀,fresh,original⟩ := common_color X P used avoid holes d
    (fun v _ => rowHoles v) (fun v _ => rowUsed v)
    (lt_of_le_of_lt (Nat.add_le_add Asize (Nat.mul_le_mul_right _ Xsize)) colorSpace)
  have distinct (i : I) : col i ≠ c₀ := by
    rintro rfl
    exact fresh (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  have ep (i : I) (b : Bool) : c₀ ∈ P (ends (i,b)) ∧ Sum.inr (ends (i,b),c₀) ∉ F := by
    obtain ⟨allowed,free⟩ := original _ (mem_image_of_mem _ (mem_univ (i,b)))
    exact ⟨allowed, fun h => free (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  let bad (c : C) := (univ.filter (fun v => c ∉ P v)) ∪
    (univ.filter (fun v : V => Sum.inr (v,c) ∈ F))
  let Z (i : I) := busyV ∪ (bad c₀ ∪ bad (col i))
  have badsize (c : C) : (bad c).card ≤ holes+d :=
    (card_union_le _ _).trans (Nat.add_le_add (colHoles c) (colUsed c))
  have Zsize (i : I) : (Z i).card ≤ busyV.card+2*(holes+d) := by
    apply (card_union_le _ _).trans
    have raw := (card_union_le (bad c₀) (bad (col i))).trans (Nat.add_le_add (badsize _) (badsize _))
    omega
  obtain ⟨pos,atEnds,steps,free⟩ := host_positions G
    (forbiddenOriginals G (F : Set (G.edgeSet ⊕ (V × C)))) m d k hk ends Z maxdeg baddeg
    (fun i => lt_of_le_of_lt (by gcongr; exact Zsize i) (walkSpace i))
  have hends : (fun t : I × Bool => pos (endPos k t)) = (fun t => ends t) :=
    funext (fun t => atEnds t.1 t.2)
  have mat : Matches G old (Set.range (fun t => pos (endPos k t))) := by rw [hends]; exact matching
  have clearColor (v : V) (c : C) (h : v ∉ bad c) : c ∈ P v ∧ Sum.inr (v,c) ∉ F := by
    simpa [bad] using h
  have interior (p : Positions I k) (lo : 0 < p.2.val) (hi : p.2.val < 2*k+1) :
      (c₀ ∈ P (pos p) ∧ Sum.inr (pos p,c₀) ∉ F) ∧
      (col p.1 ∈ P (pos p) ∧ Sum.inr (pos p,col p.1) ∉ F) := by
    have h := free p lo hi
    exact ⟨clearColor _ _ (fun hh => h (mem_union_right _ (mem_union_left _ hh))),
      clearColor _ _ (fun hh => h (mem_union_right _ (mem_union_right _ hh)))⟩
  have info (p : Positions I k) : c₀ ∈ P (pos p) ∧ col p.1 ∈ P (pos p) ∧ Sum.inr (pos p,c₀) ∉ F := by
    by_cases h : p.2.val = 0 ∨ p.2.val = 2*k+1
    · obtain ⟨⟨i,b⟩,rfl⟩ := (end_iff k p).mpr h
      rw [atEnds]
      exact ⟨(ep i b).1,requested i b,(ep i b).2⟩
    · have good := interior p (by omega) (by have := p.2.isLt; omega)
      exact ⟨good.1.1,good.2.1,good.1.2⟩
  have result := absorb_paths G (fun v => (P v : Set C)) k hk pos (fun i j => (steps i j).1)
    old mat c₀ col distinct (fun p => ⟨(info p).1,(info p).2.1⟩) F
    (fun i t e eq h => (steps i t).2 (eq ▸ forbidden_original G e h))
    (fun p => (info p).2.2) (fun p lo hi => (interior p lo hi).2.2)
  simpa only [hends,J] using result

end Overfull.PathAbsorber
