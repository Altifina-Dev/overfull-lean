import Overfull.V69PaletteAbsorberGeneric

/-! The absorber with the explicit degree bound, Lemma 5.4 of v69.
The original edges and color incidences are individually named resources
of the augmented simple host. -/

namespace Overfull.V69.Palette.Absorber
open SimpleGraph Finset Circulation PhysicalPieces SwitchAssembly CirculationPieces
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
variable (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Finset (Fin d))

def nonemptyParts (s : CoreShape V) : Prop := match s with
  | .ordinary => True
  | .bipartite A B => A.Nonempty ∧ B.Nonempty

noncomputable def degreeAt (S : Set (Resource G (Fin d))) (z : V ⊕ Fin d) : ℕ :=
  (Reserve.atVertex (S.toFinset.image (physical G)) z).card

def Result (s : CoreShape V) (O : Finset G.edgeSet) (F : Finset (V × Fin d)) (B : ℝ) : Prop :=
  ∃ R : Set (Resource G (Fin d)), R ⊆ augmentedEdges G (fun v => (P v : Set (Fin d))) ∧
    AbsorberPaper.Absorbs G P s O F ⌊B⌋₊ R ∧ ∀ z,
    (degreeAt G (↑(O.disjSum F) ∪ R) z : ℝ) ≤ B

private theorem from_blocked (s : CoreShape V) (O : Finset G.edgeSet) (F : Finset (V × Fin d))
    {B : ℝ} (R : Set (Resource G (Fin d))) (blocked : Finset (Sym2 (V ⊕ Fin d)))
    (off : Disjoint R ((O.disjSum F : Finset (Resource G (Fin d))) : Set (Resource G (Fin d))))
    (cover : ∀ a ∈ ((O.disjSum F : Finset (Resource G (Fin d))) : Set (Resource G (Fin d))) ∪ R, physical G a ∈ blocked)
    (degree : ∀ z, ((HostTrails.forbiddenNeighbors blocked z).card:ℝ) ≤ B)
    (base : Decomposable (triangleSupport G) (allowedTriangle G (fun v => (P v : Set (Fin d)))) R)
    (works : ∀ Y⊆O, ∀ Z⊆F, (∀ v, (Y.filter (fun e => v∈e.val)).card=(Z.filter (fun z => z.1=v)).card) →
      AbsorberPaper.balancedColors s Z → Decomposable (triangleSupport G) (allowedTriangle G (fun v => (P v : Set (Fin d))))
        (R∪((Y.disjSum Z : Finset (Resource G (Fin d))) : Set (Resource G (Fin d))))) : Result G P s O F B := by
  have H : AbsorberPaper.Absorbs G P s O F ⌊B⌋₊ R :=
    ⟨off,fun z => (AbsorberPaper.atVertex_of_blocked G R blocked (fun e he => cover e (Or.inr he)) z).trans
      (Nat.le_floor (degree z)),base,works⟩
  refine ⟨R,AbsorberPaper.Absorbs.subset_augmented G H,H,fun z => ?_⟩
  apply le_trans _ (degree z)
  apply Nat.cast_le.mpr
  exact AbsorberPaper.atVertex_of_blocked G _ blocked cover z

private theorem emptyResult (s : CoreShape V) (B : ℝ) (nonneg : 0≤B) :
    Result G P s ∅ ∅ B := by
  have decomp : Decomposable (triangleSupport G) (allowedTriangle G (fun v => (P v : Set (Fin d)))) ∅ :=
    ⟨fun _ => False,fun _ h => h.elim,fun _ h => h.elim,fun _ h => h.elim⟩
  apply from_blocked G P s ∅ ∅ ∅ ∅
  · simp
  · simp
  · intro z; simpa [HostTrails.forbiddenNeighbors] using nonneg
  · exact decomp
  · intro Y y Z z _ _
    have a := eq_empty_iff_forall_notMem.mpr (fun x hx => notMem_empty x (y hx))
    have c := eq_empty_iff_forall_notMem.mpr (fun x hx => notMem_empty x (z hx))
    simpa [a,c] using decomp

/-- All input parameters and the maximum degree of the union with the
original remainder are those of Lemma 5.4. Any constant satisfying the
directed circulation lemma can be used. -/
theorem absorber_of_circulation (β : ℕ) (cir : HasCirculation β) {b η : ℝ} (bp : 0<b) {L : ℕ}
    (odd : Odd L) (len : 3≤L) (s : CoreShape V) (parts : nonemptyParts s)
    (eta : 0<η) (etaCap : η≤min (1/2) (b/(100*L)))
    (large : gamma b L≤s.size) (hyp : CompletionHypotheses b η L 0 d G s P)
    (O : Finset G.edgeSet) (F : Finset (V × Fin d)) (support : ∀ a∈F, a.2∈P a.1)
    (small : gamma b L^2*kappa β (maxDegree G (O.disjSum F)) (O.disjSum F).card ≤ s.size) :
    Result G P s O F (2*gamma b L*kappa β (maxDegree G (O.disjSum F)) (O.disjSum F).card) := by
  classical
  by_cases empty : (O.disjSum F).card=0
  · have H := card_eq_zero.mp empty
    have of : O=∅ := eq_empty_iff_forall_notMem.mpr (fun e he => by
      have hit : Sum.inl e ∈ O.disjSum F := inl_mem_disjSum.mpr he
      rw [H] at hit; exact notMem_empty _ hit)
    have ff : F=∅ := eq_empty_iff_forall_notMem.mpr (fun e he => by
      have hit : Sum.inr e ∈ O.disjSum F := inr_mem_disjSum.mpr he
      rw [H] at hit; exact notMem_empty _ hit)
    subst O; subst F
    apply emptyResult
    dsimp [gamma,kappa]; positivity
  obtain ⟨l,eq⟩ := odd
  have Ldef : L=2*l+1 := by omega
  subst L
  let m := s.size
  let X := O.disjSum F
  have hl : 1≤l := by omega
  have LN : (3:ℝ) ≤ 2*(l:ℝ)+1 := by exact_mod_cast len
  have gain : 1≤b/4*(m:ℝ) := by
    have H := mul_le_mul_of_nonneg_right large bp.le
    have eq : gamma b (2*l+1)*b = 100000*(2*(l:ℝ)+1)^3 := by
      dsimp [gamma]; push_cast; field_simp
    rw [eq] at H
    have cube : 1≤(2*(l:ℝ)+1)^3 := one_le_pow₀ (by linarith)
    change 1≤b/4*(s.size:ℝ)
    nlinarith
  have mp : 0<m := by by_contra! h; have z := Nat.eq_zero_of_le_zero h; norm_num [z] at gain
  have eta' := etaCap.trans (min_le_right _ _)
  have etaBound : η≤b/(100*(2*(l:ℝ)+1)) := by simpa using eta'
  have eta8 : η≤b/8 := by
    have e := (le_div_iff₀ (show 0<100*(2*(l:ℝ)+1) by positivity)).mp etaBound
    nlinarith [mul_nonneg eta.le (Nat.cast_nonneg l (α := ℝ))]
  obtain ⟨g,h,frame⟩ := PhysicalAbsorber.frame G P hyp bp hl eta.le
    (le_min (etaCap.trans (min_le_left _ _)) eta8) mp gain
  have admissible : ∃ a v, s.admissible a v := by
    cases s with
    | ordinary =>
      obtain ⟨a,_⟩ := card_pos.mp (by simpa [m,CoreShape.size] using mp : 0<(univ : Finset V).card)
      exact ⟨a,a,trivial⟩
    | bipartite A B =>
      obtain ⟨⟨a,ha⟩,⟨v,hv⟩⟩ := parts
      exact ⟨a,v,ha,hv⟩
  obtain ⟨a,v,ad⟩ := admissible
  have low := hyp.walks a v ad
  simp only [Nat.add_sub_cancel] at low
  have high := walkCount_le_pow G m frame.maxdeg (2*l) a v
  have bcap : b≤1 := by
    apply le_of_mul_le_mul_right (a := (m:ℝ)^(2*l)) _ (by positivity)
    rw [one_mul]; exact low.trans (by exact_mod_cast high)
  have sub (Y : Finset G.edgeSet) (Z : Finset (V × Fin d)) (y : Y⊆O) (z : Z⊆F) :
      ((Y.disjSum Z : Finset (Resource G (Fin d))) : Set (Resource G (Fin d)))⊆(X : Set (Resource G (Fin d))) := by
    rintro (e|e) he
    · exact inl_mem_disjSum.mpr (y (inl_mem_disjSum.mp he))
    · exact inr_mem_disjSum.mpr (z (inr_mem_disjSum.mp he))
  have pos : 0<X.card := Nat.pos_of_ne_zero empty
  cases s with
  | ordinary =>
    let E := OrdinaryAbsorberInput.Arc G O F
    let U := OrdinaryLift.Vertex V (Fin d)
    let id : E ↪ Resource G (Fin d) × Bool := ⟨Subtype.val,Subtype.val_injective⟩
    have order : Fintype.card U ≤ 4*m := by
      dsimp only [U,OrdinaryLift.Vertex]; rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
      have h := frame.d_bound
      change d≤2*Fintype.card V at h
      change _≤4*Fintype.card V
      omega
    have av (u : U) : available univ univ univ (OrdinaryAbsorberInput.mark u) := by
      rcases u with u|u|c <;> exact mem_univ _
    obtain ⟨R,B,off,inside,deg,base,works⟩ := from_lift G P β cir X pos
      (OrdinaryAbsorberInput.tail G O F) (OrdinaryAbsorberInput.head G O F)
      (OrdinaryAbsorberInput.loopless G O F) OrdinaryAbsorberInput.mark.toEmbedding id
      (fun e => (mem_product.mp e.property).1) (fun e => OrdinaryAbsorberInput.project_edge G e.val)
      (OrdinaryAbsorberInput.valid G P O F support) univ univ av hl bp bcap etaBound small order
      frame.gain_big (by simpa using frame.colors) frame.h_small frame.den frame.row frame.column frame.maxdeg mp frame.walks
    exact from_blocked G P _ O F R B off inside deg base (fun Y y Z z rows colors =>
      works _ (sub Y Z y z) (OrdinaryAbsorberInput.query G O F Y Z y z rows colors))
  | bipartite A B =>
    obtain ⟨dis,cover,edges⟩ := hyp.shape
    have partition (v) : v∈A ∨ v∈B := mem_union.mp (cover.symm ▸ mem_univ v)
    have cross (x y) (xy : G.Adj x y) : (x∈A ∧ y∉A) ∨ (y∈A ∧ x∉A) :=
      (edges _ _ xy).elim (fun h => Or.inl ⟨h.1,fun v => disjoint_left.mp dis v h.2⟩)
        (fun h => Or.inr ⟨h.2,fun v => disjoint_left.mp dis v h.1⟩)
    let E := BipartiteAbsorberInput.Arc G O F
    let id : E ↪ Resource G (Fin d) × Bool := ⟨fun e => (e.val,false),fun _ _ h => Subtype.ext (congrArg Prod.fst h)⟩
    let mark : V ⊕ Fin d ↪ Mark V (Fin d) := ⟨BipartiteAbsorberInput.mark A,BipartiteAbsorberInput.mark_injective A⟩
    have order : Fintype.card (V ⊕ Fin d) ≤ 4*m := by
      rw [Fintype.card_sum,Fintype.card_fin]; have a := frame.order; have b := frame.d_bound
      change _ ≤ 4*(CoreShape.bipartite A B).size; omega
    have av (u : V ⊕ Fin d) : available A B univ (mark u) := by
      rcases u with u|c
      · by_cases s : u∈A
        · simp [mark,BipartiteAbsorberInput.mark,s,available]
        · simpa [mark,BipartiteAbsorberInput.mark,s,available] using (partition u).resolve_left s
      · exact mem_univ _
    obtain ⟨R,B',off,inside,deg,base,works⟩ := from_lift G P β cir X pos
      (BipartiteAbsorberInput.tail G A cross O F) (BipartiteAbsorberInput.head G A cross O F)
      (BipartiteAbsorberInput.loopless G A cross O F) mark id (fun e => e.property)
      (fun e => BipartiteAbsorberInput.project_edge G A cross O F e)
      (BipartiteAbsorberInput.valid G P A cross O F support) A B av hl bp bcap etaBound small order
      frame.gain_big (by simpa using frame.colors) frame.h_small frame.den frame.row frame.column frame.maxdeg mp frame.walks
    exact from_blocked G P _ O F R B' off inside deg base (fun Y y Z z rows colors =>
      works _ (sub Y Z y z) (BipartiteAbsorberInput.query G A cross O F Y Z y z rows colors))

/-- The circulation lemma supplies an absolute constant for which the
absorber exists in both palette geometries. -/
theorem absorber : ∃ β : ℕ, 0<β ∧ HasCirculation β ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
      (P : V → Finset (Fin d)) {b η : ℝ}, 0<b → ∀ {L : ℕ}, Odd L → 3≤L →
      ∀ s : CoreShape V, nonemptyParts s → 0<η → η≤min (1/2) (b/(100*L)) → gamma b L≤s.size →
      CompletionHypotheses b η L 0 d G s P → ∀ (O : Finset G.edgeSet) (F : Finset (V × Fin d)),
      (∀ a∈F, a.2∈P a.1) → gamma b L^2*kappa β (maxDegree G (O.disjSum F)) (O.disjSum F).card ≤ s.size →
      Result G P s O F (2*gamma b L*kappa β (maxDegree G (O.disjSum F)) (O.disjSum F).card) := by
  obtain ⟨β,pos,cir⟩ := circulation
  exact ⟨β,pos,cir,fun G _ P _ _ hb => absorber_of_circulation G P β cir hb⟩

end Overfull.V69.Palette.Absorber
