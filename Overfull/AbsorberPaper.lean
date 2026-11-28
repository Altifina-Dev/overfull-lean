import Overfull.PhysicalFrame
import Overfull.ReserveTriangles

/-! The uniform physical absorber of v60, Lemma 5.3, in the two original
palette geometries and on actual edge and incidence subsets. -/
namespace Overfull.AbsorberPaper
open SimpleGraph Finset PhysicalPieces PhysicalAbsorber CirculationPieces SwitchAssembly
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]

/-- Count incidences of a simple physical edge set using its distinct
neighbors, including at color vertices. -/
theorem atVertex_neighbors {W : Type*} [Fintype W] [DecidableEq W] (F : Finset (Sym2 W)) (v : W) :
    (Reserve.atVertex F v).card≤(HostTrails.forbiddenNeighbors F v).card := by
  have sub : Reserve.atVertex F v⊆(HostTrails.forbiddenNeighbors F v).image (fun x => s(v,x)) := by
    intro e he
    obtain ⟨inF,atV⟩ := mem_filter.mp he
    induction e using Sym2.inductionOn with
    | _ x y =>
      rcases Sym2.mem_iff.mp atV with h|h
      · subst x
        exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,inF⟩,rfl⟩
      · subst y
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,(Sym2.eq_swap ..) ▸ inF⟩,Sym2.eq_swap⟩
  exact (card_le_card sub).trans card_image_le

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem atVertex_of_blocked (R : Set (Resource G C)) (F : Finset (Sym2 (V ⊕ C))) (inside : ∀ e∈R, physical G e∈F)
    (z : V ⊕ C) : (Reserve.atVertex (R.toFinset.image (physical G)) z).card≤(HostTrails.forbiddenNeighbors F z).card := by
  apply LE.le.trans _ (atVertex_neighbors F z)
  apply card_le_card
  intro e he
  obtain ⟨source,atV⟩ := mem_filter.mp he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp source
  exact mem_filter.mpr ⟨inside a (Set.mem_toFinset.mp ha),atV⟩

/-- The sparse reserve premise can equally be stated as a maximum incident
edge count or a maximum number of distinct blocked neighbors. -/
theorem neighbors_atVertex {W : Type*} [Fintype W] [DecidableEq W] (F : Finset (Sym2 W)) (v : W) :
    (HostTrails.forbiddenNeighbors F v).card≤(Reserve.atVertex F v).card := by
  apply card_le_card_of_injOn (fun x => s(v,x))
  · intro w hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw).2,Sym2.mem_mk_left _ _⟩
  · intro x hx y hy eq
    rcases Sym2.eq_iff.mp eq with h|h
    · exact h.2
    · exact h.2.trans h.1

def balancedColors (s : CoreShape V) (Z : Finset (V × C)) : Prop :=
  match s with
  | .ordinary => ∀ c, Even ((Z.filter (fun z => z.2=c)).card)
  | .bipartite A _ => ∀ c, (Z.filter (fun z => z.1∈A ∧ z.2=c)).card=
      (Z.filter (fun z => z.1∉A ∧ z.2=c)).card

/-- The fixed absorber is decomposable, has sublinear physical maximum
degree, avoids the reserve, and works for every balanced resource subset. -/
def Absorbs (P : V → Finset C) (s : CoreShape V) (O : Finset G.edgeSet) (F : Finset (V × C))
    (bound : ℕ) (R : Set (Resource G C)) : Prop :=
  Disjoint R ((O.disjSum F : Finset _) : Set _) ∧
    (∀ z, (Reserve.atVertex (R.toFinset.image (physical G)) z).card≤bound) ∧
    Decomposable (triangleSupport G) (allowedTriangle G (fun v => P v)) R ∧
    ∀ Y⊆O, ∀ Z⊆F, (∀ v, (Y.filter (fun e => v∈e.val)).card=(Z.filter (fun z => z.1=v)).card) →
      balancedColors s Z → Decomposable (triangleSupport G) (allowedTriangle G (fun v => P v))
        (R∪((Y.disjSum Z : Finset _) : Set _))

theorem Absorbs.subset_augmented {P : V → Finset C} {s : CoreShape V} {O : Finset G.edgeSet}
    {F : Finset (V × C)} {bound : ℕ} {R : Set (Resource G C)} (absorb : Absorbs G P s O F bound R) :
    R ⊆ augmentedEdges G (fun v => P v) := by
  obtain ⟨_,legal,_,cover⟩ := absorb.2.2.1
  rintro (e|⟨v,c⟩) he
  · trivial
  · obtain ⟨j,⟨hj,mem⟩,_⟩ := cover _ he
    exact (show c=j.2 from mem.2).symm ▸ legal j hj v mem.1

/-- Lemma 5.3. The threshold, tolerance and one degree rate are uniform in
the graph, palette, sparse reserve, and every later balanced query. -/
theorem absorber {b α oldScale : ℝ} (hb : 0<b) (hα : 0<α) (hα' : α<1) (hOld : 0<oldScale)
    (L : ℕ) (odd : Odd L) (len : 3≤L) :
    ∃ η₀ : ℝ, 0<η₀ ∧ ∃ rate : ℕ → ℕ, Sublinear rate ∧ ∃ m₀ : ℕ, 0<m₀ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
      (P : V → Finset (Fin d)) (s : CoreShape V) (η : ℝ), 0<η → η≤η₀ →
      CompletionHypotheses b η L m₀ d G s P →
      ∀ (O : Finset G.edgeSet) (F : Finset (V × Fin d)), (∀ z∈F, z.2∈P z.1) →
      (∀ z, ((Reserve.atVertex ((O.disjSum F).image (physical G)) z).card:ℝ)≤oldScale*(s.size:ℝ)^(1-α)) →
      ∃ R, Absorbs G P s O F (rate s.size) R := by
  obtain ⟨l,hL⟩ := odd
  have lspec : L=2*l+1 := by omega
  subst L
  have hl : 1≤l := by omega
  obtain ⟨η',positive,rate,sublinear,n₀,n₀pos,build⟩ := uniform l hl (show 0<b/4 by positivity) hα hα' hOld
  let η₀ := min (η'/2) (min (1/2) (b/8))
  have epos : 0<η₀ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  let M := max n₀ ⌈4/b⌉₊
  refine ⟨η₀,epos,rate,sublinear,M,n₀pos.trans_le (le_max_left _ _),?_⟩
  intro V _ _ d G _ P s η he small hyp O F allowed sparse
  let m := s.size
  let base := O.disjSum F
  have m₀le : n₀≤m := (le_max_left _ _).trans hyp.large
  have mpos : 0<m := n₀pos.trans_le m₀le
  have room : 1≤b/4*m := by
    have card := (Nat.le_ceil (4/b)).trans (show (⌈4/b⌉₊:ℝ)≤m by exact_mod_cast (le_max_right _ _).trans hyp.large)
    linarith [(div_le_iff₀ hb).mp card]
  obtain ⟨gain,h,frame⟩ := frame G P hyp hb hl he.le (small.trans (min_le_right _ _)) mpos room
  have miss : (h:ℝ)≤η'*m := frame.h_small.trans
    (mul_le_mul_of_nonneg_right (by linarith [small.trans (min_le_left (η'/2) (min (1/2) (b/8)))]) (Nat.cast_nonneg m))
  have physicalDegree (z) : ((HostTrails.forbiddenNeighbors (base.image (physical G)) z).card:ℝ)≤oldScale*(m:ℝ)^(1-α) :=
    (show ((HostTrails.forbiddenNeighbors (base.image (physical G)) z).card:ℝ)≤((Reserve.atVertex (base.image (physical G)) z).card:ℝ)
      by exact_mod_cast neighbors_atVertex (base.image (physical G)) z).trans (sparse z)
  have also (Y : Finset G.edgeSet) (Z : Finset (V × Fin d)) (y : Y⊆O) (z : Z⊆F) :
      (↑(Y.disjSum Z) : Set (Resource G (Fin d)))⊆(↑base : Set (Resource G (Fin d))) := by
    rintro (e|a) he
    · exact inl_mem_disjSum.mpr (y (inl_mem_disjSum.mp he))
    · exact inr_mem_disjSum.mpr (z (inr_mem_disjSum.mp he))
  cases s with
  | ordinary =>
    let E := OrdinaryAbsorberInput.Arc G O F
    let U := OrdinaryLift.Vertex V (Fin d)
    let id : E ↪ Resource G (Fin d) × Bool := ⟨Subtype.val,Subtype.val_injective⟩
    have order : Fintype.card U≤4*m := by
      dsimp only [U,OrdinaryLift.Vertex]
      rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
      have := frame.d_bound
      change _≤4*Fintype.card V
      change d≤2*Fintype.card V at this
      omega
    have oldAvailable (u : U) : available univ univ univ (OrdinaryAbsorberInput.mark u) := by
      rcases u with v|v|c <;> exact mem_univ _
    obtain ⟨R,B,clear,inside,degrees,off,applyQuery⟩ := build m m₀le V (Fin d) E U G P
      (OrdinaryAbsorberInput.tail G O F) (OrdinaryAbsorberInput.head G O F) OrdinaryAbsorberInput.mark.toEmbedding
      id base univ univ gain h h order (OrdinaryAbsorberInput.loopless G O F) (OrdinaryAbsorberInput.valid G P O F allowed)
      (fun e => (mem_product.mp e.property).1) (fun e => OrdinaryAbsorberInput.project_edge G e.val)
      oldAvailable frame.den physicalDegree frame.gain_big (by simpa using frame.colors) miss frame.row frame.column frame.maxdeg frame.walks
    exact ⟨R,clear,fun z => (atVertex_of_blocked G R B inside z).trans (degrees z),off,
      fun Y y Z z rows colors => applyQuery _ (also Y Z y z) (OrdinaryAbsorberInput.query G O F Y Z y z rows colors)⟩
  | bipartite A B =>
    obtain ⟨dis,cover,edges⟩ := hyp.shape
    have partition (v) : v∈A ∨ v∈B := mem_union.mp (cover.symm ▸ mem_univ v)
    have cross (x y) (xy : G.Adj x y) : (x∈A ∧ y∉A) ∨ (y∈A ∧ x∉A) :=
      (edges _ _ xy).elim (fun h => Or.inl ⟨h.1,fun h' => disjoint_left.mp dis h' h.2⟩)
        (fun h => Or.inr ⟨h.2,fun h' => disjoint_left.mp dis h' h.1⟩)
    let E := BipartiteAbsorberInput.Arc G O F
    let U := V ⊕ Fin d
    let id : E ↪ Resource G (Fin d) × Bool := ⟨fun e => (e.val,false),fun _ _ h => Subtype.ext (congrArg Prod.fst h)⟩
    let oldMark : U ↪ Mark V (Fin d) := ⟨BipartiteAbsorberInput.mark A,BipartiteAbsorberInput.mark_injective A⟩
    have oldAvailable (u : U) : available A B univ (oldMark u) := by
      rcases u with v|c
      · by_cases h : v∈A
        · simp [oldMark,BipartiteAbsorberInput.mark,h,available]
        · simpa [oldMark,BipartiteAbsorberInput.mark,h,available] using (partition v).resolve_left h
      · exact mem_univ _
    have order : Fintype.card U≤4*m := by
      dsimp only [U]
      rw [Fintype.card_sum,Fintype.card_fin]
      have v := frame.order
      have d := frame.d_bound
      omega
    obtain ⟨R,B',clear,inside,degrees,off,applyQuery⟩ := build m m₀le V (Fin d) E U G P
      (BipartiteAbsorberInput.tail G A cross O F) (BipartiteAbsorberInput.head G A cross O F) oldMark
      id base A B gain h h order (BipartiteAbsorberInput.loopless G A cross O F) (BipartiteAbsorberInput.valid G P A cross O F allowed)
      (fun e => e.property) (BipartiteAbsorberInput.project_edge G A cross O F)
      oldAvailable frame.den physicalDegree frame.gain_big (by simpa using frame.colors) miss frame.row frame.column frame.maxdeg frame.walks
    exact ⟨R,clear,fun z => (atVertex_of_blocked G R B' inside z).trans (degrees z),off,
      fun Y y Z z rows colors => applyQuery _ (also Y Z y z) (BipartiteAbsorberInput.query G A cross O F Y Z y z rows colors)⟩

end Overfull.AbsorberPaper
