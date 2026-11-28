import Overfull.PartitionWalks
import Mathlib.Data.Fintype.EquivFin

/-! Projecting sheet-exchange orbits of surviving cells to the original graph. -/

namespace Overfull.Partition

open DoubleCover Expansion Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

private def swapCell (W : Finset (V × Bool)) : Finset (V × Bool) := W.map sheetFlip.toEmbedding

omit [Fintype V] [DecidableEq V] in
private theorem flip_twice (z : V × Bool) : sheetFlip (sheetFlip z) = z := sheetFlip.left_inv z

omit [Fintype V] [DecidableEq V] in
private theorem mem_swap (W : Finset (V × Bool)) (z : V × Bool) :
    z ∈ swapCell W ↔ sheetFlip z ∈ W := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_map.mp h
    change sheetFlip (sheetFlip y) ∈ W
    simpa only [flip_twice] using hy
  · intro h
    exact mem_map.mpr ⟨sheetFlip z,h,sheetFlip.left_inv z⟩

omit [Fintype V] [DecidableEq V] in
private theorem swap_swap (W : Finset (V × Bool)) : swapCell (swapCell W) = W := by
  ext z
  rw [mem_swap, mem_swap, flip_twice]

omit [Fintype V] [DecidableEq V] in
private theorem swap_preimage (W : Finset (V × Bool)) :
    flip ⁻¹' (W : Set (V × Bool)) = ↑(swapCell W) := by
  ext z
  exact (mem_swap W z).symm

def baseSide (W : Finset (V × Bool)) (b : Bool) : Finset V := univ.filter fun v => (v,b) ∈ W

private theorem baseSide_mem (W : Finset (V × Bool)) (b : Bool) (v : V) :
    v ∈ baseSide W b ↔ (v,b) ∈ W := by simp [baseSide]

private theorem side_swap (W : Finset (V × Bool)) :
    baseSide (swapCell W) false = baseSide W true := by
  ext v
  rw [baseSide_mem, baseSide_mem, mem_swap]
  rfl

omit [Fintype V] [DecidableEq V] in
private theorem degree_inside (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset (V × Bool)) (v : W) :
    ((cover G).induce (↑W : Set (V × Bool))).degree v = into (cover G) W v.val := by
  let J := (cover G).induce (↑W : Set (V × Bool))
  rw [← J.card_neighborFinset_eq_degree]
  apply card_bij (fun x _ => x.val)
  · intro x hx
    exact mem_filter.mpr ⟨x.property,(J.mem_neighborFinset v x).mp hx⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro y hy
    obtain ⟨hw,ha⟩ := mem_filter.mp hy
    exact ⟨⟨y,hw⟩,(J.mem_neighborFinset _ _).mpr ha,rfl⟩

private theorem degree_iso {A B : Type*} [Fintype A] [Fintype B]
    (J : SimpleGraph A) (H : SimpleGraph B) [DecidableRel J.Adj] [DecidableRel H.Adj]
    (e : J ≃g H) (x : A) : J.degree x = H.degree (e x) := by
  simpa only [SimpleGraph.card_neighborSet_eq_degree] using Fintype.card_congr (e.mapNeighborSet x)

open scoped Classical in
omit [DecidableEq V] in
private theorem fixed_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset (V × Bool)) (fixed : flip ⁻¹' (W : Set (V × Bool)) = W)
    {k : ℝ} (bound : ∀ v ∈ W, k ≤ (into (cover G) W v : ℝ))
    (v : shore (↑W : Set (V × Bool)) false) : k ≤ ((G.induce (shore (↑W : Set (V × Bool)) false)).degree v : ℝ) := by
  let A : Set (V × Bool) := W
  let J := (cover G).induce A
  let H := G.induce (shore A false)
  let e := fixedCellIso G A fixed
  let x := e.symm (v,false)
  have transfer := degree_iso J (cover H) e x
  rw [show e x = (v,false) from e.apply_symm_apply _,sheet_degree] at transfer
  have low := bound x.val x.property
  rw [← degree_inside G W x] at low
  exact low.trans_eq (congrArg Nat.cast transfer)

open scoped Classical in
private theorem exchanged_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset (V × Bool)) (apart : Disjoint (W : Set (V × Bool)) (flip ⁻¹' W))
    {k : ℝ} (bound : ∀ v ∈ W, k ≤ (into (cover G) W v : ℝ))
    (v : (shore (↑W : Set (V × Bool)) false ∪ shore (↑W : Set (V × Bool)) true : Set V)) :
    k ≤ ((crossingGraph G (shore (↑W : Set (V × Bool)) false) (shore (↑W : Set (V × Bool)) true)).degree v : ℝ) := by
  let A : Set (V × Bool) := W
  let J := (cover G).induce A
  let H := crossingGraph G (shore A false) (shore A true)
  let e := exchangedCellIso G A apart
  let x := e.symm v
  have transfer := degree_iso J H e x
  rw [show e x = v from e.apply_symm_apply _] at transfer
  have low := bound x.val x.property
  rw [← degree_inside G W x] at low
  exact low.trans_eq (congrArg Nat.cast transfer)

private theorem shore_size (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset (V × Bool)) (live : W.Nonempty) {m k : ℝ} (hm : 0 < m) (hk : m/6 < k)
    (bound : ∀ v ∈ W, k ≤ (into (cover G) W v : ℝ)) :
    m/6 < ((baseSide W false).card : ℝ) := by
  obtain ⟨⟨v,b⟩,hv⟩ := live
  have top : ∃ y, (y,true) ∈ W := by
    cases b with
    | true => exact ⟨v,hv⟩
    | false =>
      have positive := bound (v,false) hv
      have n : 0 < into (cover G) W (v,false) := by exact_mod_cast (by linarith : (0:ℝ) < into (cover G) W (v,false))
      obtain ⟨⟨y,c⟩,hy⟩ := card_pos.mp n
      obtain ⟨inW,adj⟩ := mem_filter.mp hy
      cases c with
      | false => exact (adj.2 rfl).elim
      | true => exact ⟨y,inW⟩
  obtain ⟨y,hy⟩ := top
  let N := W.filter ((cover G).Adj (y,true))
  have bottom (w : V × Bool) (hw : w ∈ N) : w.2 = false := by
    have ne : true ≠ w.2 := (mem_filter.mp hw).2.2
    exact Bool.eq_false_iff.mpr (Ne.symm ne)
  have maps : Set.MapsTo Prod.fst (N : Set (V × Bool)) (baseSide W false : Set V) := by
    intro w hw
    apply (baseSide_mem W false _).mpr
    rw [← bottom w hw]
    exact (mem_filter.mp hw).1
  have inj : Set.InjOn (Prod.fst : V × Bool → V) (N : Set (V × Bool)) := by
    intro z hz w hw h
    exact Prod.ext h ((bottom _ hz).trans (bottom _ hw).symm)
  have cards := card_le_card_of_injOn Prod.fst maps inj
  exact hk.trans_le ((bound _ hy).trans (by exact_mod_cast cards))

private theorem orbit_representatives {K : Type*} [Fintype K] [DecidableEq K]
    (S : Finset K) (f : K → K) (inv : Function.Involutive f) (closed : ∀ x ∈ S, f x ∈ S) :
    ∃ O B : Finset K, O.card+2*B.card=S.card ∧ Disjoint O B ∧
      (∀ x, x ∈ O ↔ x ∈ S ∧ f x = x) ∧
      (∀ x ∈ B, x ∈ S ∧ f x ≠ x ∧ f x ∉ B) ∧
      (∀ x ∈ S, x ∈ O ∨ x ∈ B ∨ f x ∈ B) ∧
      ∀ x ∈ O ∪ B, f x ∈ O ∪ B → f x = x := by
  classical
  let key := Fintype.equivFin K
  let O := S.filter fun x => f x = x
  let B := S.filter fun x => key x < key (f x)
  let C := B.image f
  have ord (x : K) : x ∈ O ↔ x ∈ S ∧ f x=x := mem_filter
  have bip (x : K) (hx : x ∈ B) : x ∈ S ∧ f x ≠ x ∧ f x ∉ B := by
    obtain ⟨hs,lt⟩ := mem_filter.mp hx
    refine ⟨hs, fun eq => (lt_irrefl _) (eq ▸ lt), ?_⟩
    intro h
    have back := (mem_filter.mp h).2
    change key (f x) < key (f (f x)) at back
    rw [inv] at back
    exact lt.asymm back
  have cover (x : K) (hx : x ∈ S) : x ∈ O ∨ x ∈ B ∨ f x ∈ B := by
    rcases lt_trichotomy (key x) (key (f x)) with h|h|h
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨hx,h⟩))
    · exact Or.inl ((ord _).mpr ⟨hx,(key.injective h).symm⟩)
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨closed _ hx,by rwa [inv]⟩))
  have uniq (x : K) (hx : x ∈ O ∪ B) (hx' : f x ∈ O ∪ B) : f x = x := by
    rcases mem_union.mp hx with h|h
    · exact ((ord _).mp h).2
    rcases mem_union.mp hx' with h'|h'
    · exact (((ord _).mp h').2.symm.trans (inv x))
    · exact ((bip x h).2.2 h').elim
  have dis : Disjoint O B := disjoint_left.mpr fun x ho hb => (bip x hb).2.1 ((ord x).mp ho).2
  have disC : Disjoint (O ∪ B) C := by
    apply disjoint_left.mpr
    intro x h hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (bip y hy).2.1 (uniq y (mem_union_right _ hy) h)
  have all : (O ∪ B) ∪ C = S := by
    ext x
    constructor
    · intro h
      rcases mem_union.mp h with h|h
      · rcases mem_union.mp h with h|h
        · exact ((ord _).mp h).1
        · exact (bip _ h).1
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
        exact closed _ (bip _ hy).1
    · intro hx
      rcases cover x hx with h|h|h
      · exact mem_union_left _ (mem_union_left _ h)
      · exact mem_union_left _ (mem_union_right _ h)
      · exact mem_union_right _ (mem_image.mpr ⟨f x,h,inv x⟩)
  have sz := congrArg Finset.card all
  rw [card_union_of_disjoint disC,card_union_of_disjoint dis,show C.card=B.card from card_image_of_injective _ inv.injective] at sz
  exact ⟨O,B,by omega,dis,ord,bip,cover,uniq⟩

/-- The vertices of an ordinary projected cell or of the union of the two
shores of a bipartite representative. -/
def InPart (O B : Finset (Finset (V × Bool))) (v : V) (W : Finset (V × Bool)) : Prop :=
  (W ∈ O ∧ (v,false) ∈ W) ∨ (W ∈ B ∧ ((v,false) ∈ W ∨ (v,true) ∈ W))

open scoped Classical in
/-- A base-graph partition. Its two index sets have cardinalities q and ℓ.
The induced and crossing graphs in its fields are precisely the specified
components of the manuscript. -/
structure BasePartition (G : SimpleGraph V) [DecidableRel G.Adj] (m h b : ℝ) (L : ℕ) where
  exceptional : Finset V
  ordinary : Finset (Finset (V × Bool))
  bipartite : Finset (Finset (V × Bool))
  separate : Disjoint ordinary bipartite
  exceptional_size : (exceptional.card : ℝ) ≤ h
  part_count : 1 ≤ ordinary.card + 2*bipartite.card ∧ ordinary.card + 2*bipartite.card ≤ 5
  outside : ∀ v ∈ exceptional, ∀ W, ¬ InPart ordinary bipartite v W
  partition : ∀ v ∉ exceptional, ∃! W, InPart ordinary bipartite v W
  ordinary_size : ∀ W ∈ ordinary, m/6 < ((baseSide W false).card : ℝ)
  bipartite_size : ∀ W ∈ bipartite, ∀ a, m/6 < ((baseSide W a).card : ℝ)
  shores_disjoint : ∀ W ∈ bipartite, Disjoint (shore (↑W : Set (V × Bool)) false) (shore (↑W : Set (V × Bool)) true)
  ordinary_degree : ∀ W ∈ ordinary, ∀ v, (G.maxDegree : ℝ)-h ≤
      ((G.induce (shore (↑W : Set (V × Bool)) false)).degree v : ℝ)
  bipartite_degree : ∀ W ∈ bipartite, ∀ v, (G.maxDegree : ℝ)-h ≤
      ((crossingGraph G (shore (↑W : Set (V × Bool)) false) (shore (↑W : Set (V × Bool)) true)).degree v : ℝ)
  ordinary_many : ∀ W ∈ ordinary, ∀ u v, b*m^(L-1) ≤
      (((G.induce (shore (↑W : Set (V × Bool)) false)).finsetWalkLength L u v).card : ℝ)
  bipartite_many : ∀ W ∈ bipartite, ∀ (u : shore (↑W : Set (V × Bool)) false)
      (v : shore (↑W : Set (V × Bool)) true), b*m^(L-1) ≤
      (((crossingGraph G (shore (↑W : Set (V × Bool)) false) (shore (↑W : Set (V × Bool)) true)).finsetWalkLength
        L ⟨u.val,Or.inl u.property⟩ ⟨v.val,Or.inr v.property⟩).card : ℝ)

open scoped Classical in
private theorem project_cells (G : SimpleGraph V) [DecidableRel G.Adj] {m h t : ℝ}
    (size : (Fintype.card V : ℝ) = m) (hm : 0 < m) (hh : 0 < h) (small : h < m)
    (mindeg : m/6 < (G.maxDegree : ℝ)-h) {I : Type} [DecidableEq I]
    (c : V × Bool → I) (D : Finset (V × Bool)) (stable : Refinement.Stable c sheetFlip)
    (del : (D.card : ℝ) ≤ h/2) (invariant : ∀ v, sheetFlip v ∈ D ↔ v ∈ D)
    (deg : ∀ v ∉ D, (G.maxDegree : ℝ)-h ≤ (into (cover G) (fiber c (c v) \ D) v : ℝ))
    (walks : ∀ i, CellWalkBounds G (fiber c i \ D) m t) :
    Nonempty (BasePartition G m h (scaleCoefficient t) (scaleLength t)) := by
  classical
  let cell (z : V × Bool) := fiber c (c z) \ D
  let S := (univ \ D).image cell
  let U := baseSide D false
  have memcell (z x : V × Bool) : x ∈ cell z ↔ c x = c z ∧ x ∉ D := by simp [cell,fiber]
  have active (W : Finset (V × Bool)) : W ∈ S ↔ ∃ z ∉ D, cell z = W := by simp [S]
  have own (W : Finset (V × Bool)) (hw : W ∈ S) (x : V × Bool) (hx : x ∈ W) :
      cell x = W ∧ x ∉ D := by
    obtain ⟨z,_,rfl⟩ := (active _).mp hw
    obtain ⟨eq,hn⟩ := (memcell z x).mp hx
    exact ⟨by simp only [cell,eq],hn⟩
  have sw (z : V × Bool) : swapCell (cell z) = cell (sheetFlip z) := by
    ext y
    rw [mem_swap,memcell,memcell,invariant]
    have e := stable (sheetFlip y) z
    rw [flip_twice] at e
    tauto
  have closed (W : Finset (V × Bool)) (hw : W ∈ S) : swapCell W ∈ S := by
    obtain ⟨z,hz,rfl⟩ := (active _).mp hw
    exact (active _).mpr ⟨sheetFlip z, fun hd => hz ((invariant _).mp hd),(sw z).symm⟩
  have bounds (W : Finset (V × Bool)) (hw : W ∈ S) (v : V × Bool) (hv : v ∈ W) :
      (G.maxDegree : ℝ)-h ≤ (into (cover G) W v : ℝ) := by
    obtain ⟨eq,hn⟩ := own W hw v hv
    exact eq ▸ deg v hn
  have rich (W : Finset (V × Bool)) (hw : W ∈ S) : CellWalkBounds G W m t := by
    obtain ⟨z,_,rfl⟩ := (active _).mp hw
    exact walks _
  have big (W : Finset (V × Bool)) (hw : W ∈ S) : m/6 < ((baseSide W false).card : ℝ) := by
    apply shore_size G W _ hm mindeg (bounds W hw)
    obtain ⟨z,hz,rfl⟩ := (active _).mp hw
    exact ⟨z,(memcell z z).mpr ⟨rfl,hz⟩⟩
  have disjoint : (↑S : Set (Finset (V × Bool))).PairwiseDisjoint (fun W => baseSide W false) := by
    intro A hA B hB ne
    apply disjoint_left.mpr
    intro v ha hb
    exact ne ((own A hA _ ((baseSide_mem _ _ _).mp ha)).1.symm.trans
      (own B hB _ ((baseSide_mem _ _ _).mp hb)).1)
  have usz : (U.card : ℝ) ≤ h := by
    have card : U.card ≤ D.card := card_le_card_of_injOn (fun x : V => (x,false))
      (fun v hv => (baseSide_mem _ _ _).mp hv) (fun _ _ _ _ e => congrArg Prod.fst e)
    have upper : (U.card : ℝ) ≤ D.card := by exact_mod_cast card
    linarith
  have live : S.Nonempty := by
    have sub : ¬univ ⊆ U := by
      intro hsub
      have le : (Fintype.card V : ℝ) ≤ U.card := by exact_mod_cast (by simpa using card_le_card hsub : Fintype.card V ≤ U.card)
      linarith
    obtain ⟨v,_,hv⟩ := not_subset.mp sub
    exact ⟨cell (v,false),(active _).mpr ⟨(v,false),fun hx => hv ((baseSide_mem _ _ _).mpr hx),rfl⟩⟩
  have cap : S.card ≤ 5 := by
    have space : (∑ W ∈ S, (baseSide W false).card) ≤ Fintype.card V := by
      rw [← card_biUnion disjoint]
      exact card_le_univ _
    have space' : (∑ W ∈ S, ((baseSide W false).card : ℝ)) ≤ m := by rw [← size]; exact_mod_cast space
    have lb := sum_lt_sum_of_nonempty live big
    simp only [sum_const, nsmul_eq_mul] at lb
    by_contra! bad
    have high : (6 : ℝ) ≤ S.card := by exact_mod_cast (by omega : 6 ≤ S.card)
    nlinarith [mul_le_mul_of_nonneg_right high hm.le]
  obtain ⟨O,B,nrep,separate,ord,bip,rep,unique⟩ := orbit_representatives S swapCell swap_swap closed
  have fixed (W : Finset (V × Bool)) (ho : W ∈ O) : flip ⁻¹' (W : Set (V × Bool)) = W := by
    rw [swap_preimage,((ord W).mp ho).2]
  have apart (W : Finset (V × Bool)) (hb : W ∈ B) : Disjoint (W : Set (V × Bool)) (flip ⁻¹' W) := by
    rw [swap_preimage]
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h := (bip _ hb).1
    exact (bip _ hb).2.1 ((own _ (closed _ h) x hy).1.symm.trans (own _ h x hx).1)
  have located (v : V) (W : Finset (V × Bool)) (belongs : InPart O B v W) :
      v ∉ U ∧ W ∈ O ∪ B ∧ (cell (v,false) = W ∨ cell (v,false) = swapCell W) := by
    rcases belongs with ⟨ho,hv⟩|⟨hb,hv|hv⟩
    · obtain ⟨eq,hn⟩ := own W ((ord W).mp ho).1 _ hv
      exact ⟨fun h => hn ((baseSide_mem _ _ _).mp h),mem_union_left _ ho,Or.inl eq⟩
    · obtain ⟨eq,hn⟩ := own W (bip _ hb).1 _ hv
      exact ⟨fun h => hn ((baseSide_mem _ _ _).mp h),mem_union_right _ hb,Or.inl eq⟩
    · have hz : (v,false) ∈ swapCell W := (mem_swap _ _).mpr hv
      obtain ⟨eq,hn⟩ := own _ (closed W (bip _ hb).1) _ hz
      exact ⟨fun h => hn ((baseSide_mem _ _ _).mp h),mem_union_right _ hb,Or.inr eq⟩
  refine ⟨⟨U,O,B,separate,usz,by rw [nrep]; exact ⟨card_pos.mpr live,cap⟩,
    fun v hv W hW => (located v W hW).1 hv,?_,
    fun W hW => big W ((ord W).mp hW).1,?_,
    fun W hW => exchanged_shores_disjoint (apart W hW),
    fun W hW => fixed_degree G W (fixed W hW) (bounds W ((ord W).mp hW).1),
    fun W hW => exchanged_degree G W (apart W hW) (bounds W (bip W hW).1),
    fun W hW => ordinary_walks G W (fixed W hW) (rich W ((ord W).mp hW).1),
    fun W hW => bipartite_walks G W (apart W hW) (rich W (bip W hW).1)⟩⟩
  · intro v hv
    let W := cell (v,false)
    have hn : (v,false) ∉ D := fun hd => hv ((baseSide_mem _ _ _).mpr hd)
    have hw : W ∈ S := (active _).mpr ⟨(v,false),hn,rfl⟩
    have bottom : (v,false) ∈ W := (memcell _ _).mpr ⟨rfl,hn⟩
    have some : ∃ X, InPart O B v X := by
      rcases rep W hw with ho|hb|hs
      · exact ⟨W,Or.inl ⟨ho,bottom⟩⟩
      · exact ⟨W,Or.inr ⟨hb,Or.inl bottom⟩⟩
      · exact ⟨swapCell W,Or.inr ⟨hs,Or.inr ((mem_swap _ _).mpr bottom)⟩⟩
    obtain ⟨X,hX⟩ := some
    refine ⟨X,hX,?_⟩
    intro Y hY
    obtain ⟨_,xrep,hx⟩ := located v X hX
    obtain ⟨_,yrep,hy⟩ := located v Y hY
    rcases hx with ex|ex <;> rcases hy with ey|ey
    · exact ey.symm.trans ex
    · have eq := ey.symm.trans ex
      exact (unique Y yrep (eq.symm ▸ xrep)).symm.trans eq
    · have eq := ex.symm.trans ey
      exact eq.symm.trans (unique X xrep (eq.symm ▸ yrep))
    · exact (Function.Involutive.injective swap_swap) (ey.symm.trans ex)
  · intro W hw a
    cases a with
    | false => exact big W (bip W hw).1
    | true => rw [← side_swap]; exact big _ (closed W (bip W hw).1)

universe u

open scoped Classical in
/-- The sparse-partition lemma, with a constant order threshold of 100 and
the common pair of walk parameters chosen from twenty graph-independent candidates. -/
theorem sparse_partition (ε : ℝ → ℕ → ℝ)
    (pos : ∀ b L, 0 < b → b ≤ 1 → 3 ≤ L → Odd L → 0 < ε b L) :
    ∃ ζ > (0:ℝ), ∃ candidates : Fin 20 → ℝ × ℕ,
      (∀ i, 0 < (candidates i).1 ∧ (candidates i).1 ≤ 1 ∧ 3 ≤ (candidates i).2 ∧ Odd (candidates i).2) ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        let m : ℝ := Fintype.card V
        let d := G.maxDegree
        100 ≤ m → m ≤ 5*d+8 → (∑ v, (d-G.degree v) : ℕ) ≤ ζ*m^2 →
        ∃ (i : Fin 20) (h : ℝ), 0 ≤ h ∧ h ≤ ε (candidates i).1 (candidates i).2*m ∧
          m/6 < d-h ∧ Nonempty (BasePartition G m h (candidates i).1 (candidates i).2) := by
  classical
  obtain ⟨ζ,hζ,T,valid,build⟩ := partition_with_walks.{u} ε pos
  refine ⟨ζ,hζ,fun i => (scaleCoefficient (T i),scaleLength (T i)),?_,?_⟩
  · intro i
    obtain ⟨_,_,b₁,b₂,l₁,l₂,_⟩ := valid i
    exact ⟨b₁,b₂,l₁,l₂⟩
  intro V _ _ G _ m d size range budget
  obtain ⟨i,h,I,eqI,c,D,hpos,eps,tiny,lower,stable,del,inv,deg,cells⟩ := build V G size range budget
  let _ : DecidableEq I := eqI
  have hm : 0 < m := by linarith
  have ht : T i ≤ 1 := by linarith [(valid i).2.1]
  have small : h < m := by nlinarith [mul_le_mul_of_nonneg_right ht hm.le]
  exact ⟨i,h,hpos.le,eps.le,lower,project_cells G rfl hm hpos small lower c D stable del inv deg
    (fun l => (cells l).1)⟩

end Overfull.Partition
