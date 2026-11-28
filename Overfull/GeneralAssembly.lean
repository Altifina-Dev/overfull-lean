import Overfull.PartitionProjection
import Overfull.Assembly
import Overfull.BoundaryApplication
import Overfull.PaletteBounds
import Overfull.Vizing

/-! Quantitative critical reduction and component accounting in §2.2. -/

namespace Overfull.GeneralAssembly

open Finset SimpleGraph Partition DoubleCover

/-- The critical average-degree input in the manuscript (Cao and Chen,
Theorem 3), with the denominator cleared. -/
def CaoChen : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ D : ℕ, 0 < D ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], D ≤ G.maxDegree →
      G.lineGraph.chromaticNumber = (G.maxDegree : ℕ∞)+1 →
      (∀ J : G.Subgraph, J < ⊤ → J.coe.lineGraph.Colorable G.maxDegree) →
      (1-ε)*(Fintype.card V : ℝ)*G.maxDegree ≤ ∑ v, (G.degree v : ℝ)

private theorem deficit_of_average {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ε : ℝ} (he : 0 ≤ ε)
    (avg : (1-ε)*(Fintype.card V : ℝ)*G.maxDegree ≤ ∑ v, (G.degree v : ℝ)) :
    (∑ v, (G.maxDegree-G.degree v) : ℕ) ≤ ε*(Fintype.card V : ℝ)^2 := by
  have sum : (∑ v, ((G.maxDegree-G.degree v : ℕ) : ℝ)) =
      Fintype.card V * (G.maxDegree : ℝ) - ∑ v, (G.degree v : ℝ) := by
    simp only [Nat.cast_sub (G.degree_le_maxDegree _),sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  have cap : (G.maxDegree : ℝ) ≤ Fintype.card V := by
    exact_mod_cast G.maxDegree_le_of_forall_degree_le _ (fun v => (G.degree_lt_card_verts v).le)
  rw [Nat.cast_sum,sum]
  nlinarith [mul_le_mul_of_nonneg_left cap (mul_nonneg he (Nat.cast_nonneg (Fintype.card V)))]

section Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open scoped Classical in
private theorem side_card (W : Finset (V × Bool)) (a : Bool) :
    Fintype.card (shore (↑W : Set (V × Bool)) a) = (baseSide W a).card := by
  classical
  let e : shore (↑W : Set (V × Bool)) a ≃ baseSide W a :=
    { toFun := fun x => ⟨x.val,mem_filter.mpr ⟨mem_univ _,x.property⟩⟩
      invFun := fun x => ⟨x.val,(mem_filter.mp x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

open scoped Classical in
omit [DecidableRel G.Adj] in
private theorem cross_cap (W : Finset (V × Bool)) (a : Bool)
    (dis : Disjoint (shore (↑W : Set (V × Bool)) false) (shore (↑W : Set (V × Bool)) true))
    (x : (shore (↑W : Set (V × Bool)) false ∪ shore (↑W : Set (V × Bool)) true : Set V))
    (hx : x.val ∈ shore (↑W : Set (V × Bool)) (!a)) :
    (crossingGraph G (shore (↑W : Set (V × Bool)) false) (shore (↑W : Set (V × Bool)) true)).degree x ≤
      (baseSide W a).card := by
  let H := crossingGraph G (shore (↑W : Set (V × Bool)) false) (shore (↑W : Set (V × Bool)) true)
  have loc (y : H.neighborSet x) : y.val.val ∈ shore (↑W : Set (V × Bool)) a := by
    rcases a with _|_ <;> obtain h|h := y.property.2
    · exact (Set.disjoint_left.mp dis h.1 hx).elim
    · exact h.2
    · exact h.2
    · exact (Set.disjoint_left.mp dis hx h.1).elim
  let f (y : H.neighborSet x) : shore (↑W : Set (V × Bool)) a := ⟨y.val.val,loc y⟩
  have inj : Function.Injective f := fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun w : shore (↑W : Set (V × Bool)) a => w.val) he))
  rw [← H.card_neighborSet_eq_degree, ← side_card]
  exact Fintype.card_le_of_injective f inj

private abbrev Units {m h b : ℝ} {L : ℕ} (p : BasePartition G m h b L) :=
  (↥p.ordinary) ⊕ (↥p.bipartite × Bool)

private def unitSet {m h b : ℝ} {L : ℕ} (p : BasePartition G m h b L) :
    Units G p → Finset V
  | .inl w => baseSide w.val false
  | .inr (w,a) => baseSide w.val a

/-- The quarter-degree bound reduces the five units of Lemma 2.1 to four,
including each individual bipartite shore. -/
theorem four_units {m h b : ℝ} {L : ℕ} (p : BasePartition G m h b L)
    (size : (Fintype.card V : ℝ) = m) (hm : 0 < m) (hi : m/5 < (G.maxDegree : ℝ)-h) :
    p.ordinary.card + 2*p.bipartite.card ≤ 4 := by
  classical
  have nonempty (W : Finset (V × Bool)) (a : Bool)
      (hb : m/6 < ((baseSide W a).card : ℝ)) : ∃ x : V, (x,a) ∈ W := by
    have pos : 0 < (baseSide W a).card := by exact_mod_cast (by linarith : (0:ℝ) < (baseSide W a).card)
    obtain ⟨x,hx⟩ := card_pos.mp pos
    exact ⟨x,(mem_filter.mp hx).2⟩
  have big (i : Units G p) : m/5 < ((unitSet G p i).card : ℝ) := by
    rcases i with ⟨W,hW⟩|⟨⟨W,hW⟩,a⟩
    · obtain ⟨v,hv⟩ := nonempty W false (p.ordinary_size W hW)
      let x : shore (↑W : Set (V × Bool)) false := ⟨v,hv⟩
      have cap := (G.induce (shore (↑W : Set (V × Bool)) false)).degree_lt_card_verts x
      rw [side_card] at cap
      exact (hi.trans_le (p.ordinary_degree W hW x)).trans (by exact_mod_cast cap)
    · obtain ⟨v,hv⟩ := nonempty W (!a) (p.bipartite_size W hW (!a))
      let A : Set (V × Bool) := W
      let x : (shore A false ∪ shore A true : Set V) :=
        ⟨v,by cases a <;> first | exact Or.inr hv | exact Or.inl hv⟩
      exact (hi.trans_le (p.bipartite_degree W hW x)).trans_le
        (by exact_mod_cast cross_cap G W a (p.shores_disjoint W hW) x hv)
  have collision (v : V) {X Y : Finset (V × Bool)}
      (hx : InPart p.ordinary p.bipartite v X) (hy : InPart p.ordinary p.bipartite v Y) : X=Y := by
    have out : v ∉ p.exceptional := fun h => p.outside v h X hx
    obtain ⟨_,_,un⟩ := p.partition v out
    exact (un _ hx).trans (un _ hy).symm
  have within (v : V) (W : Finset (V × Bool)) (hW : W ∈ p.bipartite) (a : Bool)
      (hv : v ∈ baseSide W a) : InPart p.ordinary p.bipartite v W := by
    cases a with
    | false => exact Or.inr ⟨hW,Or.inl (mem_filter.mp hv).2⟩
    | true => exact Or.inr ⟨hW,Or.inr (mem_filter.mp hv).2⟩
  have pair : (↑(univ : Finset (Units G p)) : Set _).PairwiseDisjoint (unitSet G p) := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro v hx hy
    rcases i with ⟨X,hX⟩|⟨⟨X,hX⟩,a⟩ <;> rcases j with ⟨Y,hY⟩|⟨⟨Y,hY⟩,b⟩
    · have eq := collision v (Or.inl ⟨hX,(mem_filter.mp hx).2⟩) (Or.inl ⟨hY,(mem_filter.mp hy).2⟩)
      subst Y
      exact ne rfl
    · have eq := collision v (Or.inl ⟨hX,(mem_filter.mp hx).2⟩) (within v Y hY b hy)
      exact Finset.disjoint_left.mp p.separate hX (eq ▸ hY)
    · have eq := collision v (within v X hX a hx) (Or.inl ⟨hY,(mem_filter.mp hy).2⟩)
      exact Finset.disjoint_left.mp p.separate hY (eq ▸ hX)
    · have eq := collision v (within v X hX a hx) (within v Y hY b hy)
      subst Y
      cases a <;> cases b
      · exact ne rfl
      · exact Set.disjoint_left.mp (p.shores_disjoint X hX) (show v ∈ shore _ false from (mem_filter.mp hx).2)
          (show v ∈ shore _ true from (mem_filter.mp hy).2)
      · exact Set.disjoint_left.mp (p.shores_disjoint X hX) (show v ∈ shore _ false from (mem_filter.mp hy).2)
          (show v ∈ shore _ true from (mem_filter.mp hx).2)
      · exact ne rfl
  have total : (∑ i : Units G p, (unitSet G p i).card) ≤ Fintype.card V := by
    rw [← card_biUnion pair]
    exact card_le_univ _
  have total' : (∑ i : Units G p, ((unitSet G p i).card : ℝ)) ≤ m :=
    (show (∑ i : Units G p, ((unitSet G p i).card : ℝ)) ≤ Fintype.card V by exact_mod_cast total).trans_eq size
  have count : Fintype.card (Units G p) = p.ordinary.card + 2*p.bipartite.card := by
    simp [Units,Fintype.card_sum,Fintype.card_prod,Nat.mul_comm]
  have pos : 0 < Fintype.card (Units G p) := count ▸ p.part_count.1
  let _ : Nonempty (Units G p) := Fintype.card_pos_iff.mp pos
  have lb := sum_lt_sum_of_nonempty (univ_nonempty (α := Units G p)) (fun i _ => big i)
  simp only [sum_const,card_univ,nsmul_eq_mul,count] at lb
  by_contra! more
  have many : (5 : ℝ) ≤ (p.ordinary.card + 2*p.bipartite.card : ℕ) := by exact_mod_cast more
  nlinarith [mul_le_mul_of_nonneg_right many hm.le]

end Geometry

open scoped Classical in
/-- The quantitative input to Steps 2 and 3 after applying Lemma 2.1,
including the order requirement for each palette theorem in the finite list. -/
structure Prepared {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α η b : ℝ) (L M D : ℕ) where
  h : ℝ
  partition : BasePartition G (Fintype.card V) h b L
  four : partition.ordinary.card + 2*partition.bipartite.card ≤ 4
  lower : (Fintype.card V : ℝ)/5 < (G.maxDegree : ℝ)-h
  nonnegative : 0 ≤ h
  boundary_threshold : D ≤ G.maxDegree
  boundary_loss : 6*h ≤ α*G.maxDegree
  palette_scale : ∀ n : ℕ, (Fintype.card V : ℝ)/6 < n →
    M ≤ n ∧ 12*h+10 ≤ η*n

set_option maxHeartbeats 550000 in
open scoped Classical in
theorem prepare_critical (cao : CaoChen) {α : ℝ} (ha : 0 < α) (D : ℕ)
    (η : ℝ → ℕ → ℝ) (M : ℝ → ℕ → ℕ) (ηpos : ∀ b L, 0 < b → Odd L → 3 ≤ L → 0 < η b L) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → 2*((Fintype.card V-1)/8) ≤ G.maxDegree →
      G.lineGraph.chromaticNumber = (G.maxDegree : ℕ∞)+1 →
      (∀ J : G.Subgraph, J < ⊤ → J.coe.lineGraph.Colorable G.maxDegree) →
      ∃ b L, 0 < b ∧ b ≤ 1 ∧ Odd L ∧ 3 ≤ L ∧ Nonempty (Prepared G α (η b L) b L (M b L) D) := by
  classical
  let tol (b : ℝ) (L : ℕ) := min 1 (min α (η b L))/200
  have good (b : ℝ) (L : ℕ) (hb : 0 < b) (_ : b ≤ 1) (len : 3 ≤ L) (odd : Odd L) :
      0 < tol b L := div_pos (lt_min (by norm_num) (lt_min ha (ηpos b L hb odd len))) (by norm_num)
  obtain ⟨ζ,zpos,T,valid,part⟩ := sparse_partition.{0} tol good
  let err := min ζ (1/2)
  have epos : 0 < err := lt_min zpos (by norm_num)
  obtain ⟨D₀,_,avg⟩ := cao err epos (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  have thresholds (i : Fin 20) : ∃ n : ℕ, 100 / η (T i).1 (T i).2 < (n : ℝ) := exists_nat_gt _
  choose K largeness using thresholds
  let fee (i : Fin 20) := 6*M (T i).1 (T i).2 + K i
  let N := (∑ i, fee i) + 4*(D+D₀)+108
  refine ⟨N,?_⟩
  intro V _ _ G _ size quarter index minimal
  let m : ℝ := Fintype.card V
  let d := G.maxDegree
  have raw := (general_order_bound _ _).mp quarter
  have upper : Fintype.card V ≤ 4*d+8 := by dsimp [d]; omega
  have order : m ≤ 4*(d : ℝ)+8 := by dsimp [m]; exact_mod_cast upper
  change (∑ i, fee i) + 4*(D+D₀)+108 ≤ Fintype.card V at size
  have large : (100 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast (by omega : 100 ≤ Fintype.card V)
  have hD : D ≤ G.maxDegree := by change D ≤ d; omega
  have hc : D₀ ≤ G.maxDegree := by change D₀ ≤ d; omega
  have deficit := deficit_of_average G epos.le (avg V G hc index minimal)
  have bound := deficit.trans (mul_le_mul_of_nonneg_right (min_le_left ζ (1/2:ℝ)) (sq_nonneg _))
  obtain ⟨i,h,hn,small,_,⟨p⟩⟩ := part V G large (by linarith [Nat.cast_nonneg d (α := ℝ)]) bound
  set b := (T i).1
  set L := (T i).2
  obtain ⟨bp,b₁,len,odd⟩ := valid i
  have hm : 0 < m := by linarith
  have down (C : ℝ) (hh : min 1 (min α (η b L)) ≤ C) : 200*h ≤ C*m := by
    change h ≤ (min 1 (min α (η b L))/200)*m at small
    linarith [mul_le_mul_of_nonneg_right hh hm.le]
  have one := down 1 (min_le_left _ _)
  have alpha := down α ((min_le_right _ _).trans (min_le_left _ _))
  have eta := down (η b L) ((min_le_right _ _).trans (min_le_right _ _))
  have dense : m/5 < (d:ℝ)-h := by linarith only [order,one,large]
  have bd : 6*h ≤ α*d := by
    nlinarith only [alpha,hn,mul_nonneg ha.le (show 0 ≤ (d:ℝ)-m/5 by linarith only [dense,hn])]
  refine ⟨b,L,bp,b₁,odd,len,⟨⟨h,p,four_units G p rfl hm dense,dense,hn,hD,bd,?_⟩⟩⟩
  intro n largePart
  have et := ηpos b L bp odd len
  have fbound : fee i ≤ ∑ j, fee j := single_le_sum (fun j _ => Nat.zero_le (fee j)) (mem_univ i)
  change 6*M b L + K i ≤ _ at fbound
  have kcap : (K i : ℝ) ≤ m := by dsimp [m]; exact_mod_cast (by omega : K i ≤ Fintype.card V)
  have mcap : 6*(M b L : ℝ) ≤ m := by dsimp [m]; exact_mod_cast (by omega : 6*M b L ≤ Fintype.card V)
  change m/6 < n at largePart
  have num := (div_lt_iff₀ et).mp ((largeness i).trans_le kcap)
  exact ⟨by exact_mod_cast (by linarith only [largePart,mcap] : (M b L : ℝ) ≤ n),
    by nlinarith only [eta,num,mul_lt_mul_of_pos_left largePart et]⟩

section Components

open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m h b : ℝ} {L : ℕ} (p : BasePartition G m h b L)

abbrev Component := ↥p.ordinary ⊕ ↥p.bipartite

def site : Component p → Set V
  | .inl W => shore (↑W.val : Set (V × Bool)) false
  | .inr W => shore (↑W.val : Set (V × Bool)) false ∪ shore (↑W.val : Set (V × Bool)) true

def core : (i : Component p) → SimpleGraph (site p i)
  | .inl W => G.induce (shore (↑W.val : Set (V × Bool)) false)
  | .inr W => crossingGraph G (shore (↑W.val : Set (V × Bool)) false) (shore (↑W.val : Set (V × Bool)) true)

def toHost (i : Component p) : (core p i).Copy G where
  toHom := { toFun := Subtype.val
             map_rel' := by cases i with
               | inl W => exact fun h => h
               | inr W => exact fun h => h.1 }
  injective' := Subtype.val_injective

theorem core_degree (i : Component p) (x : site p i) :
    (G.maxDegree : ℝ)-h ≤ ((core p i).degree x : ℝ) := by
  have same {U : Type} (H : SimpleGraph U) (v : U) (a b : Fintype (H.neighborSet v)) :
      @SimpleGraph.degree _ H v a = @SimpleGraph.degree _ H v b :=
    congrArg (fun inst => @SimpleGraph.degree _ H v inst) (Subsingleton.elim a b)
  cases i with
  | inl W => exact (p.ordinary_degree _ W.property x).trans_eq (congrArg Nat.cast (same _ x _ _))
  | inr W => exact (p.bipartite_degree _ W.property x).trans_eq (congrArg Nat.cast (same _ x _ _))

private def cellKey : Component p → Finset (V × Bool)
  | .inl W => W.val
  | .inr W => W.val

private theorem belongs {v : V} (i : Component p) (hv : v ∈ site p i) :
    InPart p.ordinary p.bipartite v (cellKey p i) := by
  cases i with
  | inl W => exact Or.inl ⟨W.property,hv⟩
  | inr W => exact Or.inr ⟨W.property,hv⟩

private theorem component_unique {v : V} {i j : Component p} (hi : v ∈ site p i) (hj : v ∈ site p j) : i=j := by
  have hx := belongs p i hi
  have hy := belongs p j hj
  have outside : v ∉ p.exceptional := fun hv => p.outside v hv _ hx
  obtain ⟨_,_,one⟩ := p.partition v outside
  have eq := (one _ hx).trans (one _ hy).symm
  cases i with
  | inl W => cases j with
    | inl Z => exact congrArg Sum.inl (Subtype.ext eq)
    | inr Z =>
      change W.val = Z.val at eq
      exact (Finset.disjoint_left.mp p.separate W.property (eq ▸ Z.property)).elim
  | inr W => cases j with
    | inl Z =>
      change W.val = Z.val at eq
      exact (Finset.disjoint_left.mp p.separate Z.property (eq ▸ W.property)).elim
    | inr Z => exact congrArg Sum.inr (Subtype.ext eq)

private theorem owner {v : V} (out : v ∉ p.exceptional) : ∃ i : Component p, v ∈ site p i := by
  obtain ⟨W,⟨hw,hv⟩|⟨hw,hv⟩,_⟩ := p.partition v out
  · exact ⟨.inl ⟨W,hw⟩,hv⟩
  · exact ⟨.inr ⟨W,hw⟩,hv⟩

noncomputable def part (v : V) : Option (Fin (Fintype.card (Component p))) :=
  if out : v ∉ p.exceptional then some (Fintype.equivFin (Component p) (owner p out).choose) else none

theorem tag_none (v : V) : part p v = none ↔ v ∈ p.exceptional := by
  by_cases h : v ∈ p.exceptional <;> simp [part,h]

theorem tag_some (v : V) (i : Component p) :
    part p v = some (Fintype.equivFin (Component p) i) ↔ v ∈ site p i := by
  by_cases out : v ∉ p.exceptional
  · simpa [part,out] using (show (owner p out).choose = i ↔ v ∈ site p i from
      ⟨fun eq => eq ▸ (owner p out).choose_spec,fun hi => component_unique p (owner p out).choose_spec hi⟩)
  · have miss : v ∉ site p i := fun hi => p.outside v (not_not.mp out) _ (belongs p i hi)
    simp [part,out,miss]

private theorem occupied (hm : 0 < m) (i : Component p) : ∃ v, v ∈ site p i := by
  cases i with
  | inl W =>
    have sz := p.ordinary_size W.val W.property
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (baseSide W.val false).card by exact_mod_cast (by linarith : (0:ℝ)<(baseSide W.val false).card))
    exact ⟨v,(mem_filter.mp hv).2⟩
  | inr W =>
    have sz := p.bipartite_size W.val W.property false
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (baseSide W.val false).card by exact_mod_cast (by linarith : (0:ℝ)<(baseSide W.val false).card))
    exact ⟨v,Or.inl (mem_filter.mp hv).2⟩

open scoped Classical in
theorem tagged_degree (i : Component p) (x : site p i) :
    (core p i).degree x ≤ (univ.filter fun v => part p v=some (Fintype.equivFin (Component p) i) ∧ G.Adj x.val v).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply card_le_card_of_injOn (fun z : site p i => z.val)
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(tag_some p _ i).mpr y.property,
      (toHost p i).toHom.map_rel (((core p i).mem_neighborFinset x y).mp hy)⟩
  · exact Subtype.val_injective.injOn

end Components

section FiniteComponents

open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m h b : ℝ} {L : ℕ} (p : BasePartition G m h b L)

noncomputable abbrev coreOrder (i : Component p) : ℕ := Fintype.card (site p i)

noncomputable def coords (i : Component p) : Fin (coreOrder p i) ≃ site p i := (Fintype.equivFin _).symm

noncomputable def finiteCore (i : Component p) := (core p i).comap (coords p i)

noncomputable def coreIso (i : Component p) : finiteCore p i ≃g core p i :=
  SimpleGraph.Iso.comap (coords p i) (core p i)

noncomputable def insertCore (i : Component p) : (finiteCore p i).Copy G := (toHost p i).comp (coreIso p i).toCopy

noncomputable def taggedSide (W : p.bipartite) (a : Bool) : Finset (Fin (coreOrder p (.inr W))) :=
  univ.filter fun x => ((coords p (.inr W) x).val,a) ∈ W.val

noncomputable def shape : (i : Component p) → CoreShape (Fin (coreOrder p i))
  | .inl _ => .ordinary
  | .inr W => .bipartite (taggedSide p W false) (taggedSide p W true)

private theorem taggedSide_card (W : p.bipartite) (a : Bool) :
    (taggedSide p W a).card = (baseSide W.val a).card := by
  apply card_bij (fun x _ => (coords p (.inr W) x).val)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  · intro x _ y _ eq
    exact (coords p (.inr W)).injective (Subtype.ext eq)
  · intro v hv
    have inside := (mem_filter.mp hv).2
    let z : site p (.inr W) := ⟨v,by cases a <;> first | exact Or.inl inside | exact Or.inr inside⟩
    let x := (coords p (.inr W)).symm z
    have eq : coords p (.inr W) x = z := (coords p _).apply_symm_apply _
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,by rw [eq]; exact inside⟩,congrArg Subtype.val eq⟩

theorem shape_range (i : Component p) (size : (Fintype.card V : ℝ) = m) :
    m/6 < ((shape p i).size : ℝ) ∧ ((shape p i).size : ℝ) ≤ m := by
  have cap : coreOrder p i ≤ Fintype.card V :=
    Fintype.card_le_of_injective (Subtype.val : site p i → V) Subtype.val_injective
  cases i with
  | inl W =>
    have eq : (shape p (.inl W)).size = coreOrder p (.inl W) := Fintype.card_fin _
    have native : coreOrder p (.inl W) = (baseSide W.val false).card := side_card W.val false
    rw [eq]
    exact ⟨by simpa only [native] using p.ordinary_size W.val W.property,
      (show (coreOrder p (.inl W) : ℝ) ≤ Fintype.card V by exact_mod_cast cap).trans_eq size⟩
  | inr W =>
    change m/6 < ((max (taggedSide p W false).card (taggedSide p W true).card : ℕ) : ℝ) ∧ _
    have large := p.bipartite_size W.val W.property false
    rw [← taggedSide_card p W false] at large
    have bound (a : Bool) : (taggedSide p W a).card ≤ Fintype.card V :=
      (by simpa only [Fintype.card_fin] using (card_le_univ (taggedSide p W a)) : _ ≤ coreOrder p (.inr W)).trans cap
    refine ⟨large.trans_le (by exact_mod_cast le_max_left _ _),?_⟩
    apply le_trans _ size.le
    exact_mod_cast max_le (bound false) (bound true)

theorem shape_fits (i : Component p) : (shape p i).fits (finiteCore p i) := by
  cases i with
  | inl _ => trivial
  | inr W =>
    refine ⟨Finset.disjoint_left.mpr ?_,?_,?_⟩
    · intro x hx hy
      exact Set.disjoint_left.mp (p.shores_disjoint W.val W.property)
        (show (coords p (.inr W) x).val ∈ shore _ false from (mem_filter.mp hx).2) (mem_filter.mp hy).2
    · apply Finset.eq_univ_iff_forall.mpr
      intro x
      rcases (coords p (.inr W) x).property with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · intro x y adj
      rcases adj.2 with h|h
      · exact Or.inl ⟨mem_filter.mpr ⟨mem_univ _,h.1⟩,mem_filter.mpr ⟨mem_univ _,h.2⟩⟩
      · exact Or.inr ⟨mem_filter.mpr ⟨mem_univ _,h.1⟩,mem_filter.mpr ⟨mem_univ _,h.2⟩⟩

theorem finite_degree (i : Component p) (x : Fin (coreOrder p i)) :
    (G.maxDegree : ℝ)-h ≤ ((finiteCore p i).degree x : ℝ) := by
  have eq := (coreIso p i).mapNeighborSet x
  have same : (finiteCore p i).degree x = (core p i).degree ((coreIso p i) x) := by
    simpa only [card_neighborSet_eq_degree] using Fintype.card_congr eq
  exact (core_degree p i _).trans_eq (congrArg Nat.cast same.symm)

private theorem walk_count_congr {X : Type*} (J : SimpleGraph X)
    (e f : DecidableEq X) (a b : J.LocallyFinite) (l : ℕ) (x y : X) :
    (@SimpleGraph.finsetWalkLength X J e a l x y).card =
      (@SimpleGraph.finsetWalkLength X J f b l x y).card := by
  cases Subsingleton.elim e f
  cases Subsingleton.elim a b
  rfl

theorem finite_walks (i : Component p) (x y : Fin (coreOrder p i))
    (admissible : (shape p i).admissible x y) (hb : 0 ≤ b) (size : (Fintype.card V : ℝ) = m) :
    b*((shape p i).size : ℝ)^(L-1) ≤ (((finiteCore p i).finsetWalkLength L x y).card : ℝ) := by
  let J := core p i
  let e := coreIso p i
  have same : ((finiteCore p i).finsetWalkLength L x y).card =
      (J.finsetWalkLength L (e x) (e y)).card := by
    rw [← (finiteCore p i).card_set_walk_length_eq,← J.card_set_walk_length_eq]
    exact Fintype.card_congr (walksIso _ e x y L)
  have low := (shape_range p i size).2
  rw [same]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) low _) hb)
  change _ ≤ (((core p i).finsetWalkLength L ((coords p i) x) ((coords p i) y)).card : ℝ)
  cases i with
  | inl W =>
    have hw := p.ordinary_many W.val W.property (coords p (.inl W) x) (coords p (.inl W) y)
    exact hw.trans_eq (congrArg Nat.cast (walk_count_congr _ _ _ _ _ _ _ _))
  | inr W =>
    let u : shore (↑W.val : Set (V × Bool)) false := ⟨(coords p (.inr W) x).val,(mem_filter.mp admissible.1).2⟩
    let v : shore (↑W.val : Set (V × Bool)) true := ⟨(coords p (.inr W) y).val,(mem_filter.mp admissible.2).2⟩
    have hw := p.bipartite_many W.val W.property u v
    exact hw.trans_eq (congrArg Nat.cast (walk_count_congr _ _ _ _ _ _ _ _))

end FiniteComponents

open scoped Classical in
/-- The conclusion for fixed constants in the literal boundary theorem. -/
def BoundaryAt (α : ℝ) (D : ℕ) : Prop :=
  ∀ (n d k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (tag : Fin n → Option (Fin k)),
    1 ≤ k → k ≤ 4 → (∀ i, ∃ v, tag v = some i) → G.maxDegree ≤ d →
    max D (2*((n-1)/8)) ≤ d → NoOddOverfull G d →
    ((univ.filter (fun v => tag v = none)).card : ℝ) ≤ α*d →
    (∀ i v, tag v=some i → (1-α)*d ≤ ((univ.filter fun w => tag w=some i ∧ G.Adj v w).card : ℝ)) →
    (∃ i u v, tag u=some i ∧ tag v=some i ∧ G.Adj u v ∧ (G.deleteEdges {s(u,v)}).lineGraph.Colorable d) →
    ∃ C : (boundaryGraph G d tag).lineGraph.Coloring (Fin d), ∀ i c,
      Even (univ.filter fun v => tag v=some i ∧ c ∉ Set.range (incidentColor _ C (.inl v))).card

open scoped Classical in
theorem boundary_constants (h : BoundaryColoringTheorem) :
    ∃ (α : ℝ) (D : ℕ), 0 < α ∧ α < 1 ∧ 0 < D ∧ BoundaryAt α D := by
  classical
  obtain ⟨α,D,ha,h₁,hD,run⟩ := h
  refine ⟨α,D,ha,h₁,hD,?_⟩
  intro n d k G _ tag hk₁ hk₂ all deg threshold noOdd num dense critical
  exact run n d k G tag hk₁ hk₂ all deg threshold noOdd num dense critical

open scoped Classical in
theorem color_tagged_boundary {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {α η b : ℝ} {L M D : ℕ} (prep : Prepared G α η b L M D) (bound : BoundaryAt α D)
    (hn : 0 < n) (quarter : 2*((n-1)/8) ≤ G.maxDegree) (noOdd : NoOddOverfull G G.maxDegree)
    (deletions : ∀ u v, G.Adj u v → (G.deleteEdges {s(u,v)}).lineGraph.Colorable G.maxDegree) :
    ∃ C : (boundaryGraph G G.maxDegree (part prep.partition)).lineGraph.Coloring (Fin G.maxDegree),
      ∀ i c, Even (univ.filter fun v => part prep.partition v = some i ∧
        c ∉ Set.range (incidentColor _ C (.inl v))).card := by
  classical
  let p := prep.partition
  let m : ℝ := Fintype.card (Fin n)
  have hm : 0 < m := by dsimp [m]; exact_mod_cast (show 0 < Fintype.card (Fin n) by simpa using hn)
  have count : Fintype.card (Component p) = p.ordinary.card + p.bipartite.card := by
    simp [Component,Fintype.card_sum]
  have four := prep.four
  change p.ordinary.card + 2*p.bipartite.card ≤ 4 at four
  have one := p.part_count.1
  have cpos : 0 < Fintype.card (Component p) := by omega
  have small : prep.h ≤ α*G.maxDegree := by linarith only [prep.boundary_loss,prep.nonnegative]
  refine bound n G.maxDegree _ G (part p) cpos (by omega) ?_ le_rfl (max_le prep.boundary_threshold quarter) noOdd ?_ ?_ ?_
  · intro j
    obtain ⟨i,rfl⟩ := (Fintype.equivFin (Component p)).surjective j
    obtain ⟨v,hv⟩ := occupied p hm i
    exact ⟨v,(tag_some p v i).mpr hv⟩
  · have exc : univ.filter (fun v => part p v=none) = p.exceptional := by ext v; simp [tag_none]
    rw [exc]
    exact p.exceptional_size.trans small
  · intro j v hv
    obtain ⟨i,rfl⟩ := (Fintype.equivFin (Component p)).surjective j
    let x : site p i := ⟨v,(tag_some p v i).mp hv⟩
    have low := core_degree p i x
    have upper := tagged_degree p i x
    have up : ((core p i).degree x : ℝ) ≤ ((univ.filter fun w =>
        part p w=some ((Fintype.equivFin (Component p)) i) ∧ G.Adj v w).card : ℝ) := by exact_mod_cast upper
    change (G.maxDegree : ℝ)-prep.h ≤ _ at low
    linarith only [low,up,small]
  · obtain ⟨i⟩ := Fintype.card_pos_iff.mp cpos
    obtain ⟨v,hv⟩ := occupied p hm i
    let x : site p i := ⟨v,hv⟩
    have low := core_degree p i x
    change (G.maxDegree : ℝ)-prep.h ≤ _ at low
    have large := prep.lower
    change m/5 < _ at large
    have hdeg : 0 < (core p i).degree x := by exact_mod_cast (by linarith only [large,hm,low] : (0:ℝ)<(core p i).degree x)
    obtain ⟨y,hy⟩ := card_pos.mp ((core p i).card_neighborFinset_eq_degree x ▸ hdeg)
    have edge : G.Adj v y.val := (toHost p i).toHom.map_rel (((core p i).mem_neighborFinset x y).mp hy)
    exact ⟨_,v,y.val,(tag_some p _ i).mpr hv,(tag_some p _ i).mpr y.property,edge,deletions _ _ edge⟩

open scoped Classical

def PaletteAt (b η : ℝ) (L M : ℕ) : Prop :=
  ∀ (n d : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : CoreShape (Fin n)) (P : Fin n → Finset (Fin d)),
    CompletionHypotheses b η L M d G s P →
      ∃ f : G.lineGraph.Coloring (Fin d), Realizes G (fun v => ↑(P v)) f

theorem palette_constants (palette : PrescribedPaletteTheorem) :
    ∃ (η : ℝ → ℕ → ℝ) (M : ℝ → ℕ → ℕ), ∀ b L, 0 < b → Odd L → 3 ≤ L →
      0 < η b L ∧ 0 < M b L ∧ PaletteAt b (η b L) L (M b L) := by
  classical
  have choice (b : ℝ) (L : ℕ) : ∃ (η : ℝ) (M : ℕ), 0 < b → Odd L → 3 ≤ L →
        0 < η ∧ 0 < M ∧ PaletteAt b η L M := by
    by_cases good : 0 < b ∧ Odd L ∧ 3 ≤ L
    · obtain ⟨η,he,M,hm,run⟩ := palette b good.1 L good.2.1 good.2.2
      exact ⟨η,M,fun _ _ _ => ⟨he,hm,run⟩⟩
    · exact ⟨1,1,fun hb ho hl => (good ⟨hb,ho,hl⟩).elim⟩
  choose η M h using choice
  exact ⟨η,M,h⟩

section Finish

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {α η b : ℝ} {L M D : ℕ} (prep : Prepared G α η b L M D)

/-- The absolute column arithmetic left by the signed balancing of the exterior. -/
def ColumnBudget {X : Type} [Fintype X] [DecidableEq X] {d : ℕ}
    (P : X → Finset (Fin d)) (cost : ℝ) : CoreShape X → Prop
  | .ordinary => ∀ c, Even (CoreShape.requests P univ c) ∧
      ((Fintype.card X - CoreShape.requests P univ c : ℕ) : ℝ) ≤ cost
  | .bipartite A B => ∀ c, CoreShape.requests P A c = CoreShape.requests P B c ∧
      ((A.card - CoreShape.requests P A c : ℕ) : ℝ) ≤ cost ∧
      ((B.card - CoreShape.requests P B c : ℕ) : ℝ) ≤ cost

/-- The colored edges outside the true induced or crossing cores, together
with the residual rows on the native core vertices after balancing. -/
structure BalancedExterior where
  exterior : SimpleGraph V
  sub : exterior ≤ G
  outside : ∀ e : G.edgeSet, (∃ a, (Copy.ofLE _ _ sub).toLineGraphEmbedding a=e) ↔
    ¬∃ i a, (insertCore prep.partition i).toLineGraphEmbedding a=e
  coloring : exterior.lineGraph.Coloring (Fin G.maxDegree)
  rows : ∀ i, Fin (coreOrder prep.partition i) → Finset (Fin G.maxDegree)
  avoids : ∀ i v (a : exterior.edgeSet), insertCore prep.partition i v ∈ a.val →
    coloring a ∉ rows i v
  exactRows : ∀ i v, (rows i v).card = (finiteCore prep.partition i).degree v
  columns : ∀ i, ColumnBudget (rows i) (12*prep.h+10) (shape prep.partition i)

theorem complete_cores (ext : BalancedExterior prep) (finish : PaletteAt b η L M)
    (hb : 0 ≤ b) (hd : 0 < G.maxDegree) (i : Component prep.partition) :
    ∃ f : (finiteCore prep.partition i).lineGraph.Coloring (Fin G.maxDegree),
      Realizes _ (fun v => ↑(ext.rows i v)) f := by
  let p := prep.partition
  have scales := prep.palette_scale _ (shape_range p i rfl).1
  apply finish _ _ _ (shape p i) (ext.rows i)
  refine ⟨hd,shape_fits p i,scales.1,fun u v ha => finite_walks p i u v ha hb rfl,ext.exactRows i,?_,?_⟩
  · intro v
    have cap : (ext.rows i v).card ≤ G.maxDegree := by simpa using card_le_univ (ext.rows i v)
    have lower := finite_degree p i v
    change (G.maxDegree : ℝ)-prep.h ≤ _ at lower
    rw [Nat.cast_sub cap,ext.exactRows]
    linarith only [lower,scales.2,prep.nonnegative]
  · have col := ext.columns i
    change ColumnBudget _ _ (shape p i) at col
    cases s : shape p i with
    | ordinary =>
      rw [s] at col
      exact fun c => ⟨(col c).1,(col c).2.trans (by simpa only [s] using scales.2)⟩
    | bipartite A B =>
      rw [s] at col
      exact fun c => ⟨(col c).1,(col c).2.1.trans (by simpa only [s] using scales.2),
        (col c).2.2.trans (by simpa only [s] using scales.2)⟩

theorem glue_cores (ext : BalancedExterior prep) (finish : PaletteAt b η L M)
    (hb : 0 ≤ b) (hd : 0 < G.maxDegree) : G.lineGraph.Colorable G.maxDegree := by
  classical
  let p := prep.partition
  let X : Option (Component p) → Type
    | none => V
    | some i => Fin (coreOrder p i)
  let H : (i : Option (Component p)) → SimpleGraph (X i)
    | none => ext.exterior
    | some i => finiteCore p i
  let inc : ∀ i, (H i).Copy G
    | none => Copy.ofLE _ _ ext.sub
    | some i => insertCore p i
  let P : ∀ i, X i → Set (Fin G.maxDegree)
    | none,v => {c | ∃ a : ext.exterior.edgeSet, v ∈ a.val ∧ ext.coloring a=c}
    | some i,v => ↑(ext.rows i v)
  apply colorable_of_palette_cover G H inc _ P
  · intro i j neq x y same
    cases i with
    | none =>
      cases j with
      | none => exact (neq rfl).elim
      | some j =>
        apply Set.disjoint_left.mpr
        rintro _ ⟨a,ha,rfl⟩ bad
        exact ext.avoids j y a (same ▸ ha) bad
    | some i =>
      cases j with
      | none =>
        apply Set.disjoint_left.mpr
        rintro _ bad ⟨a,ha,rfl⟩
        exact ext.avoids i x a (same.symm ▸ ha) bad
      | some j =>
        have xy : (coords p i x).val = (coords p j y).val := same
        have inBoth : (coords p i x).val ∈ site p j := xy ▸ (coords p j y).property
        have ii := (tag_some p _ i).mpr (coords p i x).property
        have jj := (tag_some p _ j).mpr inBoth
        exact (neq (congrArg some ((Fintype.equivFin (Component p)).injective
          (Option.some.inj (ii.symm.trans jj))))).elim
  · rintro (_|i)
    · exact ⟨ext.coloring,fun _ _ => Iff.rfl⟩
    · exact complete_cores prep ext finish hb hd i
  · intro e
    by_cases covered : ∃ i a, (insertCore p i).toLineGraphEmbedding a=e
    · obtain ⟨i,a,he⟩ := covered
      exact ⟨some i,a,he⟩
    · obtain ⟨a,he⟩ := (ext.outside e).mpr covered
      exact ⟨none,a,he⟩

end Finish

/-- The remaining application of signed balancing in Step 3, including
greedy insertion within the shores and passage to the original-edge exterior.
Only edges outside the native cores receive colors in the conclusion. -/
def SignedExteriorStep : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (α η b : ℝ) (L M D : ℕ)
    (prep : Prepared G α η b L M D), 0 < α → α < 1 → 0 < G.maxDegree →
    (C : (boundaryGraph G G.maxDegree (part prep.partition)).lineGraph.Coloring (Fin G.maxDegree)) →
    (∀ i c, Even (univ.filter fun v => part prep.partition v=some i ∧
      c ∉ Set.range (incidentColor _ C (.inl v))).card) → Nonempty (BalancedExterior prep)

private theorem deletion_coloring {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (proper : ∀ J : G.Subgraph, J < ⊤ → J.coe.lineGraph.Colorable G.maxDegree)
    {u v} (edge : G.Adj u v) : (G.deleteEdges {s(u,v)}).lineGraph.Colorable G.maxDegree := by
  let S := (⊤ : G.Subgraph).deleteEdges {s(u,v)}
  have hlt : S < ⊤ := lt_top_iff_ne_top.mpr fun eq => by
    have h : S.Adj u v := eq.symm ▸ (show (⊤ : G.Subgraph).Adj u v from edge)
    exact h.2 (Set.mem_singleton _)
  have eq : S.spanningCoe = G.deleteEdges {s(u,v)} := by
    change ((⊤ : G.Subgraph).deleteEdges _).spanningCoe=_
    rw [← Subgraph.deleteEdges_spanningCoe_eq,Subgraph.spanningCoe_top]
  have sub : (G.deleteEdges {s(u,v)}).Copy S.coe := eq ▸
    (S.spanningCoeEquivCoeOfSpanning (fun _ => Set.mem_univ _)).toCopy
  exact (proper S hlt).of_hom sub.toLineGraphEmbedding.toHom

private theorem transport_proper {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (e : H ≃g G) {d : ℕ}
    (proper : ∀ K : G.Subgraph, K<⊤ → K.coe.lineGraph.Colorable d)
    (J : H.Subgraph) (lt : J<⊤) : J.coe.lineGraph.Colorable d := by
  let K := J.map e.toHom
  have inv : e.symm.toHom.comp e.toHom = SimpleGraph.Hom.id := by
    ext x
    exact e.symm_apply_apply x
  have left : K.map e.symm.toHom=J := by
    rw [show K=J.map e.toHom from rfl,← Subgraph.map_comp,inv,Subgraph.map_id]
  have small : K<⊤ := lt_top_iff_ne_top.mpr fun eq => lt.ne (by
    rw [← left,eq,Subgraph.map_iso_top])
  let f : J.coe.Copy K.coe :=
    ⟨⟨fun v => ⟨e v.val,Set.mem_image_of_mem _ v.property⟩,
      fun {x y} h => ⟨x.val,y.val,h,rfl,rfl⟩⟩,
      fun _ _ he => Subtype.ext (e.injective (congrArg Subtype.val he))⟩
  exact (proper K small).of_hom f.toLineGraphEmbedding.toHom

/-- Reduction of Theorem 1.1 to the cited critical average-degree bound,
the two uniform coloring theorems, and the exterior-only balancing step. -/
theorem general_of_boundary_palette_balancing (cao : CaoChen) (boundary : BoundaryColoringTheorem)
    (palette : PrescribedPaletteTheorem) (balance : SignedExteriorStep) :
    GeneralCharacterization := by
  classical
  obtain ⟨α,D,ha,ha₁,hD,bd⟩ := boundary_constants boundary
  obtain ⟨η,M,cfg⟩ := palette_constants palette
  obtain ⟨N,prepare⟩ := prepare_critical cao ha D η M (fun b L hb ho hl => (cfg b L hb ho hl).1)
  apply generalCharacterization_of_critical_exclusion (m₀ := max N 1)
  intro V _ H _ size quarter noOdd index proper
  let n := Fintype.card V
  let G := H.comap (Fintype.equivFin V).symm
  let e : G ≃g H := SimpleGraph.Iso.comap (Fintype.equivFin V).symm H
  have deg : G.maxDegree=H.maxDegree := e.maxDegree_eq
  have gc : G.lineGraph.chromaticNumber=(G.maxDegree : ℕ∞)+1 := by
    rw [deg]
    apply SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
    obtain ⟨can,cannot⟩ := SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mp index
    exact ⟨can.of_hom e.toCopy.toLineGraphEmbedding.toHom,
      fun h => cannot (h.of_hom e.symm.toCopy.toLineGraphEmbedding.toHom)⟩
  have gm : ∀ J : G.Subgraph, J<⊤ → J.coe.lineGraph.Colorable G.maxDegree := by
    rw [deg]
    exact transport_proper H G e proper
  have ord : N ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact (le_max_left _ _).trans size
  have qt : 2*((n-1)/8) ≤ G.maxDegree := deg.symm ▸ quarter
  have no : NoOddOverfull G G.maxDegree := deg.symm ▸ noOddOverfull_of_copy e.toCopy noOdd
  obtain ⟨b,L,hb,_,ho,hl,⟨prep⟩⟩ := prepare (Fin n) G ord (by simpa using qt) gc gm
  have hd : 0<G.maxDegree := hD.trans_le prep.boundary_threshold
  have hn : 0<n := (le_max_right N 1).trans size
  obtain ⟨C,even⟩ := color_tagged_boundary G prep bd hn qt no (fun _ _ => deletion_coloring G gm)
  obtain ⟨ext⟩ := balance n G α (η b L) b L (M b L) D prep ha ha₁ hd C even
  exact (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mp gc).2
    (glue_cores prep ext (cfg b L hb ho hl).2.2 hb.le hd)

end Overfull.GeneralAssembly
