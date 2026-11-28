import Overfull.HostTrails
import Overfull.PathAbsorber

/-! Simultaneous degree accounting for the switches in Section 5.2. -/

namespace Overfull.SwitchAssembly

open Finset SimpleGraph PathAbsorber

variable {V C I J : Type*} (G : SimpleGraph V)

abbrev Resource (G : SimpleGraph V) (C : Type*) := G.edgeSet ⊕ (V × C)

/-- Encode each palette resource as a physical edge of the augmented host. -/
def physical : Resource G C → Sym2 (V ⊕ C)
  | .inl e => e.val.map Sum.inl
  | .inr (v,c) => s(Sum.inl v,Sum.inr c)

variable [DecidableEq V] [DecidableEq C]

def prescribed [Fintype I] (ends : I × Bool ↪ V) (col : I → C) : Finset (V ⊕ C) :=
  univ.image (fun z => Sum.inl (ends z)) ∪ univ.image (fun i => Sum.inr (col i))

def box (S : Finset (V ⊕ C)) (e : Resource G C) : Prop := ∀ x ∈ physical G e, x ∈ S

def restricted (F : Finset (Sym2 (V ⊕ C))) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ s(Sum.inl x, Sum.inl y) ∈ F
  symm := ⟨fun x y h => ⟨h.1.symm,(Sym2.eq_swap : s(Sum.inl y,Sum.inl x) = s(Sum.inl x,Sum.inl y)) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

noncomputable instance (F : Finset (Sym2 (V ⊕ C))) : DecidableRel (restricted G F).Adj :=
  fun _ _ => Classical.propDecidable _

private theorem card_inject {X U : Type*} [DecidableEq U] (S : Finset X) (T : Finset U)
    (m : X → U) (inj : Function.Injective m) (sub : ∀ x ∈ S, m x ∈ T) : S.card ≤ T.card := by
  rw [← card_image_of_injective S inj]
  exact card_le_card (image_subset_iff.mpr sub)

variable [Fintype V] [Fintype C] [DecidableRel G.Adj]

structure Switch (P : V → Finset C) (old : Set (Resource G C)) (F : Finset (Sym2 (V ⊕ C)))
    (S : Finset (V ⊕ C)) (R : Set (Resource G C)) : Prop where
  located : ∀ e ∈ R, box G S e
  avoids : ∀ e ∈ R, physical G e ∉ F
  apart : Disjoint R old
  off : Decomposable (triangleSupport G) (allowedTriangle G (fun v => P v)) R
  on : Decomposable (triangleSupport G) (allowedTriangle G (fun v => P v)) (R ∪ old)

private theorem diagonal (u : V ⊕ C) (s : Finset (Sym2 (V ⊕ C))) (w : V ⊕ C) :
    w ∈ HostTrails.forbiddenNeighbors s u ↔ s(u,w) ∈ s := by
  simp [HostTrails.forbiddenNeighbors]

/-- Construct one switch, retain its physical support, and distinguish its
prescribed vertices and colors from freely chosen ones. -/
theorem local_switch [Fintype I] (P : V → Finset C) (ends : I × Bool ↪ V) (col : I → C)
    (old : Set G.edgeSet) (matching : Matches G old (Set.range ends))
    (requested : ∀ i b, col i ∈ P (ends (i,b)))
    (F : Finset (Sym2 (V ⊕ C))) (busy : Finset (V ⊕ C)) (k m d h : ℕ)
    (hk : 1 ≤ k) (maxdeg : ∀ v, G.degree v ≤ m)
    (degree : ∀ u, (HostTrails.forbiddenNeighbors F u).card ≤ d)
    (row : ∀ v, (P v)ᶜ.card ≤ h) (column : ∀ c, (univ.filter (fun v => c ∉ P v)).card ≤ h)
    (colorSpace : busy.card+Fintype.card I+(Fintype.card I*2)*(h+d)<Fintype.card C)
    (walkSpace : ∀ i, (2*k)*(busy.card+2*(h+d)+Fintype.card I*2+Fintype.card I*(2*k+2))*m^(2*k-1)+
      (2*k+1)*d*m^(2*k-1)+(2*k)*(2*k+1)*m^(2*k-1) <
      (G.finsetWalkLength (2*k+1) (ends (i,false)) (ends (i,true))).card) :
    ∃ (S : Finset (V ⊕ C)) (R : Set (Resource G C)),
      S.card ≤ Fintype.card I*(2*k+2)+Fintype.card I+1 ∧
      (∀ x ∈ S, x ∈ prescribed ends col ∨ x ∉ busy) ∧
      Switch G P (piece G old ends col) F S R := by
  classical
  let used (v : V) := univ.filter (fun c : C => s(Sum.inl v,Sum.inr c) ∈ F)
  let other (c : C) := univ.filter (fun v : V => s(Sum.inl v,Sum.inr c) ∈ F)
  have du (v : V) : (used v).card ≤ d := (card_inject _ _ Sum.inr Sum.inr_injective
    (fun c hc => (diagonal (Sum.inl v) F (Sum.inr c)).mpr (mem_filter.mp hc).2)).trans (degree _)
  have dc (c : C) : (other c).card ≤ d := (card_inject _ _ Sum.inl Sum.inl_injective
    (fun v hv => (diagonal (Sum.inr c) F (Sum.inl v)).mpr
      ((Sym2.eq_swap : s(Sum.inr c,Sum.inl v) = s(Sum.inl v,Sum.inr c)) ▸ (mem_filter.mp hv).2))).trans (degree _)
  let busyV := univ.filter (fun v : V => Sum.inl v ∈ busy)
  let busyC := univ.filter (fun c : C => Sum.inr c ∈ busy)
  have bv : busyV.card ≤ busy.card := card_inject _ _ Sum.inl Sum.inl_injective (fun _ hv => (mem_filter.mp hv).2)
  have bc : busyC.card ≤ busy.card := card_inject _ _ Sum.inr Sum.inr_injective (fun _ hc => (mem_filter.mp hc).2)
  let X := univ.image (fun t : I × Bool => ends t)
  let unavailable := busyC ∪ univ.image col
  have xsize : X.card ≤ Fintype.card I*2 := card_image_le.trans (by simp)
  have avsize : unavailable.card ≤ busy.card+Fintype.card I :=
    (card_union_le _ _).trans (Nat.add_le_add bc (card_image_le.trans (by simp)))
  obtain ⟨c₀,fresh,allowed⟩ := common_color X P used unavailable h d (fun v _ => row v)
    (fun v _ => du v) (lt_of_le_of_lt (Nat.add_le_add avsize (Nat.mul_le_mul_right _ xsize)) colorSpace)
  have diff (i : I) : col i ≠ c₀ := by
    rintro rfl
    exact fresh (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  have newC : Sum.inr c₀ ∉ busy := fun hv =>
    fresh (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hv⟩))
  have ep (t : I × Bool) : c₀ ∈ P (ends t) ∧ s(Sum.inl (ends t),Sum.inr c₀) ∉ F := by
    obtain ⟨ha,hb⟩ := allowed _ (mem_image_of_mem _ (mem_univ t))
    exact ⟨ha,fun hb' => hb (mem_filter.mpr ⟨mem_univ _,hb'⟩)⟩
  let bad (c : C) := univ.filter (fun v => c ∉ P v) ∪ other c
  let Z (i : I) := busyV ∪ (bad c₀ ∪ bad (col i))
  have bh (c : C) : (bad c).card ≤ h+d := (card_union_le _ _).trans (Nat.add_le_add (column c) (dc c))
  have zh (i : I) : (Z i).card ≤ busy.card+2*(h+d) := by
    apply (card_union_le _ _).trans (Nat.add_le_add bv _)
    have h := (card_union_le (bad c₀) (bad (col i))).trans (Nat.add_le_add (bh _) (bh _))
    omega
  have restrictedDegree (v : V) : (restricted G F).degree v ≤ d := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply (card_inject _ _ Sum.inl Sum.inl_injective _).trans (degree (Sum.inl v))
    intro w hw
    exact (diagonal _ F _).mpr (((restricted G F).mem_neighborFinset _ _).mp hw).2
  obtain ⟨pos,atEnds,paths,avoid⟩ := host_positions G (restricted G F) m d k hk ends Z maxdeg restrictedDegree
    (fun i => lt_of_le_of_lt (by gcongr; exact zh i) (walkSpace i))
  let S := univ.image (fun p : Positions I k => Sum.inl (pos p)) ∪
    insert (Sum.inr c₀) (univ.image (fun i => Sum.inr (col i)))
  have posMem (p : Positions I k) : Sum.inl (pos p) ∈ S := mem_union_left _ (mem_image_of_mem _ (mem_univ p))
  have cMem : Sum.inr c₀ ∈ S := mem_union_right _ (mem_insert_self _ _)
  have colMem (i : I) : Sum.inr (col i) ∈ S := mem_union_right _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
  have endEq : (fun t : I × Bool => pos (endPos k t)) = (fun t => ends t) :=
    funext (fun t => atEnds t.1 t.2)
  have isEnd (p : Positions I k) (epos : p.2.val = 0 ∨ p.2.val = 2*k+1) :
      ∃ b : Bool, p = endPos k (p.1,b) := by
    rcases epos with h | h
    · exact ⟨false,Prod.ext rfl (Fin.ext h)⟩
    · exact ⟨true,Prod.ext rfl (Fin.ext h)⟩
  have clean (p : Positions I k) (lo : 0 < p.2.val) (hi : p.2.val < 2*k+1) :
      Sum.inl (pos p) ∉ busy ∧
      (c₀ ∈ P (pos p) ∧ s(Sum.inl (pos p),Sum.inr c₀) ∉ F) ∧
      (col p.1 ∈ P (pos p) ∧ s(Sum.inl (pos p),Sum.inr (col p.1)) ∉ F) := by
    have out := avoid p lo hi
    simpa [Z,bad,other,busyV,not_or,and_assoc] using out
  have info (p : Positions I k) : c₀ ∈ P (pos p) ∧ col p.1 ∈ P (pos p) ∧ s(Sum.inl (pos p),Sum.inr c₀) ∉ F := by
    by_cases h : p.2.val = 0 ∨ p.2.val = 2*k+1
    · obtain ⟨b,hb⟩ := isEnd p h
      have eq : pos p = ends (p.1,b) := (congrArg pos hb).trans (atEnds _ _)
      rw [eq]
      exact ⟨(ep _).1,requested _ _,(ep _).2⟩
    · have t := clean p (by omega) (by have := p.2.isLt; omega)
      exact ⟨t.2.1.1,t.2.2.1,t.2.1.2⟩
  let excluded : Set (Resource G C) := {e | physical G e ∈ F ∨ ¬ box G S e}
  have incident (a b : V ⊕ C) (ha : a ∈ S) (hb : b ∈ S) : ∀ x ∈ s(a,b), x ∈ S := by
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact ha
    · exact hb
  have edgeFree (i : I) (j : Fin (2*k+1)) (e : G.edgeSet)
      (eq : e.val = s(pos (i,j.castSucc),pos (i,j.succ))) : Sum.inl e ∉ excluded := by
    have proj : physical G (Sum.inl e : Resource G C) = s(Sum.inl (pos (i,j.castSucc)),Sum.inl (pos (i,j.succ))) := by
      simp [physical,eq]
    have path := paths i j
    intro hit
    change physical G (.inl e) ∈ F ∨ ¬box G S (.inl e) at hit
    rcases hit with a | b
    · exact path.2 (show (restricted G F).Adj _ _ from ⟨path.1,proj ▸ a⟩)
    · apply b
      change ∀ x ∈ physical G (.inl e : Resource G C), x ∈ S
      rw [proj]
      exact incident _ _ (posMem _) (posMem _)
  have incFree (p : Positions I k) (c : C) (hc : Sum.inr c ∈ S)
      (hf : s(Sum.inl (pos p),Sum.inr c) ∉ F) : Sum.inr (pos p,c) ∉ excluded :=
    fun hit => hit.elim hf (fun h => h (incident _ _ (posMem _) hc))
  have mt : Matches G old (Set.range (fun t => pos (endPos k t))) := by rw [endEq]; exact matching
  obtain ⟨R,apart,rest⟩ := absorb_paths G (fun v => (P v : Set C)) k hk pos
    (fun i j => (paths i j).1) old mt c₀ col diff (fun p => ⟨(info p).1,(info p).2.1⟩) excluded
    edgeFree (fun p => incFree p c₀ cMem (info p).2.2)
    (fun p lo hi => incFree p _ (colMem _) (clean p lo hi).2.2.2)
  rw [endEq] at rest
  refine ⟨S,R,?_,?_,⟨?_,?_,rest.1,rest.2.1,rest.2.2⟩⟩
  · have vsize : (univ.image (fun p : Positions I k => Sum.inl (β := C) (pos p))).card ≤ Fintype.card I*(2*k+2) :=
      card_image_le.trans (by simp [Positions])
    have cs : (univ.image (fun i => Sum.inr (α := V) (col i))).card ≤ Fintype.card I := card_image_le.trans (by simp)
    apply (card_union_le _ _).trans
    have ins := card_insert_le (Sum.inr c₀) (univ.image (fun i => Sum.inr (α := V) (col i)))
    omega
  · intro x hx
    rcases mem_union.mp hx with left | right
    · obtain ⟨p,_,rfl⟩ := mem_image.mp left
      by_cases e : p.2.val = 0 ∨ p.2.val = 2*k+1
      · obtain ⟨b,hb⟩ := isEnd p e
        have eq := (congrArg pos hb).trans (atEnds _ _)
        exact Or.inl (eq ▸ mem_union_left _ (mem_image_of_mem _ (mem_univ (p.1,b))))
      · exact Or.inr (clean p (by omega) (by have := p.2.isLt; omega)).1
    · rcases mem_insert.mp right with rfl | h
      · exact Or.inr newC
      · exact Or.inl (mem_union_right _ h)
  · intro e he
    by_contra hb
    exact Set.disjoint_left.mp apart he (Or.inr hb)
  · intro e he hh
    exact Set.disjoint_left.mp apart he (Or.inl hh)

/-- A listed piece in the form used by the odd-path interchange. Each color
occurrence has a pair of distinct original vertices. -/
structure Paired (P : V → Finset C) where
  pairs : ℕ
  ends : Fin pairs × Bool ↪ V
  col : Fin pairs → C
  old : Set G.edgeSet
  matching : Matches G old (Set.range ends)
  requested : ∀ i b, col i ∈ P (ends (i,b))

def Paired.edges {P : V → Finset C} (f : Paired G P) := piece G f.old f.ends f.col

def clique {U : Type*} [DecidableEq U] (S : Finset U) : Finset (Sym2 U) :=
  (S ×ˢ S).image (fun p => s(p.1,p.2))

private theorem clique_pair {U : Type*} [DecidableEq U] {S : Finset U} {u v : U} :
    s(u,v) ∈ clique S ↔ u ∈ S ∧ v ∈ S := by
  constructor
  · rintro h
    obtain ⟨⟨x,y⟩,hxy,eq⟩ := mem_image.mp h
    have mem := mem_product.mp hxy
    rcases Sym2.eq_iff.mp eq with h | h
    · exact ⟨h.1 ▸ mem.1,h.2 ▸ mem.2⟩
    · exact ⟨h.2 ▸ mem.2,h.1 ▸ mem.1⟩
  · rintro ⟨hu,hv⟩
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩

private theorem in_clique {U : Type*} [DecidableEq U] (S : Finset U) (e : Sym2 U)
    (loc : ∀ v ∈ e, v ∈ S) : e ∈ clique S := by
  induction e using Sym2.inductionOn with
  | _ u v => exact clique_pair.mpr ⟨loc _ (Sym2.mem_mk_left _ _),loc _ (Sym2.mem_mk_right _ _)⟩

/-- Block all pairs of vertices jointly reserved by any earlier switch. This
contains every earlier switch edge and supports a bound at every vertex. -/
def occupied {U : Type*} [DecidableEq U] (F : Finset (Sym2 U)) (s : Finset J) (S : J → Finset U) :=
  F ∪ s.biUnion (fun j => clique (S j))

theorem occupied_bound {U : Type*} [Fintype U] [DecidableEq U] [DecidableEq J]
    (F : Finset (Sym2 U)) (s : Finset J) (S fixed : J → Finset U) (d p q K : ℕ)
    (initial : ∀ x, (HostTrails.forbiddenNeighbors F x).card ≤ d)
    (pre : ∀ x, (s.filter (fun j => x ∈ fixed j)).card ≤ p)
    (load : ∀ x, (s.filter (fun j => x ∈ S j \ fixed j)).card ≤ q)
    (small : ∀ j ∈ s, (S j).card ≤ K) (x : U) :
    (HostTrails.forbiddenNeighbors (occupied F s S) x).card ≤ d+K*(p+q) := by
  classical
  let touch := s.filter (fun j => x ∈ S j)
  have sub : touch ⊆ (s.filter (fun j => x ∈ fixed j)) ∪ (s.filter (fun j => x ∈ S j \ fixed j)) := by
    intro j hj
    obtain ⟨hj,hx⟩ := mem_filter.mp hj
    by_cases hf : x ∈ fixed j
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,hf⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,mem_sdiff.mpr ⟨hx,hf⟩⟩)
  have counts := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (pre x) (load x)))
  have coverage : HostTrails.forbiddenNeighbors (occupied F s S) x ⊆
      HostTrails.forbiddenNeighbors F x ∪ touch.biUnion S := by
    intro y hy
    rcases mem_union.mp (mem_filter.mp hy).2 with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · obtain ⟨j,hj,hxy⟩ := mem_biUnion.mp h
      have hv := clique_pair.mp hxy
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,hv.1⟩,hv.2⟩)
  apply (card_le_card coverage).trans ((card_union_le _ _).trans (Nat.add_le_add (initial x) _))
  exact (card_biUnion_le_card_mul touch S K (fun j hj => small j (mem_filter.mp hj).1)).trans
    (by simpa only [Nat.mul_comm K] using Nat.mul_le_mul_right K counts)

private theorem busy_bound {U : Type*} [Fintype U] [DecidableEq U] (s : Finset J) (free : J → Finset U)
    (q K : ℕ) (hq : 0<q) (small : ∀ j ∈ s, (free j).card ≤ K) :
    (univ.filter (fun x => q ≤ (s.filter (fun j => x ∈ free j)).card)).card ≤ K*s.card/q := by
  classical
  let busy := univ.filter (fun x => q ≤ (s.filter (fun j => x ∈ free j)).card)
  apply (Nat.le_div_iff_mul_le hq).mpr
  calc
    busy.card*q = ∑ _x ∈ busy, q := by simp
    _ ≤ ∑ x ∈ busy, (s.filter (fun j => x ∈ free j)).card := sum_le_sum (fun x hx => (mem_filter.mp hx).2)
    _ ≤ ∑ x : U, (s.filter (fun j => x ∈ free j)).card := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ j ∈ s, (free j).card := by
      simp only [card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simp
    _ ≤ ∑ _j ∈ s, K := sum_le_sum small
    _ = _ := by simp [Nat.mul_comm]

structure Packing (P : V → Finset C) (f : J → Paired G P) (F : Finset (Sym2 (V ⊕ C)))
    (q K : ℕ) (s : Finset J) (S : J → Finset (V ⊕ C)) (R : J → Set (Resource G C)) : Prop where
  localSwitch : ∀ j ∈ s, Switch G P ((f j).edges G) F (S j) (R j)
  small : ∀ j ∈ s, (S j).card ≤ K
  disjoint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (R i) (R j)
  load : ∀ x, (s.filter (fun j => x ∈ S j \ prescribed (f j).ends (f j).col)).card ≤ q

/-- Construct all local switches in one host. Previous switches are avoided on
actual edges, including all palette incidences. The support bound pays for
every incidence of each new vertex and of the new common color. -/
theorem pack [DecidableEq J] (P : V → Finset C) (pieces : Finset J) (f : J → Paired G P)
    (F : Finset (Sym2 (V ⊕ C))) (q K p k m h d : ℕ)
    (hq : 0 < q) (hk : 1 ≤ k) (maxdeg : ∀ v, G.degree v ≤ m)
    (degree : ∀ x, (HostTrails.forbiddenNeighbors F x).card ≤ d)
    (row : ∀ v, (P v)ᶜ.card ≤ h) (column : ∀ c, (univ.filter (fun v => c ∉ P v)).card ≤ h)
    (size : ∀ j ∈ pieces, (f j).pairs*(2*k+2)+(f j).pairs+1 ≤ K)
    (pre : ∀ x, (pieces.filter (fun j => x ∈ prescribed (f j).ends (f j).col)).card ≤ p)
    (colors : ∀ j ∈ pieces, K*pieces.card/q+(f j).pairs+((f j).pairs*2)*(h+(d+K*(p+q))) < Fintype.card C)
    (walks : ∀ j ∈ pieces, ∀ i : Fin (f j).pairs,
      (2*k)*(K*pieces.card/q+2*(h+(d+K*(p+q)))+(f j).pairs*2+(f j).pairs*(2*k+2))*m^(2*k-1)+
      (2*k+1)*(d+K*(p+q))*m^(2*k-1)+(2*k)*(2*k+1)*m^(2*k-1) <
      (G.finsetWalkLength (2*k+1) ((f j).ends (i,false)) ((f j).ends (i,true))).card) :
    ∃ S R, Packing G P f F q K pieces S R ∧
      ∀ x, (HostTrails.forbiddenNeighbors (occupied F pieces S) x).card ≤ d+K*(p+q) := by
  classical
  let fixed (j : J) := prescribed (f j).ends (f j).col
  have build (s : Finset J) (sub : s ⊆ pieces) : ∃ S R, Packing G P f F q K s S R := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => ∅,fun _ => ∅,?_⟩
      constructor <;> simp
    | @insert a s fresh ih =>
      have si := (subset_insert a s).trans sub
      have ha := sub (mem_insert_self a s)
      obtain ⟨S,R,old⟩ := ih si
      let free (j : J) := S j \ fixed j
      let busy := univ.filter (fun x => q ≤ (s.filter (fun j => x ∈ free j)).card)
      have low : busy.card ≤ K*pieces.card/q := (busy_bound s free q K hq (fun j hj =>
        (card_le_card sdiff_subset).trans (old.small j hj))).trans
        (Nat.div_le_div_right (Nat.mul_le_mul_left K (card_le_card si)))
      have ends (x : V ⊕ C) := (card_le_card (filter_subset_filter (fun j => x ∈ fixed j) si)).trans (pre x)
      have deg := occupied_bound F s S fixed d p q K degree ends old.load old.small
      have colorSpace := colors a ha
      have walkSpace := walks a ha
      obtain ⟨W,T,sz,clear,sw⟩ := local_switch G P (f a).ends (f a).col (f a).old (f a).matching
        (f a).requested (occupied F s S) busy k m (d+K*(p+q)) h hk maxdeg deg row column
        (by simp only [Fintype.card_fin]; omega)
        (fun i => by simp only [Fintype.card_fin]; apply lt_of_le_of_lt _ (walkSpace i); gcongr)
      have cap : W.card ≤ K := (by simpa only [Fintype.card_fin] using sz : W.card ≤ _).trans (size a ha)
      have kept : Switch G P ((f a).edges G) F W T := ⟨sw.located,fun e he hf =>
        sw.avoids e he (mem_union_left _ hf),sw.apart,sw.off,sw.on⟩
      have apart (j : J) (hj : j ∈ s) : Disjoint T (R j) := by
        apply Set.disjoint_left.mpr
        intro e he hr
        exact sw.avoids e he (mem_union_right _ (mem_biUnion.mpr
          ⟨j,hj,in_clique _ _ ((old.localSwitch j hj).located e hr)⟩))
      let sn (j : J) := if j=a then W else S j
      let rn (j : J) := if j=a then T else R j
      have snew : sn a = W := by simp [sn]
      have rnew : rn a = T := by simp [rn]
      have sp (j : J) (hj : j ∈ s) : sn j = S j := by
        have ne : j ≠ a := fun h => fresh (h ▸ hj)
        simp [sn,ne]
      have rp (j : J) (hj : j ∈ s) : rn j = R j := by
        have ne : j ≠ a := fun h => fresh (h ▸ hj)
        simp [rn,ne]
      refine ⟨sn,rn,?_⟩
      constructor
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · simpa only [snew,rnew] using kept
        · simpa only [sp j hj,rp j hj] using old.localSwitch j hj
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · simpa only [snew] using cap
        · simpa only [sp j hj] using old.small j hj
      · intro i hi j hj ne
        rcases mem_insert.mp hi with rfl | hi
        · have hj := (mem_insert.mp hj).resolve_left ne.symm
          simpa only [rnew,rp j hj] using apart j hj
        · rcases mem_insert.mp hj with rfl | hj
          · have iOld := (mem_insert.mp hi).resolve_left ne
            simpa only [rnew,rp i iOld] using (apart i iOld).symm
          · simpa only [rp i hi,rp j hj] using old.disjoint i hi j hj ne
      · intro x
        have same : s.filter (fun j => x ∈ sn j \ fixed j) = s.filter (fun j => x ∈ free j) := by
          apply filter_congr
          intro j hj
          simp only [sp j hj,free]
        change ((insert a s).filter (fun j => x ∈ sn j \ fixed j)).card ≤ q
        rw [filter_insert,same,snew]
        split_ifs with hit
        · obtain ⟨mem,privateTo⟩ := mem_sdiff.mp hit
          have clearBusy := (clear x mem).resolve_left privateTo
          have below : (s.filter (fun j => x ∈ free j)).card < q := by
            by_contra! high
            exact clearBusy (mem_filter.mpr ⟨mem_univ _,high⟩)
          exact (card_insert_le _ _).trans (by omega)
        · exact old.load x
  obtain ⟨S,R,out⟩ := build pieces Subset.rfl
  exact ⟨S,R,out,occupied_bound F pieces S fixed d p q K degree pre out.load out.small⟩

omit [Fintype V] [Fintype C] [DecidableRel G.Adj] in
/-- A simultaneous packing refines every routed family of pieces into
allowed triangles on the union of the actual switch edges and remainder. -/
theorem Packing.absorb [Fintype J] {P : V → Finset C} {f : J → Paired G P}
    {F : Finset (Sym2 (V ⊕ C))} {q K : ℕ} {S : J → Finset (V ⊕ C)} {R : J → Set (Resource G C)}
    (packed : Packing G P f F q K univ S R) (X A : Set (Resource G C))
    (reserved : ∀ e ∈ A ∪ X, physical G e ∈ F) (balanced : Set (Resource G C) → Prop)
    (route : ∀ Y ⊆ X, balanced Y → ∃ active : J → Prop, ExactCover (fun j => (f j).edges G) active (A ∪ Y)) :
    ∀ Y ⊆ X, balanced Y → Decomposable (triangleSupport G) (allowedTriangle G (fun v => P v))
      (((⋃ j, R j) ∪ A) ∪ Y) := by
  have bases : ExactCover R (fun _ => True) (⋃ j, R j) := by
    refine ⟨fun j _ => Set.subset_iUnion R j,?_⟩
    intro e he
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp he
    refine ⟨j,⟨trivial,hj⟩,?_⟩
    rintro i ⟨_,hi⟩
    by_contra ne
    exact Set.disjoint_left.mp (packed.disjoint i (mem_univ _) j (mem_univ _) ne) hi hj
  have clear : Disjoint (⋃ j, R j) (A ∪ X) := by
    apply Set.disjoint_left.mpr
    intro e he ha
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp he
    exact (packed.localSwitch j (mem_univ _)).avoids e hj (reserved e ha)
  exact absorb_by_local_switches R (fun j => (f j).edges G) bases clear
    (fun j => (packed.localSwitch j (mem_univ _)).off) (fun j => (packed.localSwitch j (mem_univ _)).on) route

/-- A cyclic traversal in the order color, original, original. The permutation
gives the next color occurrence. Two occurrences may carry the same color. -/
structure Circuit (P : V → Finset C) where
  size : ℕ
  originals : Fin size × Bool ↪ V
  color : Fin size → C
  next : Equiv.Perm (Fin size)
  adjacent : ∀ i, G.Adj (originals (i,false)) (originals (i,true))
  startColor : ∀ i, color i ∈ P (originals (i,false))
  endColor : ∀ i, color (next i) ∈ P (originals (i,true))

namespace Circuit

omit [DecidableEq V] [DecidableEq C] [Fintype V] [Fintype C] [DecidableRel G.Adj]

variable {P : V → Finset C} (c : Circuit G P)

def originalEdge (i : Fin c.size) : G.edgeSet :=
  ⟨s(c.originals (i,false),c.originals (i,true)),c.adjacent i⟩

def pairEnds : Fin c.size × Bool ↪ V where
  toFun t := if t.2 then c.originals (c.next.symm t.1,true) else c.originals (t.1,false)
  inj' := by
    rintro ⟨i,b⟩ ⟨j,d⟩ eq
    cases b <;> cases d <;> simp at eq ⊢ <;> exact eq

@[simp] theorem pair_false (i : Fin c.size) : c.pairEnds G (i,false) = c.originals (i,false) := rfl
@[simp] theorem pair_true (i : Fin c.size) : c.pairEnds G (i,true) = c.originals (c.next.symm i,true) := rfl

theorem range_pairEnds : Set.range (c.pairEnds G) = Set.range c.originals := by
  ext v
  constructor
  · rintro ⟨⟨i,b⟩,rfl⟩
    cases b
    · exact ⟨(i,false),rfl⟩
    · exact ⟨(c.next.symm i,true),rfl⟩
  · rintro ⟨⟨i,b⟩,rfl⟩
    cases b
    · exact ⟨(i,false),rfl⟩
    · refine ⟨(c.next i,true),?_⟩
      rw [pair_true,Equiv.symm_apply_apply]

theorem matching : Matches G (Set.range (c.originalEdge G)) (Set.range (c.pairEnds G)) := by
  rw [c.range_pairEnds G]
  have endpoints (i : Fin c.size) (v : V) :
      v ∈ (c.originalEdge G i).val ↔ ∃ b : Bool, c.originals (i,b) = v := by
    change v ∈ s(c.originals (i,false),c.originals (i,true)) ↔ _
    rw [Sym2.mem_iff]
    constructor
    · rintro (eq | eq)
      · exact ⟨false,eq.symm⟩
      · exact ⟨true,eq.symm⟩
    · rintro ⟨b,eq⟩
      cases b
      · exact Or.inl eq.symm
      · exact Or.inr eq.symm
  constructor
  · rintro _ ⟨i,rfl⟩ v hv
    obtain ⟨b,eq⟩ := (endpoints i v).mp hv
    exact ⟨(i,b),eq⟩
  · rintro _ ⟨⟨i,b⟩,rfl⟩
    refine ⟨_,⟨⟨i,rfl⟩,(endpoints i _).mpr ⟨b,rfl⟩⟩,?_⟩
    rintro _ ⟨⟨j,rfl⟩,hit⟩
    obtain ⟨d,eq⟩ := (endpoints j _).mp hit
    exact congrArg (c.originalEdge G) (congrArg Prod.fst (c.originals.injective eq))

def paired : Paired G P where
  pairs := c.size
  ends := c.pairEnds G
  col := c.color
  old := Set.range (c.originalEdge G)
  matching := c.matching G
  requested i b := by
    cases b
    · exact c.startColor i
    · simpa only [pair_true,Equiv.apply_symm_apply] using c.endColor (c.next.symm i)

/-- Read the physical edge set directly from the triples of a cyclic traversal. -/
def physicalEdges : Set (Sym2 (V ⊕ C)) :=
  {e | ∃ i, e = s(Sum.inr (c.color i),Sum.inl (c.originals (i,false))) ∨
    e = s(Sum.inl (c.originals (i,false)),Sum.inl (c.originals (i,true))) ∨
    e = s(Sum.inl (c.originals (i,true)),Sum.inr (c.color (c.next i)))}

theorem edges_eq : physical G '' ((c.paired G).edges G) = c.physicalEdges G := by
  ext e
  constructor
  · rintro ⟨r,hr,rfl⟩
    cases r with
    | inl a =>
      obtain ⟨i,rfl⟩ := hr
      exact ⟨i,Or.inr (Or.inl rfl)⟩
    | inr x =>
      obtain ⟨i,b,ev,ec⟩ := hr
      change Fin c.size at i
      rcases x with ⟨v,color⟩
      dsimp at ev ec
      subst v color
      cases b
      · exact ⟨i,Or.inl Sym2.eq_swap⟩
      · refine ⟨c.next.symm i,Or.inr (Or.inr ?_)⟩
        change s(Sum.inl (c.originals (c.next.symm i,true)),Sum.inr (c.color i)) = _
        rw [Equiv.apply_symm_apply]
  · rintro ⟨i,h | h | h⟩
    · refine ⟨.inr (c.originals (i,false),c.color i),⟨i,false,rfl,rfl⟩,?_⟩
      exact Sym2.eq_swap.trans h.symm
    · exact ⟨.inl (c.originalEdge G i),⟨i,rfl⟩,h.symm⟩
    · refine ⟨.inr (c.originals (i,true),c.color (c.next i)),⟨c.next i,true,?_,rfl⟩,h.symm⟩
      change c.originals (c.next.symm (c.next i),true) = c.originals (i,true)
      rw [Equiv.symm_apply_apply]

end Circuit

/-- The host-trail bound supplies the prescribed switch charge whenever every
named vertex of the traversal occurs on one of its replacement arcs. -/
theorem prescribed_from_trails {U E : Type*} [DecidableEq U] [DecidableEq E] [Fintype J]
    (arcs : Finset E) (r : E → HostTrails.Kind U) (xs : E → List U) (pieceArcs : J → Finset E)
    (fixed : J → Finset U) (b q : ℕ)
    (covered : ∀ j x, x ∈ fixed j → ∃ i ∈ arcs, i ∈ pieceArcs j ∧ x ∈ HostTrails.vertices (r i) (xs i))
    (frequency : ∀ i, (univ.filter (fun j => i ∈ pieceArcs j)).card ≤ 4)
    (ends : ∀ x, (arcs.filter (fun i => x ∈ HostTrails.ends (r i))).card ≤ b)
    (load : ∀ x, (arcs.filter (fun i => x ∈ xs i)).card ≤ q) (x : U) :
    (univ.filter (fun j => x ∈ fixed j)).card ≤ 4*(b+q) := by
  classical
  let relevant := arcs.filter (fun i => x ∈ HostTrails.vertices (r i) (xs i))
  let uses (i : E) := univ.filter (fun j => i ∈ pieceArcs j)
  have sub : univ.filter (fun j => x ∈ fixed j) ⊆ relevant.biUnion uses := by
    intro j hj
    obtain ⟨i,hi,part,inc⟩ := covered j x (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,inc⟩,mem_filter.mpr ⟨mem_univ _,part⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le).trans
    (HostTrails.listed_incidence arcs r xs pieceArcs b q frequency ends load x))

/-- Refining formal arcs to disjoint sets of physical edges preserves the
unique part containing each edge of the selected decomposition. -/
theorem expand_cover {A U : Type*} (parts : J → Set A) (use : J → Prop) (base : Set A)
    (rep : A → Set U) (cover : ExactCover parts use base)
    (apart : ∀ i ∈ base, ∀ j ∈ base, i ≠ j → Disjoint (rep i) (rep j)) :
    ExactCover (fun j => {x | ∃ a ∈ parts j, x ∈ rep a}) use {x | ∃ a ∈ base, x ∈ rep a} := by
  refine ⟨?_,?_⟩
  · rintro j hj x ⟨a,ha,hx⟩
    exact ⟨a,cover.1 j hj ha,hx⟩
  · rintro x ⟨a,ha,hx⟩
    obtain ⟨j,⟨used,hj⟩,unique⟩ := cover.2 a ha
    refine ⟨j,⟨used,a,hj,hx⟩,?_⟩
    rintro j' ⟨used',a',hj',hx'⟩
    have eq : a'=a := by
      by_contra ne
      exact Set.disjoint_left.mp (apart a' (cover.1 j' used' hj') a ha ne) hx' hx
    exact unique j' ⟨used',eq ▸ hj'⟩

def replacement {U E T : Type*} (r : E → HostTrails.Kind U) (xs : E → List U) (edge : T → Sym2 U) :
    E ⊕ T → Set (Sym2 U)
  | .inl i => {e | e ∈ HostTrails.edges (r i).src (xs i) (r i).dst}
  | .inr t => {edge t}

def lifted {E T : Type*} (arcs : Finset E) (lift : Set T) : Set (E ⊕ T) :=
  Sum.elim (fun i => i ∈ arcs) lift

/-- Send an exact cover of the selected formal arcs through the shared host
trail assignment. Distinct old alternatives need only have distinct physical
edges within this particular lift. -/
theorem host_cover {U E T : Type*} [DecidableEq U] [DecidableEq E] [Fintype J]
    (H : SimpleGraph U) {A B C : Finset U} {r : E → HostTrails.Kind U} {xs : E → List U}
    {pieceArcs : J → Finset E} {arcs : Finset E} {q : ℕ} {F : Finset (Sym2 U)}
    (layout : HostTrails.Layout H A B C r pieceArcs F q arcs xs)
    (edge : T → Sym2 U) (lift : Set T) (inj : Set.InjOn edge lift) (old : ∀ t ∈ lift, edge t ∈ F)
    (parts : J → Set (E ⊕ T)) (active : J → Prop)
    (cover : ExactCover parts active (lifted arcs lift)) :
    ExactCover (fun j => {x | ∃ a ∈ parts j, x ∈ replacement r xs edge a}) active
      ((HostTrails.usedEdges r xs arcs : Set (Sym2 U)) ∪ edge '' lift) := by
  classical
  let rep := replacement r xs edge
  have mixed (i : E) (hi : i ∈ arcs) (t : T) (ht : t ∈ lift) : Disjoint (rep (.inl i)) (rep (.inr t)) := by
    apply Set.disjoint_left.mpr
    intro e he eq
    have eq : e = edge t := eq
    exact layout.initial i hi e he (eq ▸ old t ht)
  have apart (a : E ⊕ T) (ha : a ∈ lifted arcs lift) (b : E ⊕ T)
      (hb : b ∈ lifted arcs lift) (ne : a ≠ b) : Disjoint (rep a) (rep b) := by
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        apply Set.disjoint_left.mpr
        intro e he he'
        exact disjoint_left.mp (layout.apart _ ha _ hb (fun hij => ne (congrArg Sum.inl hij)))
          (List.mem_toFinset.mpr he) (List.mem_toFinset.mpr he')
      | inr t => exact mixed i ha t hb
    | inr t =>
      cases b with
      | inl j => exact (mixed j hb t ha).symm
      | inr u =>
        apply Set.disjoint_left.mpr
        intro e h1 h2
        have left : e=edge t := h1
        have right : e=edge u := h2
        exact ne (congrArg Sum.inr (inj ha hb (left.symm.trans right)))
  have out := expand_cover parts active _ rep cover apart
  have eq : {x | ∃ a ∈ lifted arcs lift, x ∈ rep a} =
      (HostTrails.usedEdges r xs arcs : Set (Sym2 U)) ∪ edge '' lift := by
    ext e
    constructor
    · rintro ⟨i,hi,he⟩
      cases i with
      | inl i => exact Or.inl (mem_biUnion.mpr ⟨i,hi,List.mem_toFinset.mpr he⟩)
      | inr t => exact Or.inr ⟨t,hi,(show e=edge t from he).symm⟩
    · rintro (h | ⟨t,ht,rfl⟩)
      · obtain ⟨i,hi,he⟩ := mem_biUnion.mp h
        exact ⟨.inl i,hi,List.mem_toFinset.mp he⟩
      · exact ⟨.inr t,ht,rfl⟩
  exact eq ▸ out

omit [DecidableEq V] [DecidableEq C] [Fintype V] [Fintype C] [DecidableRel G.Adj] in
theorem physical_injective : Function.Injective (physical (C := C) G) := by
  rintro (a | ⟨v,c⟩) (b | ⟨w,d⟩) h
  · apply congrArg Sum.inl
    apply Subtype.ext
    apply Sym2.ext
    intro v
    have hh := congrArg (fun z => Sum.inl v ∈ z) h
    simpa [physical,Sym2.mem_map] using Iff.of_eq hh
  · have bad : Sum.inr d ∈ physical G (.inl a : Resource G C) := h ▸ Sym2.mem_mk_right _ _
    simp [physical,Sym2.mem_map] at bad
  · have bad : Sum.inr c ∈ physical G (.inl b : Resource G C) := h ▸ Sym2.mem_mk_right _ _
    simp [physical,Sym2.mem_map] at bad
  · change s(Sum.inl v,Sum.inr c) = s(Sum.inl w,Sum.inr d) at h
    simpa using h

omit [DecidableEq V] [DecidableEq C] [Fintype V] [Fintype C] [DecidableRel G.Adj] in
/-- The concrete physical cover of the routed circuits is also the resource
cover required by the palette triangle-switch theorem. -/
theorem resource_cover {P : V → Finset C} (f : J → Circuit G P) (active : J → Prop)
    (D : Set (Resource G C)) (cover : ExactCover (fun j => (f j).physicalEdges G) active (physical G '' D)) :
    ExactCover (fun j => ((f j).paired G).edges G) active D := by
  have eq (j : J) (e : Resource G C) : physical G e ∈ (f j).physicalEdges G ↔ e ∈ ((f j).paired G).edges G := by
    rw [← (f j).edges_eq G]
    exact (physical_injective G).mem_set_image
  constructor
  · intro j hj e he
    exact (physical_injective G).mem_set_image.mp (cover.1 j hj ((eq j e).mpr he))
  · intro e he
    obtain ⟨j,⟨used,hit⟩,unique⟩ := cover.2 (physical G e) (Set.mem_image_of_mem _ he)
    exact ⟨j,⟨used,(eq j e).mp hit⟩,fun t h => unique t ⟨h.1,(eq t e).mpr h.2⟩⟩

omit [Fintype V] [Fintype C] [DecidableRel G.Adj] in
/-- Every prescribed vertex or color in a circuit belongs to two distinct
physical edges of that circuit. Thus a single old edge cannot be its only
occurrence when the replacements are charged. -/
theorem Circuit.two_incident {P : V → Finset C} (c : Circuit G P) (x : V ⊕ C)
    (hit : x ∈ prescribed (c.pairEnds G) c.color) :
    ∃ e ∈ c.physicalEdges G, ∃ d ∈ c.physicalEdges G, e ≠ d ∧ x ∈ e ∧ x ∈ d := by
  let a (i : Fin c.size) : V ⊕ C := Sum.inl (c.originals (i,false))
  let b (i : Fin c.size) : V ⊕ C := Sum.inl (c.originals (i,true))
  let z (i : Fin c.size) : V ⊕ C := Sum.inr (c.color i)
  have left (i : Fin c.size) : s(z i,a i) ∈ c.physicalEdges G := ⟨i,Or.inl rfl⟩
  have middle (i : Fin c.size) : s(a i,b i) ∈ c.physicalEdges G := ⟨i,Or.inr (Or.inl rfl)⟩
  have right (i : Fin c.size) : s(b i,z (c.next i)) ∈ c.physicalEdges G := ⟨i,Or.inr (Or.inr rfl)⟩
  rcases mem_union.mp hit with hv | hc
  · obtain ⟨⟨i,t⟩,_,rfl⟩ := mem_image.mp hv
    cases t
    · refine ⟨_,left i,_,middle i,?_,Sym2.mem_mk_right _ _,Sym2.mem_mk_left _ _⟩
      simp [a,b,z]
    · let i' := c.next.symm i
      refine ⟨_,middle i',_,right i',?_,Sym2.mem_mk_right _ _,Sym2.mem_mk_left _ _⟩
      simp [a,b,z]
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    let t := c.next.symm i
    have rt : s(b t,z i) ∈ c.physicalEdges G := by simpa [t] using right t
    refine ⟨_,left i,_,rt,?_,Sym2.mem_mk_left _ _,Sym2.mem_mk_right _ _⟩
    have distinct : c.originals (i,false) ≠ c.originals (t,true) := by
      intro h
      exact Bool.noConfusion (congrArg Prod.snd (c.originals.injective h))
    simp [a,b,z,distinct]

private theorem trail_vertex {U : Type*} [DecidableEq U] (r : HostTrails.Kind U) (xs : List U)
    {e : Sym2 U} (he : e ∈ HostTrails.edges r.src xs r.dst) {x : U} (hx : x ∈ e) :
    x ∈ HostTrails.vertices r xs := by
  have member (a b : U) (l : List U) (h : e ∈ HostTrails.edges a l b) : x=a ∨ x ∈ l ∨ x=b := by
    induction l generalizing a with
    | nil =>
      have eq : e=s(a,b) := by simpa [HostTrails.edges] using h
      have q := Sym2.mem_iff.mp (eq ▸ hx)
      aesop
    | cons w ws ih =>
      rcases List.mem_cons.mp h with eq | h
      · rcases Sym2.mem_iff.mp (eq ▸ hx) with eq | eq
        · exact Or.inl eq
        · exact Or.inr (Or.inl (List.mem_cons.mpr (Or.inl eq)))
      · rcases ih w h with eq | h | eq
        · exact Or.inr (Or.inl (List.mem_cons.mpr (Or.inl eq)))
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h))
        · exact Or.inr (Or.inr eq)
  rcases member _ _ _ he with ha | hm | hb <;> simp_all [HostTrails.vertices,HostTrails.ends]

open scoped Classical in
omit [Fintype V] [Fintype C] [DecidableRel G.Adj] in
/-- The piece charge follows from its physical replacement edge set, including
pieces with one old edge. The old edge is removed from the double incidence
witness, leaving an actual replacement trail covering the prescribed vertex. -/
theorem charge_from_replacements {E T : Type*} [DecidableEq E] [Fintype J] {P : V → Finset C}
    (f : J → Circuit G P) (arcs : Finset E) (r : E → HostTrails.Kind (V ⊕ C)) (xs : E → List (V ⊕ C))
    (listed : J → Finset E) (oneOld : J → Set T) (edge : T → Sym2 (V ⊕ C)) (b q : ℕ)
    (inArcs : ∀ j, listed j ⊆ arcs) (oldUnique : ∀ j, (oneOld j).Subsingleton)
    (realized : ∀ j, (f j).physicalEdges G ⊆
      {e | (∃ i ∈ listed j, e ∈ HostTrails.edges (r i).src (xs i) (r i).dst) ∨ e ∈ edge '' oneOld j})
    (frequency : ∀ i, (univ.filter (fun j => i ∈ listed j)).card ≤ 4)
    (ends : ∀ x : V ⊕ C, (arcs.filter (fun i => x ∈ HostTrails.ends (r i))).card ≤ b)
    (load : ∀ x : V ⊕ C, (arcs.filter (fun i => x ∈ xs i)).card ≤ q) (x : V ⊕ C) :
    (univ.filter (fun j => x ∈ prescribed ((f j).pairEnds G) (f j).color)).card ≤ 4*(b+q) := by
  refine prescribed_from_trails arcs r xs listed _ b q ?_ frequency ends (fun y => ?_) x
  case refine_2 =>
    apply LE.le.trans _ (load y)
    apply card_le_card
    intro i hi
    simpa only [mem_filter] using hi
  intro j v hv
  obtain ⟨e,he,d,hd,ne,ve,vd⟩ := (f j).two_incident G v hv
  rcases realized j he with ⟨i,hi,h⟩ | ⟨t,ht,eq⟩
  · exact ⟨i,inArcs j hi,hi,trail_vertex _ _ h ve⟩
  rcases realized j hd with ⟨i,hi,h⟩ | ⟨u,hu,eq'⟩
  · exact ⟨i,inArcs j hi,hi,trail_vertex _ _ h vd⟩
  exact (ne (eq.symm.trans ((congrArg edge (oldUnique j ht hu)).trans eq'))).elim

omit [Fintype V] [Fintype C] [DecidableRel G.Adj] in
/-- Assemble formal lifts, their realized cyclic traversals, and the packed
odd paths. This takes an exact cover on the *formal* arcs for each remainder,
and derives the triangle decomposition on the actual palette resources. -/
theorem absorb_lifts {E T : Type*} [DecidableEq E] [Fintype J] (P : V → Finset C)
    (H : SimpleGraph (V ⊕ C)) {A B colors : Finset (V ⊕ C)} {r : E → HostTrails.Kind (V ⊕ C)}
    {xs : E → List (V ⊕ C)} {listed : J → Finset E} {arcs : Finset E} {q : ℕ} {F : Finset (Sym2 (V ⊕ C))}
    (layout : HostTrails.Layout H A B colors r listed F q arcs xs) (edge : T → Sym2 (V ⊕ C))
    (part : J → Set (E ⊕ T)) (f : J → Circuit G P)
    (realized : ∀ j, (f j).physicalEdges G = {x | ∃ a ∈ part j, x ∈ replacement r xs edge a})
    (X Aux : Set (Resource G C)) (old : ∀ e ∈ X, physical G e ∈ F)
    (auxiliary : physical G '' Aux = (HostTrails.usedEdges r xs arcs : Set (Sym2 (V ⊕ C))))
    (balanced : Set (Resource G C) → Prop)
    (formal : ∀ Y ⊆ X, balanced Y → ∃ lift : Set T, ∃ active : J → Prop,
      Set.InjOn edge lift ∧ edge '' lift = physical G '' Y ∧ ExactCover part active (lifted arcs lift))
    {qs K : ℕ} {S : J → Finset (V ⊕ C)} {R : J → Set (Resource G C)}
    (packed : Packing G P (fun j => (f j).paired G) (F ∪ HostTrails.usedEdges r xs arcs) qs K univ S R) :
    ∀ Y ⊆ X, balanced Y → Decomposable (triangleSupport G) (allowedTriangle G (fun v => P v))
      (((⋃ j, R j) ∪ Aux) ∪ Y) := by
  refine packed.absorb G X Aux ?_ balanced ?_
  · rintro e (he | he)
    · apply mem_union_right
      change physical G e ∈ (HostTrails.usedEdges r xs arcs : Set _)
      rw [← auxiliary]
      exact Set.mem_image_of_mem _ he
    · exact mem_union_left _ (old e he)
  · intro Y small bal
    obtain ⟨lift,active,inj,liftEq,cov⟩ := formal Y small bal
    have kept (t : T) (ht : t ∈ lift) : edge t ∈ F := by
      obtain ⟨e,he,eq⟩ := (liftEq ▸ Set.mem_image_of_mem edge ht : edge t ∈ physical G '' Y)
      exact eq ▸ old e (small he)
    have routed := host_cover H layout edge lift inj kept part active cov
    have physicalParts : (fun j => (f j).physicalEdges G) = (fun j => {x | ∃ a ∈ part j, x ∈ replacement r xs edge a}) :=
      funext realized
    have tgt : physical G '' (Aux ∪ Y) =
        (HostTrails.usedEdges r xs arcs : Set (Sym2 (V ⊕ C))) ∪ edge '' lift := by
      rw [Set.image_union,auxiliary,liftEq]
    refine ⟨active,resource_cover G f active (Aux ∪ Y) ?_⟩
    rw [physicalParts,tgt]
    exact routed

end Overfull.SwitchAssembly
