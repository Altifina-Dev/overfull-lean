import Overfull.BipartiteRequests
import Overfull.FourContract
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Equitable pairs of incidences in the elementary suppression argument. -/

namespace Overfull.SuppressionPairs

open Finset
open scoped Classical

variable {E A B : Type*}

private theorem fiber_count (s : Finset E) (p : E→Prop) [DecidablePred p] :
    Fintype.card {e : s // p e.val}=(s.filter p).card := by
  classical
  let eq : {e : s // p e.val} ≃ s.filter p :=
    ⟨fun e => ⟨e.val.val,mem_filter.mpr ⟨e.val.property,e.property⟩⟩,
     fun e => ⟨⟨e.val,(mem_filter.mp e.property).1⟩,(mem_filter.mp e.property).2⟩,
     fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.card_congr eq).trans (Fintype.card_coe _)

private theorem coloring (s : Finset E) (l : E→A) (r : E→B) (P : ℕ)
    (low : ∀ a, (s.filter (fun e => l e=a)).card≤P+1)
    (high : ∀ b, (s.filter (fun e => r e=b)).card≤P+1) :
    ∃ c : E→Fin (P+1), ∀ e∈s, ∀ f∈s, c e=c f → (l e=l f ∨ r e=r f) → e=f := by
  classical
  let F := (s.image l) ⊕ (s.image r)
  let ll (e : s) : F := Sum.inl ⟨l e.val,mem_image_of_mem _ e.property⟩
  let rr (e : s) : F := Sum.inr ⟨r e.val,mem_image_of_mem _ e.property⟩
  have lc (x : F) : Fintype.card {e // ll e=x}≤P+1 := by
    cases x with
    | inl y =>
      have eq : {e : s // ll e = Sum.inl y} ≃ {e : s // l e.val = y.val} := Equiv.subtypeEquivRight fun _ =>
        ⟨fun h => congrArg Subtype.val (Sum.inl.inj h),fun h => congrArg Sum.inl (Subtype.ext h)⟩
      exact (Fintype.card_congr eq).le.trans ((fiber_count s (fun e => l e=y.val)).le.trans (low _))
    | inr y =>
      have : IsEmpty {e // ll e=Sum.inr y} := ⟨fun e => by cases e.property⟩
      simp
  have rc (x : F) : Fintype.card {e // rr e=x}≤P+1 := by
    cases x with
    | inr y =>
      have eq : {e : s // rr e = Sum.inr y} ≃ {e : s // r e.val = y.val} := Equiv.subtypeEquivRight fun _ =>
        ⟨fun h => congrArg Subtype.val (Sum.inr.inj h),fun h => congrArg Sum.inr (Subtype.ext h)⟩
      exact (Fintype.card_congr eq).le.trans ((fiber_count s (fun e => r e=y.val)).le.trans (high _))
    | inl y =>
      have : IsEmpty {e // rr e=Sum.inl y} := ⟨fun e => by cases e.property⟩
      simp
  obtain ⟨f,legal⟩ := Requests.bipartite_request_coloring ll rr (P+1) rfl lc rc
  let c (e : E) : Fin (P+1) := if he : e∈s then f ⟨e,he⟩ else 0
  refine ⟨c,?_⟩
  intro e he z hz eq pair
  apply congrArg Subtype.val (legal ⟨e,he⟩ ⟨z,hz⟩ (by simpa [c,he,hz] using eq) ?_)
  rcases pair with h|h
  · exact Or.inl (congrArg Sum.inl (Subtype.ext h))
  · exact Or.inr (congrArg Sum.inr (Subtype.ext h))

private theorem hits (s : Finset E) (f : E→A) (P : ℕ) (c : E→Fin (P+1)) (j : Fin (P+1))
    (proper : ∀ x∈s, ∀ y∈s, c x=c y → f x=f y → x=y)
    (a : A) (tight : (s.filter (fun e => f e=a)).card=P+1) :
    ∃ e∈s.filter (fun e => c e=j), f e=a := by
  classical
  let F := s.filter (fun e => f e=a)
  have inj : Set.InjOn c (F : Set E) := by
    intro x hx y hy h
    exact proper _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 h
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have all : F.image c=univ := eq_univ_of_card _ (by simpa only [card_image_of_injOn inj,Fintype.card_fin] using tight)
  have yes : j∈F.image c := all.symm ▸ mem_univ j
  obtain ⟨e,he,eq⟩ := mem_image.mp yes
  exact ⟨e,mem_filter.mpr ⟨(mem_filter.mp he).1,eq⟩,(mem_filter.mp he).2⟩

/-- For a large matching of requests there is at most one saturated
attribute value on each side. -/
private theorem one_saturated (s T : Finset E) (f : E→A) {P : ℕ}
    (order : s.card=2*P) (sub : T⊆s) (three : 2<T.card) (inj : Set.InjOn f (T : Set E))
    (hit : ∀ a, (s.filter (fun e => f e=a)).card=P → ∃ e∈T,f e=a) :
    ∃ v∈T, ∀ a, (s.filter (fun e => f e=a)).card=P → f v=a := by
  classical
  by_cases existsTight : ∃ a, (s.filter (fun e => f e=a)).card=P
  · obtain ⟨a,ha⟩ := existsTight
    obtain ⟨v,hv,fv⟩ := hit a ha
    refine ⟨v,hv,?_⟩
    intro b hb
    rw [fv]
    by_contra ne
    let A := s.filter (fun e => f e=a)
    let B := s.filter (fun e => f e=b)
    have dis : Disjoint A B := disjoint_left.mpr fun _ h k => ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)
    have full : A ∪ B=s := eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
      (by rw [card_union_of_disjoint dis,show A.card=P from ha,show B.card=P from hb,order]; omega)
    have image : T.image f ⊆ {a,b} := by
      rintro _ he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      rcases mem_union.mp (full.symm ▸ sub hx) with l|r
      · exact mem_insert.mpr (Or.inl (mem_filter.mp l).2)
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (mem_filter.mp r).2))
    have small := (card_le_card image).trans Finset.card_le_two
    rw [card_image_of_injOn inj] at small
    omega
  · obtain ⟨e,he⟩ := card_pos.mp (by omega : 0<T.card)
    exact ⟨e,he,fun a h => (existsTight ⟨a,h⟩).elim⟩

private theorem select_pair (s : Finset E) (l : E→A) (r : E→B) (P : ℕ)
    (order : s.card=2*(P+1)) (low : ∀ a, (s.filter (fun e => l e=a)).card≤P+1)
    (high : ∀ b, (s.filter (fun e => r e=b)).card≤P+1) :
    ∃ x∈s, ∃ y∈s, l x≠l y ∧ r x≠r y ∧
      (∀ a, (s.filter (fun e => l e=a)).card=P+1 → l x=a ∨ l y=a) ∧
      (∀ b, (s.filter (fun e => r e=b)).card=P+1 → r x=b ∨ r y=b) := by
  classical
  obtain ⟨c,proper⟩ := coloring s l r P low high
  have avg : ∃ j, 2≤(s.filter (fun e => c e=j)).card := by
    by_contra! h
    have small := sum_le_sum (s:=univ) (fun j _ => (show (s.filter (fun e => c e=j)).card≤1 by have := h j; omega))
    rw [←card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)] at small
    have small' : s.card≤P+1 := by simpa using small
    omega
  obtain ⟨j,hj⟩ := avg
  let T := s.filter (fun e => c e=j)
  have inj (x) (hx : x∈T) (y) (hy : y∈T) : l x=l y ∨ r x=r y → x=y :=
    proper x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have getL := hits s l P c j (fun x hx y hy h h' => proper x hx y hy h (Or.inl h'))
  have getR := hits s r P c j (fun x hx y hy h h' => proper x hx y hy h (Or.inr h'))
  have select : ∃ x∈T, ∃ y∈T, x≠y ∧
      (∀ a, (s.filter (fun e => l e=a)).card=P+1 → l x=a ∨ l y=a) ∧
      (∀ b, (s.filter (fun e => r e=b)).card=P+1 → r x=b ∨ r y=b) := by
    by_cases size : T.card≤2
    · obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1<T.card from hj)
      have all : {x,y}=T := eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
        (by simpa [ne] using size)
      have among (f : E→A) (a : A) (hit : ∃ e∈T,f e=a) : f x=a ∨ f y=a := by
        obtain ⟨e,he,eq⟩ := hit
        rw [←all] at he
        rcases mem_insert.mp he with rfl|h
        · exact Or.inl eq
        · exact Or.inr (mem_singleton.mp h ▸ eq)
      refine ⟨x,hx,y,hy,ne,fun a h => among l a (getL a h),?_⟩
      intro b h
      obtain ⟨e,he,eq⟩ := getR b h
      change e∈T at he
      rw [←all] at he
      rcases mem_insert.mp he with rfl|h
      · exact Or.inl eq
      · exact Or.inr (mem_singleton.mp h ▸ eq)
    · have sub : T⊆s := filter_subset _ _
      obtain ⟨x,hx,xall⟩ := one_saturated s T l order sub (by omega)
        (fun _ hu _ hv eq => inj _ hu _ hv (Or.inl eq)) getL
      obtain ⟨z,hz,zall⟩ := one_saturated s T r order sub (by omega)
        (fun _ hu _ hv eq => inj _ hu _ hv (Or.inr eq)) getR
      by_cases eq : x=z
      · subst z
        obtain ⟨y,hy,ne⟩ := exists_mem_ne (show 1<T.card by omega) x
        exact ⟨x,hx,y,hy,ne.symm,fun a h => Or.inl (xall a h),fun b h => Or.inl (zall b h)⟩
      · exact ⟨x,hx,z,hz,eq,fun a h => Or.inl (xall a h),fun b h => Or.inr (zall b h)⟩
  obtain ⟨x,hx,y,hy,ne,ha,hb⟩ := select
  exact ⟨x,(mem_filter.mp hx).1,y,(mem_filter.mp hy).1,fun eq => ne (inj _ hx _ hy (Or.inl eq)),
    fun eq => ne (inj _ hx _ hy (Or.inr eq)),ha,hb⟩

private theorem after_pair (s rem pair : Finset E) (P : ℕ) (restored : rem.val+pair.val=s.val)
    (f : E→A) (max : ∀ z, (s.filter (fun e => f e=z)).card≤P+1)
    (sat : ∀ z, (s.filter (fun e => f e=z)).card=P+1 → ∃ e∈pair, f e=z)
    (z : A) : (rem.filter (fun e => f e=z)).card≤P := by
  classical
  let keep (e : E) := f e=z
  have parts := congrArg (fun t : Multiset E => (t.filter keep).card) restored
  simp only [Multiset.filter_add,Multiset.card_add] at parts
  change (rem.filter keep).card+(pair.filter keep).card=(s.filter keep).card at parts
  change (rem.filter keep).card≤P
  by_cases tight : (s.filter keep).card=P+1
  · obtain ⟨e,he,eq⟩ := sat z tight
    have hp := card_pos.mpr (show (pair.filter keep).Nonempty from ⟨e,mem_filter.mpr ⟨he,eq⟩⟩)
    omega
  · have lim : (s.filter keep).card≤P+1 := max z
    omega

/-- Any family of twice P edge identities, of which at most P have each
given first or second attribute, splits into pairs differing in both
attributes. The two endpoint types need not be finite. -/
theorem pair_incidences (s : Finset E) (l : E→A) (r : E→B) (P : ℕ)
    (order : s.card=2*P) (low : ∀ a, (s.filter (fun e => l e=a)).card≤P)
    (high : ∀ b, (s.filter (fun e => r e=b)).card≤P) :
    ∃ pairs : List (E×E), pairs.length=P ∧
      (∀ xy∈pairs,l xy.1≠l xy.2 ∧ r xy.1≠r xy.2) ∧
      (pairs.map (fun xy => ({xy.1,xy.2} : Multiset E))).sum=s.val := by
  classical
  induction P generalizing s with
  | zero =>
    have empty := Finset.card_eq_zero.mp (by omega : s.card=0)
    exact ⟨[],rfl,by simp,by simp [empty]⟩
  | succ P ih =>
    obtain ⟨x,hx,y,hy,lne,rne,hl,hr⟩ := select_pair s l r P order low high
    have ne : x≠y := fun eq => lne (congrArg l eq)
    let pair : Finset E := {x,y}
    have sub : pair⊆s := insert_subset hx (singleton_subset_iff.mpr hy)
    let rem := s\pair
    have restored : rem.val+pair.val=s.val := by
      rw [show rem.val=s.val-pair.val from Finset.sdiff_val s pair]
      exact tsub_add_cancel_of_le ((Multiset.le_iff_subset pair.nodup).mpr sub)
    have diff : rem.card=2*P := by rw [show rem.card=s.card-pair.card from card_sdiff_of_subset sub,order]; simp [pair,ne]; omega
    obtain ⟨ps,size,legal,eq⟩ := ih rem diff (after_pair s rem pair P restored l low
      (fun a h => (hl a h).elim (fun e => ⟨x,by simp [pair],e⟩) (fun e => ⟨y,by simp [pair],e⟩)))
      (after_pair s rem pair P restored r high
        (fun b h => (hr b h).elim (fun e => ⟨x,by simp [pair],e⟩) (fun e => ⟨y,by simp [pair],e⟩)))
    refine ⟨(x,y)::ps,by simp [size],?_,?_⟩
    · rintro _ h
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨lne,rne⟩
      · exact legal _ h
    · change ({x,y}:Multiset E)+(ps.map _).sum=_
      rw [eq,add_comm]
      simpa [pair,Finset.insert_val_of_notMem,ne] using restored

section Cut

open ContractCircuit
variable {V P D X : Type*}

/-- The labels and forbidden parts on both ends of a star with at most
three neighbors. Unused neighbor indices are permitted. -/
structure Star (V P X : Type*) where
  center : V
  far : Fin 3 → Port V P
  distinct : Function.Injective (fun i => (far i).1)
  outside : ∀ i, (far i).1≠center
  neighbor : X→Fin 3
  nearPart : X→P

def before (B : System V P D) (S : Star V P X) : System V P (D ⊕ X) :=
  ⟨Sum.elim B.left (fun x => S.far (S.neighbor x)),Sum.elim B.right (fun x => (S.center,S.nearPart x))⟩

def after (B : System V P D) (S : Star V P X) : System V P (D ⊕ (X×X)) :=
  ⟨Sum.elim B.left (fun p => S.far (S.neighbor p.1)),Sum.elim B.right (fun p => S.far (S.neighbor p.2))⟩

def originalEdges (base : Multiset D) (arms : Multiset X) : Multiset (D⊕X) :=
  base.map Sum.inl + arms.map Sum.inr

def compressedEdges (base : Multiset D) (pairs : List (X×X)) : Multiset (D⊕(X×X)) :=
  base.map Sum.inl + (pairs : Multiset (X × X)).map Sum.inr

private theorem cut_placement : ∀ (side mark : Fin 3→Bool),
    (∀ i j, mark i=true → mark j=true → i=j) →
    ∃ z : Bool, ∀ i j, i≠j →
      score (side i) (side j) (mark i || mark j) =
        score (side i) z (mark i) + score (side j) z (mark j) := by decide

private theorem map_pairs {Y : Type*} (f : X→ℤ) (g : Y→ℤ) (maps : Y→X×X) (ls : List Y)
    (eq : ∀ p∈ls,g p=f (maps p).1+f (maps p).2) :
    ((ls.map g).sum : ℤ) = (((ls.map (fun p => ({(maps p).1,(maps p).2} : Multiset X))).sum.map f).sum) := by
  induction ls with
  | nil => simp
  | cons p ps ih =>
    simp [eq p (by simp),ih (fun q h => eq q (List.mem_cons_of_mem _ h)),add_assoc]

private theorem assigned_cost
    (base : Multiset D) (pairs : List (X×X)) (arms : Multiset X)
    (coverage : (pairs.map (fun xy => ({xy.1,xy.2} : Multiset X))).sum=arms)
    (f : (D⊕(X×X))→ℤ) (g : (D⊕X)→ℤ)
    (onBase : ∀ e∈base,f (.inl e)=g (.inl e))
    (onPairs : ∀ p∈pairs,f (.inr p)=g (.inr p.1)+g (.inr p.2)) :
    ((compressedEdges base pairs).map f).sum=((originalEdges base arms).map g).sum := by
  have baseEq := Multiset.map_congr (s:=base) rfl (fun e he => onBase e he)
  have pEq := map_pairs (fun x => g (.inr x)) (fun p => f (.inr p)) id pairs onPairs
  change _=(((pairs.map (fun p => ({p.1,p.2} : Multiset X))).sum.map _).sum) at pEq
  rw [coverage] at pEq
  unfold compressedEdges originalEdges
  simp only [Multiset.map_add,Multiset.sum_add,Multiset.map_map,Function.comp_def]
  exact congrArg₂ (·+·) (congrArg Multiset.sum baseEq) pEq

noncomputable def position (s : V→Bool) (z : V) (q : Bool) (x : V) := if x=z then q else s x

/-- Every compressed marked cut away from the center agrees exactly with
an original marked cut. The lift of the vertex side can depend on the
tested forbidden part. -/
theorem cut_lift (B : System V P D) (S : Star V P X) (base : Multiset D) (arms : Multiset X)
    (pairs : List (X×X)) (baseOut : ∀ e∈base,(B.left e).1≠S.center ∧ (B.right e).1≠S.center)
    (cover : (pairs.map (fun p => ({p.1,p.2}:Multiset X))).sum=arms)
    (distinct : ∀ p∈pairs,S.neighbor p.1≠S.neighbor p.2)
    (s : V→Bool) (p : Port V P) (outside : p.1≠S.center) :
    ∃ q : Bool, slack (after B S) (compressedEdges base pairs) s (portMark (after B S) p)=
      slack (before B S) (originalEdges base arms) (position s S.center q) (portMark (before B S) p) := by
  classical
  let m (i : Fin 3) := decide (S.far i=p)
  have one (i j) (a : m i=true) (b : m j=true) : i=j := S.distinct (congrArg Prod.fst
    ((of_decide_eq_true a).trans (of_decide_eq_true b).symm))
  obtain ⟨q,point⟩ := cut_placement (fun i => s (S.far i).1) m one
  refine ⟨q,?_⟩
  unfold slack
  apply assigned_cost base pairs arms cover
  · intro e he
    simp [before,after,position,(baseOut e he).1,(baseOut e he).2,portMark]
    rfl
  · rintro ⟨x,y⟩ mem
    have np (u : P) : (S.center,u)≠p := fun eq => outside (congrArg Prod.fst eq).symm
    simp [after,before,position,S.outside,portMark,np]
    exact point _ _ (distinct _ mem)

private theorem nonneg_scores (G : System V P D) (es : Multiset D) (s : V→Bool) (m : D→Bool)
    (off : ∀ e∈es,m e=false) : 0≤slack G es s m := by
  induction es using Multiset.induction_on with
  | empty => simp [slack]
  | cons e es ih =>
    have here := off e (Multiset.mem_cons_self ..)
    have rest := ih (fun z hz => off _ (Multiset.mem_cons_of_mem hz))
    have pt : 0≤score (s (G.left e).1) (s (G.right e).1) (m e) := by
      rw [here]; cases s (G.left e).1 <;> cases s (G.right e).1 <;> decide
    simpa only [slack,Multiset.map_cons,Multiset.sum_cons] using add_nonneg pt rest

/-- Pairing compatible incidences at the suppressed label preserves both
Eulerian cut parity and all forbidden-part cut inequalities. -/
theorem suppression_cuts (B : System V P D) (S : Star V P X) (base : Multiset D) (arms : Multiset X)
    (pairs : List (X×X)) (baseOut : ∀ e∈base,(B.left e).1≠S.center ∧ (B.right e).1≠S.center)
    (cover : (pairs.map (fun p => ({p.1,p.2}:Multiset X))).sum=arms)
    (distinct : ∀ p∈pairs,S.neighbor p.1≠S.neighbor p.2)
    (adm : Admissible (before B S) (originalEdges base arms))
    (even : EvenCuts (before B S) (originalEdges base arms)) :
    Admissible (after B S) (compressedEdges base pairs) ∧ EvenCuts (after B S) (compressedEdges base pairs) := by
  classical
  constructor
  · intro s p
    by_cases eq : p.1=S.center
    · apply nonneg_scores
      intro e he
      rcases Multiset.mem_add.mp he with old|new
      · obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp old
        have nl : B.left a≠p := fun he => (baseOut _ ha).1 ((congrArg Prod.fst he).trans eq)
        have nr : B.right a≠p := fun he => (baseOut _ ha).2 ((congrArg Prod.fst he).trans eq)
        simp [after,portMark,nl,nr]
      · obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp new
        have miss (i) : S.far i≠p := fun he => S.outside _ ((congrArg Prod.fst he).trans eq)
        simp [after,portMark,miss]
    · obtain ⟨q,hq⟩ := cut_lift B S base arms pairs baseOut cover distinct s p eq
      exact hq.symm ▸ adm _ _
  · intro s
    obtain ⟨q,point⟩ := cut_placement (fun i => s (S.far i).1) (fun _ => false) (by simp)
    have eq : slack (after B S) (compressedEdges base pairs) s (fun _ => false)=
        slack (before B S) (originalEdges base arms) (position s S.center q) (fun _ => false) := by
      apply assigned_cost base pairs arms cover
      · intro e he
        simp [before,after,position,(baseOut e he).1,(baseOut e he).2]
      · rintro ⟨x,y⟩ h
        simpa [before,after,position,S.outside] using point _ _ (distinct _ h)
    exact eq.symm ▸ even _

private noncomputable def portCount (A : System V P D) (es : Multiset D) (p : Port V P) : ℕ :=
  (es.map (fun e => (if A.left e=p then 1 else 0)+(if A.right e=p then 1 else 0))).sum

private theorem reaches_port [DecidableEq V] [DecidableEq P] (A : System V P D) (p : Port V P)
    {a b : Port V P} {es : Multiset D} {vs : Multiset V} (w : Route A a b es vs) :
    portCount A es p ≤ vs.count p.1+(if a=p then 1 else 0)+(if b=p then 1 else 0) := by
  have joint (b c : Port V P) (same : b.1=c.1) (ne : b.2≠c.2) :
      (if b=p then 1 else 0)+(if c=p then 1 else 0) ≤ (if p.1=b.1 then 1 else 0 : ℕ) := by
    by_cases eq : b=p
    · subst p
      have nc : c≠b := fun h => ne (congrArg Prod.snd h.symm)
      simp [nc]
    · by_cases eq' : c=p
      · subst p; simp [eq,same]
      · simp [eq,eq']
  induction w with
  | forward e => by_cases h : A.left e=p <;> by_cases k : A.right e=p <;> simp [portCount,h,k]
  | backward e => by_cases h : A.left e=p <;> by_cases k : A.right e=p <;> simp [portCount,h,k]
  | join r t same ne ih jh =>
    have combine := joint _ _ same ne
    rw [show ∀ x y, portCount A (x+y) p=portCount A x p+portCount A y p by
      intro x y; simp [portCount]]
    simp only [Multiset.count_add,Multiset.count_singleton]
    omega

private theorem once (A : System V P D) (c : Circuit A) (p : Port V P) :
    portCount A c.edges p ≤ 1 := by
  classical
  have bound := reaches_port A p c.walk
  have nd := Multiset.nodup_iff_count_le_one.mp c.simple p.1
  rw [Multiset.count_cons] at nd
  have absent (eq : c.start.1=p.1) : c.interior.count p.1=0 :=
    Multiset.count_eq_zero.mpr (eq ▸ (Multiset.nodup_cons.mp c.simple).1)
  by_cases l : c.start=p <;> by_cases r : c.finish=p
  · exact (c.allowed (congrArg Prod.snd (r.trans l.symm))).elim
  · simpa [l,r,absent (congrArg Prod.fst l)] using bound
  · simpa [l,r,absent (c.closed.symm.trans (congrArg Prod.fst r))] using bound
  · simp [l,r] at bound
    split at nd <;> omega

private theorem common_index : ∀ i j k l : Fin 3, i≠j → k≠l →
    ∃ b, (i=b ∨ j=b) ∧ (k=b ∨ l=b) := by decide

private theorem only_one (B : System V P D) (S : Star V P X) (c : Circuit (after B S))
    (valid : ∀ p, Sum.inr p∈c.edges → S.neighbor p.1≠S.neighbor p.2)
    (x y : X×X) (hx : Sum.inr x∈c.edges) (hy : Sum.inr y∈c.edges) : x=y := by
  classical
  by_contra ne
  obtain ⟨i,ex,ey⟩ := common_index _ _ _ _ (valid x hx) (valid y hy)
  let a : D⊕(X×X) := Sum.inr x
  let b : D⊕(X×X) := Sum.inr y
  have distinct : a≠b := fun eq => ne (Sum.inr.inj eq)
  have sub : ({a,b} : Multiset _)≤c.edges := by
    apply (Multiset.le_iff_subset (by simp [distinct])).mpr
    intro h hh
    rcases Multiset.mem_cons.mp hh with rfl|k
    · exact hx
    · exact Multiset.mem_singleton.mp k ▸ hy
  have total := once (after B S) c (S.far i)
  have add := congrArg (fun es => portCount (after B S) es (S.far i)) (tsub_add_cancel_of_le sub)
  have lb : portCount (after B S) {a,b} (S.far i) ≤ 1 := by
    rw [←add] at total
    unfold portCount at total ⊢
    rw [Multiset.map_add,Multiset.sum_add] at total
    omega
  rcases ex with ex|ex <;> rcases ey with ey|ey <;>
    simp [portCount,after,a,b,ex,ey] at lb <;> omega

private def expandEdge : D⊕(X×X) → Multiset (D⊕X)
  | .inl x => {Sum.inl x}
  | .inr p => {Sum.inr p.1,Sum.inr p.2}

private def newVertices (z : V) : D⊕(X×X) → Multiset V
  | .inl _ => 0
  | .inr _ => {z}

private theorem expand_walk (B : System V P D) (S : Star V P X) {a b : Port V P} {es vs}
    (walk : Route (after B S) a b es vs) (compatible : ∀ p, Sum.inr p∈es → S.nearPart p.1≠S.nearPart p.2) :
    Route (before B S) a b (es.bind expandEdge) (vs + es.bind (newVertices S.center)) := by
  have single (w : D⊕(X×X)) (valid : ∀ p, w=Sum.inr p → S.nearPart p.1≠S.nearPart p.2) :
      Route (before B S) ((after B S).left w) ((after B S).right w) (expandEdge w) (newVertices S.center w) := by
    cases w with
    | inl x => exact .forward (Sum.inl x)
    | inr xy =>
      have step := Route.join (.forward (G:=before B S) (Sum.inr xy.1)) (.backward (G:=before B S) (Sum.inr xy.2))
        rfl (valid xy rfl)
      simpa [before,after,expandEdge,newVertices] using step
  induction walk with
  | forward x => simpa using single x (fun p eq => compatible p (eq ▸ Multiset.mem_singleton_self _))
  | backward x => simpa using (single x (fun p eq => compatible p (eq ▸ Multiset.mem_singleton_self _))).reverse
  | join r t same ne ih jh =>
    have ir := ih (fun p h => compatible p (Multiset.mem_add.mpr (Or.inl h)))
    have jr := jh (fun p h => compatible p (Multiset.mem_add.mpr (Or.inr h)))
    simpa only [Multiset.add_bind,add_comm,add_left_comm,add_assoc] using Route.join ir jr same ne

private theorem outside_walk (B : System V P D) (S : Star V P X) {a b : Port V P} {es vs}
    (walk : Route (after B S) a b es vs)
    (out : ∀ u, Sum.inl u∈es → (B.left u).1≠S.center ∧ (B.right u).1≠S.center) :
    a.1≠S.center ∧ b.1≠S.center ∧ S.center∉vs := by
  induction walk with
  | forward e =>
    cases e with
    | inl x => exact ⟨(out x (by simp)).1,(out x (by simp)).2,by simp⟩
    | inr p => exact ⟨S.outside _,S.outside _,by simp⟩
  | backward e =>
    cases e with
    | inl x => exact ⟨(out x (by simp)).2,(out x (by simp)).1,by simp⟩
    | inr p => exact ⟨S.outside _,S.outside _,by simp⟩
  | join _ _ eq ne ih jh =>
    obtain ⟨a,b,l⟩ := ih (fun x h => out x (Multiset.mem_add.mpr (Or.inl h)))
    obtain ⟨c,d,r⟩ := jh (fun x h => out x (Multiset.mem_add.mpr (Or.inr h)))
    exact ⟨a,d,by simpa [l,r] using Ne.symm b⟩

private theorem expanded_eq (base : Multiset D) (pairs : List (X×X)) :
    (compressedEdges base pairs).bind expandEdge =
      originalEdges base (pairs.map (fun p => ({p.1,p.2}:Multiset X))).sum := by
  unfold compressedEdges originalEdges
  rw [Multiset.add_bind]
  congr 1
  · induction base using Multiset.induction_on with
    | empty => simp
    | cons x base ih => simp [expandEdge,ih]
  · induction pairs with
    | nil => simp
    | cons p pairs ih =>
      change ((Sum.inr p ::ₘ (Multiset.map (Sum.inr : X×X → D⊕(X×X)) (pairs : Multiset (X×X)))).bind expandEdge)=_
      rw [Multiset.cons_bind,ih]
      simp [expandEdge]

private theorem bind_empty {A B : Type*} (s : Multiset A) (f : A→Multiset B) (zero : ∀ x∈s,f x=0) :
    s.bind f=0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  obtain ⟨a,ha,mem⟩ := Multiset.mem_bind.mp hx
  simp [zero a ha] at mem

private theorem newCount (B : System V P D) (S : Star V P X) (c : Circuit (after B S))
    (valid : ∀ p, Sum.inr p∈c.edges → S.neighbor p.1≠S.neighbor p.2) :
    c.edges.bind (newVertices S.center)=0 ∨ c.edges.bind (newVertices S.center)={S.center} := by
  classical
  by_cases has : ∃ p, Sum.inr p∈c.edges
  · obtain ⟨p,hp⟩ := has
    have split := Multiset.cons_erase hp
    have no (x) (hx : x∈c.edges.erase (Sum.inr p)) : newVertices S.center x=0 := by
      rcases x with b|q
      · rfl
      · have qp := only_one B S c valid q p (Multiset.mem_of_mem_erase hx) hp
        exact ((Multiset.nodup_cons.mp (split.symm ▸ c.distinctEdges)).1 (qp ▸ hx)).elim
    apply Or.inr
    rw [←split,Multiset.cons_bind,bind_empty _ _ no,add_zero]
    rfl
  · apply Or.inl
    apply bind_empty
    rintro (b|p) hx
    · rfl
    · exact (has ⟨p,hx⟩).elim

/-- Lift a compatible decomposition of the suppressed graph without
repeating the center or any original edge. -/
theorem lift_suppressed (B : System V P D) (S : Star V P X) (base : Multiset D) (arms : Multiset X)
    (pairs : List (X×X)) (baseOut : ∀ e∈base,(B.left e).1≠S.center ∧ (B.right e).1≠S.center)
    (cover : (pairs.map (fun p => ({p.1,p.2}:Multiset X))).sum=arms)
    (distinct : ∀ p∈pairs,S.neighbor p.1≠S.neighbor p.2 ∧ S.nearPart p.1≠S.nearPart p.2)
    (nodup : (originalEdges base arms).Nodup)
    (sol : HasDecomposition (after B S) (compressedEdges base pairs)) :
    HasDecomposition (before B S) (originalEdges base arms) := by
  classical
  obtain ⟨cs,eq⟩ := sol
  have full : ((cs.map Circuit.edges).sum.bind expandEdge)=originalEdges base arms := by
    rw [eq,expanded_eq,cover]
  have total : (cs.map (fun c => c.edges.bind expandEdge)).sum=originalEdges base arms := by
    rw [←full]
    clear eq full
    induction cs with
    | nil => simp
    | cons c tail ih => simp [ih]
  have entry (c : Circuit (after B S)) (hc : c∈cs) : c.edges≤compressedEdges base pairs := by
    rw [←eq]
    exact List.single_le_sum (fun _ _ => Multiset.zero_le _) _ (List.mem_map_of_mem (f:=Circuit.edges) hc)
  have make (c : Circuit (after B S)) (hc : c∈cs) : ∃ d : Circuit (before B S), d.edges=c.edges.bind expandEdge := by
    have each := entry c hc
    have isPair (p : X×X) (hp : Sum.inr p∈c.edges) : p∈pairs := by
      simpa [compressedEdges] using Multiset.mem_of_le each hp
    have isBase (d : D) (hd : Sum.inl d∈c.edges) : d∈base := by
      simpa [compressedEdges] using Multiset.mem_of_le each hd
    have walk := expand_walk B S c.walk (fun p h => (distinct p (isPair p h)).2)
    have outer := outside_walk B S c.walk (fun e h => baseOut e (isBase e h))
    have unique : (c.start.1 ::ₘ (c.interior+c.edges.bind (newVertices S.center))).Nodup := by
      rcases newCount B S c (fun p h => (distinct p (isPair p h)).1) with h|h
      · simpa only [h,add_zero] using c.simple
      · rw [h,←Multiset.cons_add]
        apply Multiset.nodup_add.mpr
        refine ⟨c.simple,by simp,?_⟩
        simp [outer.2.2,Ne.symm outer.1]
    have nd : (c.edges.bind expandEdge).Nodup := by
      apply Multiset.nodup_of_le _ nodup
      rw [←total]
      exact List.single_le_sum (fun _ _ => Multiset.zero_le _) _
        (List.mem_map_of_mem (f:=fun d : Circuit (after B S) => d.edges.bind expandEdge) hc)
    exact ⟨⟨c.start,c.finish,_,_,walk,c.closed,c.allowed,unique,nd⟩,rfl⟩
  choose d ok using make
  refine ⟨cs.attach.map (fun c => d c.val c.property),?_⟩
  simpa [List.map_map,Function.comp_def,ok] using total

private theorem star_slack (B : System V P D) (S : Star V P X) (base : Multiset D) (arms : Multiset X)
    (baseOut : ∀ e∈base,(B.left e).1≠S.center ∧ (B.right e).1≠S.center) (mark : (D⊕X)→Bool) :
    slack (before B S) (originalEdges base arms) (atLabel S.center) mark =
      (arms.card : ℤ)-2*((arms.filter (fun x => mark (.inr x)=true)).card : ℤ) := by
  classical
  let f (e : D⊕X) := score (atLabel S.center ((before B S).left e).1)
    (atLabel S.center ((before B S).right e).1) (mark e)
  have zeroBase : (base.map (fun e => f (.inl e))).sum=0 := by
    have eq := Multiset.map_congr (s:=base) (g:=fun _ => (0:ℤ)) rfl (fun e he =>
      show f (.inl e)=0 by simp [f,before,atLabel,score,(baseOut e he).1,(baseOut e he).2])
    rw [eq]
    simp
  change ((originalEdges base arms).map f).sum=_
  simp only [originalEdges,Multiset.map_add,Multiset.sum_add,Multiset.map_map,Function.comp_def,
    zeroBase,zero_add]
  induction arms using Multiset.induction_on with
  | empty => simp
  | cons x arms ih =>
    simp [f,before,atLabel,S.outside,score] at ih
    cases h : mark (.inr x) <;> simp [f,before,atLabel,S.outside,score,h] <;> omega

/-- The singleton cut of the center bounds every forbidden part and
every uniform neighbor bank by half its degree. -/
theorem choose_pairs (B : System V P D) (S : Star V P X) (base : Multiset D) (arms : Finset X)
    (baseOut : ∀ e∈base,(B.left e).1≠S.center ∧ (B.right e).1≠S.center)
    (even : EvenCuts (before B S) (originalEdges base arms.val))
    (adm : Admissible (before B S) (originalEdges base arms.val)) :
    ∃ pairs : List (X×X), pairs.length=arms.card/2 ∧
      (∀ p∈pairs,S.neighbor p.1≠S.neighbor p.2 ∧ S.nearPart p.1≠S.nearPart p.2) ∧
      (pairs.map (fun p => ({p.1,p.2}:Multiset X))).sum=arms.val := by
  classical
  have parity := even (atLabel S.center)
  rw [star_slack B S base arms.val baseOut] at parity
  simp only [Bool.false_eq_true,Multiset.filter_false,Multiset.card_zero,Nat.cast_zero,
    mul_zero,sub_zero] at parity
  obtain ⟨k,hk⟩ := parity
  change (arms.card : ℤ)=k+k at hk
  apply pair_incidences arms S.neighbor S.nearPart (arms.card/2) (by omega)
  · intro i
    have bound := adm (atLabel S.center) (S.far i)
    rw [star_slack B S base arms.val baseOut] at bound
    have nc (x : X) : (S.center,S.nearPart x)≠S.far i :=
      fun eq => S.outside i (congrArg Prod.fst eq).symm
    have fm (j : Fin 3) : S.far j=S.far i ↔ j=i :=
      ⟨fun h => S.distinct (congrArg Prod.fst h),fun h => h ▸ rfl⟩
    simp [portMark,before,nc,fm] at bound
    change 2*((arms.filter (fun x => S.neighbor x=i)).card : ℤ)≤(arms.card : ℤ) at bound
    refine le_trans ?_ (show (arms.filter (fun x => S.neighbor x=i)).card≤arms.card/2 by omega)
    apply le_of_eq
    apply congrArg Finset.card
    ext x
    simp
  · intro part
    have bound := adm (atLabel S.center) (S.center,part)
    rw [star_slack B S base arms.val baseOut] at bound
    have nc (i : Fin 3) : S.far i≠(S.center,part) := fun eq => S.outside i (congrArg Prod.fst eq)
    simp [portMark,before,nc] at bound
    change 2*((arms.filter (fun x => S.nearPart x=part)).card : ℤ)≤(arms.card : ℤ) at bound
    omega

/-- An admissible Eulerian five-label inventory has a compatible simple
circuit decomposition whenever one label has at most three uniform
neighbor banks. The remaining labels may carry arbitrary forbidden parts.
The inventory distinguishes copies of parallel edges. -/
theorem suppress_uniform_star {V P D X : Type} (B : System V P D) (S : Star V P X)
    (base : Multiset D) (arms : Finset X) (labels : Finset V) (order : labels.card≤4)
    (baseOut : ∀ e∈base,(B.left e).1≠S.center ∧ (B.right e).1≠S.center)
    (baseLabels : ∀ e∈base,(B.left e).1∈labels ∧ (B.right e).1∈labels)
    (armLabels : ∀ x∈arms,(S.far (S.neighbor x)).1∈labels)
    (loopless : ∀ e∈base,(B.left e).1≠(B.right e).1)
    (nodup : (originalEdges base arms.val).Nodup)
    (even : EvenCuts (before B S) (originalEdges base arms.val))
    (adm : Admissible (before B S) (originalEdges base arms.val)) :
    HasDecomposition (before B S) (originalEdges base arms.val) := by
  classical
  obtain ⟨pairs,_,distinct,coverage⟩ := choose_pairs B S base arms baseOut even adm
  obtain ⟨ca,ce⟩ := suppression_cuts B S base arms.val pairs baseOut coverage
    (fun p h => (distinct p h).1) adm even
  apply lift_suppressed B S base arms.val pairs baseOut coverage distinct nodup
  apply FourContract.four_label_decomposition (after B S) _ labels order _ _ ce ca
  · intro e h
    rcases e with d|p
    · exact baseLabels d (by simpa [compressedEdges] using h)
    · have hp : p∈pairs := by simpa [compressedEdges] using h
      have sub : ({p.1,p.2}:Multiset X)≤arms.val := by
        rw [←coverage]
        exact List.single_le_sum (fun _ _ => Multiset.zero_le _) _
          (List.mem_map_of_mem (f:=fun q : X×X => ({q.1,q.2}:Multiset X)) hp)
      exact ⟨armLabels _ (Multiset.mem_of_le sub (by simp)),armLabels _ (Multiset.mem_of_le sub (by simp))⟩
  · intro e h
    rcases e with d|p
    · exact loopless d (by simpa [compressedEdges] using h)
    · exact fun eq => (distinct p (by simpa [compressedEdges] using h)).1 (S.distinct eq)

end Cut

end Overfull.SuppressionPairs
