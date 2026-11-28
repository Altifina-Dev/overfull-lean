import Overfull.FormalCirculation

/-! A balanced ordinary remainder lifts to the tripartite directed host.
The starting data are actual original edges and vertex-color incidences. -/

namespace Overfull.OrdinaryLift

open SimpleGraph Finset

variable {V C : Type*} (G : SimpleGraph V)

abbrev Resource := G.edgeSet ⊕ (V × C)
abbrev Alternative := Resource (C := C) G × Bool
abbrev Vertex (V C : Type*) := V ⊕ (V ⊕ C)

/-- Orienting an original edge chooses one end on the A-shore and the other
on the B-shore. The orientation of the initial unordered edge is arbitrary. -/
noncomputable def endpoint (e : G.edgeSet) (b : Bool) : V :=
  if b then e.val.out.2 else e.val.out.1

private theorem ends_pair (e : G.edgeSet) : s(endpoint G e false,endpoint G e true)=e.val :=
  e.val.out_eq

private theorem ends_adj (e : G.edgeSet) : G.Adj (endpoint G e false) (endpoint G e true) :=
  G.mem_edgeSet.mp (ends_pair G e ▸ e.property)

private theorem endpoint_inj (e : G.edgeSet) : Function.Injective (endpoint G e) := by
  intro b d h
  cases b <;> cases d
  · rfl
  · exact ((ends_adj G e).ne h).elim
  · exact ((ends_adj G e).ne h.symm).elim
  · rfl

private theorem mem_edge (e : G.edgeSet) (v : V) : v ∈ e.val ↔ ∃ b, endpoint G e b=v := by
  rw [← ends_pair G e,Sym2.mem_iff]
  constructor
  · rintro (h | h)
    · exact ⟨false,h.symm⟩
    · exact ⟨true,h.symm⟩
  · rintro ⟨b,h⟩
    cases b
    · exact Or.inl h.symm
    · exact Or.inr h.symm

/-- The false alternative of a color incidence is directed from the color to
the A-copy. The true alternative is directed from the B-copy to the color. -/
noncomputable def tail : Alternative (C := C) G → Vertex V C
  | (.inl e,b) => .inl (endpoint G e b)
  | (.inr (_,c),false) => .inr (.inr c)
  | (.inr (v,_),true) => .inr (.inl v)

noncomputable def head : Alternative (C := C) G → Vertex V C
  | (.inl e,b) => .inr (.inl (endpoint G e (!b)))
  | (.inr (v,_),false) => .inl v
  | (.inr (_,c),true) => .inr (.inr c)

variable [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [DecidableRel G.Adj]

private def sv {U X : Type*} [DecidableEq X] (s : Finset U) (f : U → X) (x : X) :
    {u : s // f u.val=x} ≃ (s.filter (fun u => f u=x)) where
  toFun u := ⟨u.val.val,mem_filter.mpr ⟨u.val.property,u.property⟩⟩
  invFun u := ⟨⟨u.val,(mem_filter.mp u.property).1⟩,(mem_filter.mp u.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def transFiber {X Y Z : Type*} (p : X ≃ Y) (f : X → Z) (g : Y → Z)
    (agree : ∀ x, g (p x)=f x) (z : Z) : {x // f x=z} ≃ {y // g y=z} where
  toFun x := ⟨p x.val,(agree _).trans x.property⟩
  invFun y := ⟨p.symm y.val,(agree _).symm.trans ((congrArg g (p.apply_symm_apply _)).trans y.property)⟩
  left_inv x := Subtype.ext (p.symm_apply_apply x.val)
  right_inv y := Subtype.ext (p.apply_symm_apply y.val)

noncomputable def flagVertex (O : Finset G.edgeSet) (h : O × Bool) := endpoint G h.1.val h.2

omit [Fintype V] [DecidableRel G.Adj] in
private theorem fiber_original (O : Finset G.edgeSet) (v : V) :
    Fintype.card {h : O × Bool // flagVertex G O h=v} = (O.filter (fun e => v ∈ e.val)).card := by
  classical
  let proj (h : {h : O × Bool // flagVertex G O h=v}) : O.filter (fun e => v ∈ e.val) :=
    ⟨h.val.1.val,mem_filter.mpr ⟨h.val.1.property,(mem_edge G _ v).mpr ⟨h.val.2,h.property⟩⟩⟩
  have bij : Function.Bijective proj := by
    constructor
    · rintro ⟨⟨e,b⟩,he⟩ ⟨⟨f,d⟩,hf⟩ eq
      obtain rfl : e=f := Subtype.ext (congrArg (fun z : O.filter (fun a => v ∈ a.val) => z.val) eq)
      have bd : b=d := endpoint_inj G e.val (he.trans hf.symm)
      subst d
      rfl
    · intro t
      obtain ⟨ho,hv⟩ := mem_filter.mp t.property
      obtain ⟨b,hb⟩ := (mem_edge G t.val v).mp hv
      exact ⟨⟨(⟨t.val,ho⟩,b),hb⟩,Subtype.ext rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective proj bij)).trans (Fintype.card_coe _)

omit [Fintype V] [Fintype C] [DecidableEq C] [DecidableRel G.Adj] in
/-- Pairing at an original vertex comes from its two real degree counts. -/
theorem pair_incidences (O : Finset G.edgeSet) (P : Finset (V × C))
    (rows : ∀ v, (O.filter (fun e => v ∈ e.val)).card=(P.filter (fun z => z.1=v)).card) :
    ∃ pair : (O × Bool) ≃ P, ∀ h, (pair h).val.1=flagVertex G O h := by
  classical
  let fv := flagVertex G O
  let pv (z : P) := z.val.1
  have cards (v : V) : Fintype.card {h // fv h=v}=Fintype.card {z // pv z=v} := by
    rw [fiber_original G,rows]
    exact (Fintype.card_coe _).symm.trans (Fintype.card_congr (sv P Prod.fst v)).symm
  let atV (v : V) := Fintype.equivOfCardEq (cards v)
  let pair := (Equiv.sigmaFiberEquiv fv).symm.trans
    ((Equiv.sigmaCongrRight atV).trans (Equiv.sigmaFiberEquiv pv))
  exact ⟨pair,fun h => (atV (fv h) ⟨h,rfl⟩).property⟩

private def firstFiber {U : Type*} (u : U) : {z : U × Bool // z.1=u} ≃ Bool where
  toFun z := z.val.2
  invFun b := ⟨(u,b),rfl⟩
  left_inv := by rintro ⟨⟨v,b⟩,rfl⟩; rfl
  right_inv _ := rfl

/-- Select the A-end of each actual edge and derive equal color counts at
the selected and opposite ends. The signed incidence split decides the
orientations after the local pairings have been fixed. -/
theorem choose_ends {E : Type*} [Fintype E] [DecidableEq E] (col : E × Bool → C)
    (even : ∀ c, Even (Fintype.card {h // col h=c})) :
    ∃ side : E → Bool, ∀ c,
      (∑ e, if col (e,side e)=c then 1 else 0 : ℕ) =
      (∑ e, if col (e,!(side e))=c then 1 else 0 : ℕ) := by
  classical
  have two (e : E) : Even (Fintype.card {z : E × Bool // z.1=e}) := by
    rw [Fintype.card_congr (firstFiber e)]
    exact ⟨1,rfl⟩
  obtain ⟨w,sign,left,right⟩ := Cube.evenIncidenceSplit Prod.fst col two even
  have pair (e : E) : w (e,false)+w (e,true)=0 := by
    have eq := left e
    simpa [Fintype.sum_prod_type,Fintype.sum_bool,sum_add_distrib,add_comm] using eq
  let side (e : E) := decide (w (e,true)=1)
  have weights (e : E) : w (e,side e)=1 ∧ w (e,!(side e))= -1 := by
    have p := pair e
    rcases sign (e,true) with h | h
    · simp [side,h]
      omega
    · simp [side,h]
      omega
  refine ⟨side,?_⟩
  intro c
  let pos (e : E) : ℕ := if col (e,side e)=c then 1 else 0
  let neg (e : E) : ℕ := if col (e,!(side e))=c then 1 else 0
  have localSum (e : E) :
      (∑ b, if col (e,b)=c then w (e,b) else 0) = (pos e : ℤ)-(neg e : ℤ) := by
    have h := weights e
    cases hs : side e <;> simp [hs] at h <;> simp [pos,neg,hs,h.1,h.2] <;> split_ifs <;> omega
  have hz := right c
  rw [Fintype.sum_prod_type] at hz
  simp_rw [localSum] at hz
  rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,sub_eq_zero] at hz
  exact_mod_cast hz

private def reorder {E : Type*} (side : E → Bool) : E × Bool ≃ E × Bool where
  toFun t := (t.1,if t.2 then !(side t.1) else side t.1)
  invFun t := (t.1,if t.2 then !(side t.1) else side t.1)
  left_inv := by rintro ⟨e,b⟩; cases h : side e <;> cases b <;> simp [h]
  right_inv := by rintro ⟨e,b⟩; cases h : side e <;> cases b <;> simp [h]

open scoped Classical in
omit [Fintype V] [DecidableRel G.Adj] in
/-- The ordinary lift in Section 5.2, Step 1. The projection is injective on
the selected alternatives, its image is exactly the original remainder, and
the indegree and outdegree at every formal vertex agree. -/
theorem balanced_lift (O : Finset G.edgeSet) (P : Finset (V × C))
    (rows : ∀ v, (O.filter (fun e => v ∈ e.val)).card=(P.filter (fun z => z.1=v)).card)
    (colors : ∀ c, Even ((P.filter (fun z => z.2=c)).card)) :
    ∃ Y : Finset (Alternative (C := C) G), Set.InjOn Prod.fst (Y : Set (Alternative (C := C) G)) ∧
      Y.image Prod.fst=O.disjSum P ∧ FormalCirculation.Balanced (tail G) (head G) Y := by
  classical
  obtain ⟨pair,origin⟩ := pair_incidences G O P rows
  let col (h : O × Bool) := (pair h).val.2
  have even (c : C) : Even (Fintype.card {h // col h=c}) := by
    let eq := transFiber pair col (fun z : P => z.val.2) (fun _ => rfl) c
    rw [Fintype.card_congr eq,Fintype.card_congr (sv P Prod.snd c),Fintype.card_coe]
    exact colors c
  obtain ⟨side,counts⟩ := choose_ends col even
  let ordered := (reorder side).trans pair
  have left (e : O) : (ordered (e,false)).val.1=endpoint G e.val (side e) := origin (e,side e)
  have right (e : O) : (ordered (e,true)).val.1=endpoint G e.val (!(side e)) := origin (e,!(side e))
  have leftColor (e : O) : (ordered (e,false)).val.2=col (e,side e) := rfl
  have rightColor (e : O) : (ordered (e,true)).val.2=col (e,!(side e)) := rfl
  let pick : O ⊕ (O × Bool) → Alternative (C := C) G
    | .inl e => (.inl e.val,side e)
    | .inr h => (.inr (ordered h).val,h.2)
  have rawInj : Function.Injective (fun t => (pick t).1) := by
    rintro (e | h) (d | t) eq
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj eq))
    · cases eq
    · cases eq
    · exact congrArg Sum.inr (ordered.injective (Subtype.ext (Sum.inr.inj eq)))
  have inj : Function.Injective pick := fun _ _ h => rawInj (congrArg Prod.fst h)
  let Y := univ.image pick
  have onImage : Set.InjOn Prod.fst (Y : Set (Alternative (C := C) G)) := by
    intro a ha b hb eq
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := mem_image.mp hb
    exact congrArg pick (rawInj eq)
  have projects : Y.image Prod.fst=O.disjSum P := by
    ext a
    constructor
    · intro ha
      obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
      obtain ⟨z,_,rfl⟩ := mem_image.mp ht
      cases z with
      | inl e => exact mem_disjSum.mpr (by simp [pick,e.property])
      | inr h => exact mem_disjSum.mpr (by simp [pick,(ordered h).property])
    · intro ha
      cases a with
      | inl e =>
        have he : e ∈ O := by simpa using ha
        refine mem_image.mpr ⟨pick (.inl ⟨e,he⟩),mem_image_of_mem _ (mem_univ _),rfl⟩
      | inr z =>
        have hz : z ∈ P := by simpa using ha
        let h := ordered.symm ⟨z,hz⟩
        refine mem_image.mpr ⟨pick (.inr h),mem_image_of_mem _ (mem_univ _),?_⟩
        exact congrArg (fun y : P => Sum.inr y.val) (ordered.apply_symm_apply _)
  refine ⟨Y,onImage,projects,?_⟩
  intro x
  have cardAt (f : Alternative (C := C) G → Vertex V C) :
      (Y.filter (fun a => f a=x)).card=∑ t, (if f (pick t)=x then 1 else 0 : ℕ) := by
    rw [card_filter,sum_image (fun u _ v _ => inj (a₁ := u) (a₂ := v))]
  rw [cardAt,cardAt,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  rcases x with (v | v | c)
  · simp [pick,tail,head,left]
  · simp [pick,tail,head,right]
  · simpa [pick,tail,head,leftColor,rightColor] using counts c

/-- The two directed alternatives of every edge of a fixed reserve. -/
def alternatives (D : Finset G.edgeSet) (F : Finset (V × C)) : Finset (Alternative (C := C) G) :=
  (D.disjSum F) ×ˢ univ

open scoped Classical in
omit [Fintype V] [DecidableRel G.Adj] in
theorem balanced_lift_within (D O : Finset G.edgeSet) (F P : Finset (V × C))
    (smallO : O ⊆ D) (smallP : P ⊆ F)
    (rows : ∀ v, (O.filter (fun e => v ∈ e.val)).card=(P.filter (fun z => z.1=v)).card)
    (colors : ∀ c, Even ((P.filter (fun z => z.2=c)).card)) :
    ∃ Y ⊆ alternatives G D F, Set.InjOn Prod.fst (Y : Set (Alternative (C := C) G)) ∧ Y.image Prod.fst=O.disjSum P ∧
      FormalCirculation.Balanced (tail G) (head G) Y := by
  obtain ⟨Y,injective,projected,balanced⟩ := balanced_lift G O P rows colors
  refine ⟨Y,?_,injective,projected,balanced⟩
  intro a ha
  apply mem_product.mpr
  refine ⟨?_,mem_univ _⟩
  have used : a.1 ∈ O.disjSum P := projected ▸ mem_image_of_mem Prod.fst ha
  rcases a with ⟨e | z,b⟩
  · exact Finset.inl_mem_disjSum.mpr (smallO (Finset.inl_mem_disjSum.mp used))
  · exact Finset.inr_mem_disjSum.mpr (smallP (Finset.inr_mem_disjSum.mp used))

end Overfull.OrdinaryLift
