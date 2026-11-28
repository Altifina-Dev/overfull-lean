import Overfull.FiveTypeCounts

/-! Read back the adjusted target of every painted color from its
actual crossing edges. An auxiliary type contributes once per color
because the pieces carrying that type are colored bijectively. -/

namespace Overfull.BoundaryAugment

open Finset ContractCircuit ColorCircuits
open scoped Classical
open private real_total from Overfull.FiveAugment

variable {V P E T I C : Type} [Fintype T] [Fintype I] (A : System V P E) (pin : T→Bool→V)
    {d : ℕ} (cs : I→Circuit (system A pin d))

noncomputable def colorRow (R : Finset E) (paint : I→C) (c : C) :=
  R.filter fun e=>∃ i, paint i=c ∧ (Sum.inl e : AuxEdge E T d)∈(cs i).edges

theorem val_of_union {X : Type} [DecidableEq X] (S T : Finset X) (h : Disjoint S T) :
    (S∪T).val=S.val+T.val := by
  have eq : S∪T=S.disjUnion T h := by ext x; simp
  exact congrArg Finset.val eq

omit [Fintype T] [Fintype I] in
private theorem circuitBank (S : Finset I) (unique : ∀ i j e,e∈(cs i).edges → e∈(cs j).edges → i=j) :
    (S.biUnion fun i=>(cs i).edges.toFinset).val=∑ i∈S,(cs i).edges := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have apart : Disjoint (cs j).edges.toFinset (S.biUnion fun i=>(cs i).edges.toFinset) := by
      apply disjoint_left.mpr
      intro e he hb
      obtain ⟨i,hi,h⟩ := mem_biUnion.mp hb
      exact hj ((unique i j e (Multiset.mem_toFinset.mp h) (Multiset.mem_toFinset.mp he)) ▸ hi)
    rw [biUnion_insert,val_of_union _ _ apart,ih,sum_insert hj,Multiset.toFinset_val]
    rw [Multiset.dedup_eq_self.mpr (cs j).distinctEdges]

/-- The per-color ordinary and auxiliary edges partition the painted
circuits. The ordinary edges are still the original physical IDs. -/
theorem assigned_parity (R : Finset E) (paint : I→C)
    (unique : ∀ i j e,e∈(cs i).edges → e∈(cs j).edges → i=j)
    (ordinary : ∀ i e,(.inl e : AuxEdge E T d)∈(cs i).edges → e∈R)
    (types : ∀ t : T,Function.Bijective (fun i : typeSet A pin cs t=>paint i.val))
    (c : C) (s : V→Bool) :
    (RepairClasses.cut A (colorRow A pin cs R paint c).val s).card%2=(splitTypes pin s).card%2 := by
  classical
  let B := system A pin d
  let row := colorRow A pin cs R paint c
  let S := univ.filter fun i=>paint i=c
  let pool := S.biUnion fun i=>(cs i).edges.toFinset
  have select (t : T) : ∃! i : typeSet A pin cs t, paint i.val=c :=
    (types t).existsUnique c
  let index (t : T) := (select t).choose
  have col (t : T) : paint (index t).val=c := (select t).choose_spec.1
  have one (t : T) : ∃ j : Fin d,(.inr (t,j) : AuxEdge E T d)∈(cs (index t).val).edges :=
    (mem_filter.mp (index t).property).2
  choose origin use using one
  let extra : T ↪ AuxEdge E T d := ⟨fun t=>.inr (t,origin t),fun _ _ h=>congrArg Prod.fst (Sum.inr.inj h)⟩
  have p (e : AuxEdge E T d) : e∈pool ↔ ∃ i,paint i=c ∧ e∈(cs i).edges := by
    simp [pool,S]
  have split : row.map Function.Embedding.inl ∪ univ.map extra=pool := by
    ext e
    rcases e with e|⟨t,j⟩
    · rw [p,mem_union,mem_map,mem_map]
      constructor
      · rintro (⟨e',he,eq⟩|⟨i,_,ne⟩)
        · have h : e'=e := Sum.inl.inj eq; subst e'
          exact (mem_filter.mp he).2
        · exact (Sum.inr_ne_inl (show (Sum.inr (i,origin i) : AuxEdge E T d)=.inl e from ne)).elim
      · rintro ⟨i,hi,he⟩; exact Or.inl ⟨e,mem_filter.mpr ⟨ordinary i e he,i,hi,he⟩,rfl⟩
    · rw [p,mem_union,mem_map,mem_map]
      constructor
      · rintro (⟨e,_,ne⟩|⟨k,_,eq⟩)
        · exact (Sum.inl_ne_inr (show (Sum.inl e : AuxEdge E T d)=.inr (t,j) from ne)).elim
        · have eq' : (k,origin k)=(t,j) := Sum.inr.inj eq
          obtain rfl := congrArg Prod.fst eq'
          obtain rfl := congrArg Prod.snd eq'
          exact ⟨(index k).val,col k,use k⟩
      · rintro ⟨i,hi,he⟩
        let tagged : typeSet A pin cs t := ⟨i,mem_filter.mpr ⟨mem_univ _,j,he⟩⟩
        have same : tagged=index t := (select t).choose_spec.2 tagged hi
        have x : i=(index t).val := congrArg Subtype.val same
        have eq : origin t=j := unique_copy A pin cs _ (use t) (x ▸ he)
        exact Or.inr ⟨t,mem_univ _,congrArg (fun a : Fin d=>Sum.inr (t,a)) eq⟩
  have apart : Disjoint (row.map Function.Embedding.inl) (univ.map extra) := by
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨f,_,rfl⟩ := mem_map.mp he
    obtain ⟨t,_,eq⟩ := mem_map.mp he'
    exact Sum.inr_ne_inl (show (Sum.inr (t,origin t) : AuxEdge E T d)=.inl f from eq)
  have eq := congrArg Finset.val split
  rw [val_of_union _ _ apart,circuitBank A pin cs S unique] at eq
  have parity (F : Finset I) : Even (slack B (∑ i∈F,(cs i).edges) s (fun _=>false)) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨0,by simp [slack]⟩
    | insert i F hi ih =>
      simpa only [sum_insert hi,slack,Multiset.map_add,Multiset.sum_add] using (FourLabel.circuit_even B (cs i) s).add ih
  obtain ⟨j,hj⟩ := parity S
  rw [←eq] at hj
  change slack B (row.val.map Sum.inl+univ.val.map extra) s (fun _=>false)=_ at hj
  have add (x y : Multiset (AuxEdge E T d)) : slack B (x+y) s (fun _=>false)=slack B x s (fun _=>false)+slack B y s (fun _=>false) := by simp [slack]
  have extraCount : slack B (univ.val.map extra) s (fun _=>false)=((splitTypes pin s).card:ℤ) := by
    simp only [slack,Multiset.map_map,Function.comp_apply]
    change (∑ t : T,score (s (pin t false)) (s (pin t true)) false)=_
    calc
      _ = ∑ t : T,if s (pin t false)≠s (pin t true) then (1:ℤ) else 0 := by
        apply sum_congr rfl; intro t _
        by_cases h : s (pin t false)=s (pin t true) <;> simp [score,h]
      _ = _ := by rw [←sum_filter]; simp [splitTypes]
  change slack (system A pin d) _ _ _=_ at hj
  rw [add,real_total,extraCount] at hj
  change (RepairClasses.cut A row.val s).card%2=_
  omega

end Overfull.BoundaryAugment
