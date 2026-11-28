import Overfull.PalettePackingWeights

/-! Row balance, parity and equality of shore counts for the absorber query. -/

namespace Overfull.PaletteBalance
open Finset SimpleGraph PalettePacking
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj]

def row (v : V) : Req G (C:=C) → ℤ
  | .inl e => if v∈e.val then 1 else 0
  | .inr (w,_) => if w=v then -1 else 0

def column (weight : V → ℤ) (c : C) : Req G (C:=C) → ℤ
  | .inl _ => 0
  | .inr (v,a) => if a=c then weight v else 0

def Balanced (shore : Option (Finset V)) (s : Finset (Req G (C:=C))) : Prop :=
  (∀ v, ∑ e∈s, row G v e=0) ∧
  ∀ c : C, match shore with
  | none => Even (∑ e∈s, column G (fun _ => 1) c e)
  | some A => (∑ e∈s, column G (fun v => if v∈A then 1 else -1) c e)=0

omit [Fintype V] [Fintype C] [DecidableRel G.Adj] in
theorem blank (shore : Option (Finset V)) : Balanced (C:=C) G shore ∅ := by
  constructor
  · simp
  · intro c; cases shore <;> simp

omit [Fintype V] [Fintype C] [DecidableRel G.Adj] in
theorem union {shore : Option (Finset V)} {s t : Finset (Req G (C:=C))}
    (apart : Disjoint s t) (hs : Balanced G shore s) (ht : Balanced G shore t) :
    Balanced G shore (s∪t) := by
  refine ⟨fun v => by rw [sum_union apart,hs.1,ht.1,add_zero],?_⟩
  intro c
  have l := hs.2 c
  have r := ht.2 c
  cases shore with
  | none =>
    change Even (∑ e∈s∪t,column G (fun _ => 1) c e)
    rw [sum_union apart]
    exact l.add r
  | some A => change _=0 at l r ⊢; rw [sum_union apart,l,r,add_zero]

omit [Fintype V] [Fintype C] [DecidableRel G.Adj] in
theorem difference {shore : Option (Finset V)} {s t : Finset (Req G (C:=C))}
    (sub : t⊆s) (hs : Balanced G shore s) (ht : Balanced G shore t) :
    Balanced G shore (s \ t) := by
  constructor
  · intro v
    have eq := sum_sdiff sub (f:=row G v)
    rw [hs.1,ht.1,add_zero] at eq
    exact eq
  · intro c
    have a := hs.2 c
    have b := ht.2 c
    cases shore with
    | none =>
      obtain ⟨i,hi⟩ := a
      obtain ⟨j,hj⟩ := b
      have eq := sum_sdiff sub (f:=column G (fun _ => 1) c)
      exact ⟨i-j,by omega⟩
    | some A =>
      have eq := sum_sdiff sub (f:=column G (fun v => if v∈A then 1 else -1) c)
      change _=0 at a b ⊢
      rw [a,b,add_zero] at eq
      exact eq

def Crosses (A : Finset V) (e : G.edgeSet) := ∃ u v, s(u,v)=e.val ∧ u∈A ∧ v∉A

omit [Fintype V] [Fintype C] [DecidableRel G.Adj] in
theorem tile (shore : Option (Finset V)) (t : Tile G (C:=C))
    (cross : ∀ A, shore=some A → Crosses G A t.1) : Balanced G shore (support G t) := by
  obtain ⟨e,c⟩ := t
  obtain ⟨⟨x,y⟩,h⟩ := Sym2.mk_surjective e.val
  change s(x,y)=e.val at h
  have ne : x≠y := (G.mem_edgeSet.mp (h.symm ▸ e.property)).ne
  have triple : support G (e,c)=
      {Sum.inl e,Sum.inr (x,c),Sum.inr (y,c)} := by
    simp [PalettePacking.support,← h,Sym2.toFinset_mk_eq]
  rw [triple]
  constructor
  · intro v
    by_cases hx : v=x
    · subst v
      simp [row,←h,ne,Ne.symm ne,Sym2.mem_iff]
    · by_cases hy : v=y
      · subst v
        simp [row,←h,ne,Ne.symm ne,Sym2.mem_iff]
      · simp [row,←h,ne,Sym2.mem_iff,hx,hy,Ne.symm hx,Ne.symm hy]
  · intro a
    cases shore with
    | none =>
      change Even _
      simp only [Finset.sum_insert,Finset.sum_singleton,Finset.mem_insert,Finset.mem_singleton,
        Sum.inl_ne_inr,Sum.inr.injEq,Prod.mk.injEq,ne,false_and,not_false_eq_true,
        or_self,column,zero_add]
      by_cases hc : c=a <;> simp [hc]
    | some A =>
      obtain ⟨u,v,eq,hu,hv⟩ := cross A rfl
      rcases Sym2.eq_iff.mp (eq.trans h.symm) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      all_goals change _=0; by_cases hc : c=a <;> simp [column,ne,hu,hv,hc]

omit [Fintype V] [Fintype C] [DecidableRel G.Adj] in
theorem balance_biUnion {I : Type} [DecidableEq I] (shore : Option (Finset V))
    (S : Finset I) (f : I → Finset (Req G (C:=C))) (apart : (S:Set I).PairwiseDisjoint f)
    (h : ∀ i∈S, Balanced G shore (f i)) : Balanced G shore (S.biUnion f) := by
  induction S using Finset.induction_on with
  | empty => simpa using blank (C:=C) G shore
  | @insert i S hi ih =>
    rw [biUnion_insert]
    apply union G _ (h i (mem_insert_self _ _)) (ih (fun _ hj _ hk => apart (mem_insert_of_mem hj) (mem_insert_of_mem hk))
      (fun j hj => h j (mem_insert_of_mem hj)))
    apply Finset.disjoint_left.mpr
    intro x hx hU
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hU
    exact Finset.disjoint_left.mp (apart (mem_insert_self _ _) (mem_insert_of_mem hj)
      (fun eq => hi (eq ▸ hj))) hx hxj

end Overfull.PaletteBalance
