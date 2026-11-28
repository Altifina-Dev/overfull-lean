import Overfull.SignedTrail

/-! Pairings of the quotient incidences used in the first minimization in
the signed balancing lemma. All pairings are constructed from the incidence
counts; parallel paths and coincident labels are allowed. -/

namespace Overfull.SignedTrail
open Finset
variable {I L : Type*} [Fintype I] [DecidableEq I] [DecidableEq L]

omit [Fintype I] in
private theorem pair_two (A B : Finset I) (dis : Disjoint A B) (eq : A.card=B.card) :
    ∃ h : I → I, Function.Involutive h ∧ (∀ x ∈ A, h x ∈ B) ∧ (∀ x ∈ B, h x ∈ A) ∧
      ∀ x, x ∉ A → x ∉ B → h x=x := by
  classical
  let e : A ≃ B := Fintype.equivOfCardEq (by simpa using eq)
  let h (x : I) := if ha : x ∈ A then (e ⟨x,ha⟩).val else if hb : x ∈ B then (e.symm ⟨x,hb⟩).val else x
  have onA x (hx : x ∈ A) : h x = (e ⟨x,hx⟩).val := by simp [h,hx]
  have onB x (hx : x ∈ B) : h x = (e.symm ⟨x,hx⟩).val := by
    have no : x ∉ A := fun hy => disjoint_left.mp dis hy hx
    simp only [h,dite_eq_right no,dite_eq_left hx]
  refine ⟨h,?_,fun x hx => by rw [onA x hx]; exact (e _).property,
    fun x hx => by rw [onB x hx]; exact (e.symm _).property,fun x ha hb => by simp [h,ha,hb]⟩
  intro x
  by_cases ha : x ∈ A
  · rw [onA x ha,onB _ (e ⟨x,ha⟩).property]
    simp
  by_cases hb : x ∈ B
  · rw [onB x hb,onA _ (e.symm ⟨x,hb⟩).property]
    simp
  · simp [h,ha,hb]

omit [Fintype I] in
private theorem pair_partition (A B F : Finset I) (d : Disjoint A B) (eq : A.card=B.card)
    (sub : A ∪ B ⊆ F) :
    ∃ h : I → I, Function.Involutive h ∧ (∀ x ∈ F, h x ∈ F) ∧ (∀ x ∈ A, h x ∈ B) ∧
      (∀ x ∈ B, h x ∈ A) ∧ ∀ x, h x=x ↔ x ∉ A ∪ B := by
  obtain ⟨h,inv,go,back,fix⟩ := pair_two A B d eq
  refine ⟨h,inv,?_,go,back,?_⟩
  · intro x hx
    by_cases a : x ∈ A
    · exact sub (mem_union_right _ (go x a))
    by_cases b : x ∈ B
    · exact sub (mem_union_left _ (back x b))
    · rwa [fix x a b]
  · intro x
    constructor
    · intro fixed inside
      rcases mem_union.mp inside with a|b
      · exact disjoint_left.mp d a (fixed ▸ go x a)
      · exact disjoint_left.mp d (fixed ▸ back x b) b
    · intro hx
      exact fix x (fun a => hx (mem_union_left _ a)) (fun b => hx (mem_union_right _ b))

omit [Fintype I] in
private theorem pair_fiber (F P R : Finset I) (signed : Prop) [Decidable signed]
    (sub : R ⊆ F ∩ P) (counts : signed → (F ∩ P).card = (F \ P).card+R.card)
    (plain : ¬signed → R=∅ ∧ Even F.card) :
    ∃ h : I → I, Function.Involutive h ∧ (∀ x ∈ F, h x ∈ F) ∧
      (∀ x ∈ F, h x=x ↔ x ∈ R) ∧ ∀ x ∈ F, signed → h x ≠ x → (h x ∈ P ↔ x ∉ P) := by
  classical
  by_cases active : signed
  · let A := (F ∩ P) \ R
    let B := F \ P
    have d : Disjoint A B := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 (mem_inter.mp (mem_sdiff.mp a).1).2)
    have eq : A.card=B.card := by dsimp [A,B]; rw [card_sdiff_of_subset sub,counts active]; omega
    have set : A ∪ B = F \ R := by
      ext x
      have hx := @sub x
      simp only [A,B,mem_union,mem_sdiff,mem_inter] at *
      tauto
    obtain ⟨h,inv,cl,go,back,fix⟩ := pair_partition A B F d eq (by rw [set]; exact sdiff_subset)
    refine ⟨h,inv,cl,fun x hx => by simp [fix,set,hx],?_⟩
    intro x hx _ hf
    by_cases pos : x ∈ P
    · have r : x ∉ R := fun hr => hf ((fix x).mpr (by simp [set,hr]))
      have hb := go x (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hx,pos⟩,r⟩)
      simp [pos,(mem_sdiff.mp hb).2]
    · have ha := back x (mem_sdiff.mpr ⟨hx,pos⟩)
      simp [pos,(mem_inter.mp (mem_sdiff.mp ha).1).2]
  · obtain ⟨rfl,k,hk⟩ := plain active
    obtain ⟨A,sub,sz⟩ := exists_subset_card_eq (s := F) (n := k) (by omega)
    let B := F \ A
    have d : Disjoint A B := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a)
    have eq : A.card=B.card := by dsimp [B]; rw [card_sdiff_of_subset sub]; omega
    have all : A ∪ B = F := by ext x; have hx := @sub x; simp only [B,mem_union,mem_sdiff]; tauto
    obtain ⟨h,inv,cl,_,_,fix⟩ := pair_partition A B F d eq all.le
    exact ⟨h,inv,cl,fun x hx => by simp [fix,all,hx],fun _ _ hs => (active hs).elim⟩

def atLabel (lab : I → L) (l : L) := univ.filter (fun x => lab x=l)

/-- Terminal imbalance at least one suffices to find a component with exactly
two excess positive ends (in the application the imbalance is at least four).
Earlier signed labels are exactly balanced, and all other labels have even
degree. The hypotheses describe only the quotient incidence data. -/
theorem correction_of_counts (g : I → I) (gi : Function.Involutive g) (gf : ∀ x, g x≠x)
    (lab : I → L) (P : Finset I) (t : L) (tracked : L → Prop) [DecidablePred tracked] (target : tracked t)
    (even : ∀ l, Even (atLabel lab l).card)
    (earlier : ∀ l, tracked l → l≠t → ((atLabel lab l) ∩ P).card = ((atLabel lab l) \ P).card)
    (surplus : ((atLabel lab t) \ P).card < ((atLabel lab t) ∩ P).card) :
    ∃ S : Finset I, (∀ x ∈ S, g x ∈ S) ∧ (∀ l, Even (S.filter (fun x => lab x=l)).card) ∧
      (∑ x ∈ S, (if lab x=t then (if x ∈ P then (1:ℤ) else -1) else 0))=2 ∧
      ∀ l, tracked l → l≠t → (∑ x ∈ S, (if lab x=l then (if x ∈ P then (1:ℤ) else -1) else 0))=0 := by
  classical
  let pos := atLabel lab t ∩ P
  let neg := atLabel lab t \ P
  obtain ⟨R,rsub,rcard⟩ := exists_subset_card_eq (s := pos) (n := pos.card-neg.card) (Nat.sub_le ..)
  let Rl (l : L) := if l=t then R else ∅
  have fibers (l : L) := pair_fiber (atLabel lab l) P (Rl l) (tracked l) (by
    by_cases h : l=t
    · subst l; simpa [Rl] using rsub
    · simp [Rl,h]) (by
    intro active
    by_cases h : l=t
    · subst l
      simp only [Rl,ite_true,rcard]
      change pos.card=neg.card+(pos.card-neg.card)
      have : neg.card < pos.card := surplus
      omega
    · simpa [Rl,h] using earlier l active h) (by
    intro inactive
    have diff : l ≠ t := fun eq => inactive (eq ▸ target)
    exact ⟨by simp [Rl,diff],even l⟩)
  choose f inv cl fixed opp using fibers
  let h x := f (lab x) x
  have home x : x ∈ atLabel lab (lab x) := by simp [atLabel]
  have localPair x : lab (h x)=lab x := (mem_filter.mp (cl (lab x) x (home x))).2
  have ih : Function.Involutive h := fun x => by
    change f (lab (h x)) (f (lab x) x)=x
    rw [localPair,inv]
  have rpos : R.Nonempty := by
    rw [← card_pos,rcard]
    exact Nat.sub_pos_of_lt surplus
  obtain ⟨a,ha⟩ := rpos
  have atT := (mem_filter.mp (mem_inter.mp (rsub ha)).1).2
  have fixedA : h a=a := (fixed (lab a) a (home a)).mpr (by simpa [Rl,atT] using ha)
  apply correction g h gi ih gf a fixedA lab t tracked (fun x => if x ∈ P then (1:ℤ) else -1) target localPair
  · intro x hx
    have hr := (fixed (lab x) x (home x)).mp hx
    by_cases eq : lab x=t
    · have hp : x ∈ P := (mem_inter.mp (rsub (by simpa [Rl,eq] using hr))).2
      exact ⟨eq,by simp [hp]⟩
    · simp [Rl,eq] at hr
  · intro x active ne
    have eq := opp (lab x) x (home x) active ne
    by_cases hp : x ∈ P <;> simp [h,eq,hp]

end Overfull.SignedTrail
