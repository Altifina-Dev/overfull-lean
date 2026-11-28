import Overfull.SignedPairing

/-! Selecting two-ended pieces from a reversible set of incidences. Opening
one label leaves the parity and signed constraints at every other label. -/

namespace Overfull.SwitchPieces
open Finset SignedTrail
open scoped Classical

variable {I L : Type*} [DecidableEq I] [DecidableEq L]

def fiber (lab : I → L) (l : L) (S : Finset I) := S.filter (fun x => lab x=l)

def charge (lab : I → L) (P : Finset I) (l : L) (S : Finset I) : ℤ :=
  ∑ x ∈ S, if lab x=l then (if x ∈ P then 1 else -1) else 0

structure Compatible (g : I → I) (lab : I → L) (P : Finset I)
    (tracked : L → Prop) (S : Finset I) : Prop where
  closed : ∀ x ∈ S, g x ∈ S
  even : ∀ l, Even (fiber lab l S).card
  zero : ∀ l, tracked l → charge lab P l S = 0

theorem charge_count (lab : I → L) (P : Finset I) (l : L) (S : Finset I) :
    charge lab P l S = (((fiber lab l S) ∩ P).card : ℤ) - ((fiber lab l S) \ P).card := by
  let F := fiber lab l S
  have pos : F.filter (fun x => x ∈ P) = F ∩ P := by ext; simp
  have neg : F.filter (fun x => x ∉ P) = F \ P := by ext; simp
  rw [charge,← sum_filter]
  change (∑ x ∈ F, if x ∈ P then (1 : ℤ) else -1) = _
  calc
    _ = ∑ x ∈ F, ((if x ∈ P then (1 : ℤ) else 0) - (if x ∉ P then 1 else 0)) := by
      apply sum_congr rfl
      intro x _
      by_cases h : x ∈ P <;> simp [h]
    _ = _ := by rw [sum_sub_distrib,← sum_filter,← sum_filter,pos,neg]; simp [F]

theorem charge_abs_le (lab : I → L) (P : Finset I) (l : L) (S : Finset I) :
    |charge lab P l S| ≤ (fiber lab l S).card := by
  rw [charge_count,abs_le]
  have := card_inter_add_card_sdiff (fiber lab l S) P
  omega

theorem fiber_diff {S A : Finset I} (sub : A ⊆ S) (lab : I → L) (l : L) :
    (fiber lab l (S \ A)).card + (fiber lab l A).card = (fiber lab l S).card := by
  have eq : fiber lab l (S \ A) = fiber lab l S \ fiber lab l A := by
    ext x; simp [fiber]; tauto
  rw [eq]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ sub)

theorem charge_diff {S A : Finset I} (sub : A ⊆ S) (lab : I → L) (P : Finset I) (l : L) :
    charge lab P l (S \ A) = charge lab P l S - charge lab P l A := sum_sdiff_eq_sub sub

theorem Compatible.diff {g : I → I} {lab : I → L} {P : Finset I} {tracked : L → Prop}
    {S A : Finset I} (hS : Compatible g lab P tracked S) (hA : Compatible g lab P tracked A)
    (gi : Function.Involutive g) (sub : A ⊆ S) : Compatible g lab P tracked (S \ A) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨xs,xa⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hS.closed x xs,fun h => xa (gi x ▸ hA.closed (g x) h)⟩
  · intro l
    obtain ⟨i,hi⟩ := hS.even l
    obtain ⟨j,hj⟩ := hA.even l
    have := fiber_diff sub lab l
    exact ⟨i-j,by omega⟩
  · intro l hl
    rw [charge_diff sub,hS.zero l hl,hA.zero l hl,sub_self]

private theorem charge_map {J : Type*} [DecidableEq J] (m : J ↪ I) (lab : I → L)
    (P : Finset I) (Q : Finset J) (l : L) (A : Finset J) (pull : ∀ x, x ∈ Q ↔ m x ∈ P) :
    charge lab P l (A.map m) = charge (fun x => lab (m x)) Q l A := by
  simp only [charge,sum_map,pull]

omit [DecidableEq I] in
private theorem fiber_map {J : Type*} (m : J ↪ I) (lab : I → L) (l : L) (A : Finset J) :
    (fiber lab l (A.map m)).card = (fiber (fun x => lab (m x)) l A).card := by
  rw [fiber,filter_map,card_map]
  rfl

/-- If all signs at the open label are taken positive, the correction
selector returns exactly two incidences there. The carrier may already be
a proper subset left by previous extractions. -/
theorem two_at_label (g : I → I) (gi : Function.Involutive g) (gf : ∀ x, g x ≠ x)
    (lab : I → L) (P : Finset I) (tracked : L → Prop) [DecidablePred tracked]
    (t : L) (S : Finset I) (compat : Compatible g lab P (fun l => tracked l ∧ l ≠ t) S)
    (nonempty : 0 < (fiber lab t S).card) :
    ∃ A ⊆ S, Compatible g lab P (fun l => tracked l ∧ l ≠ t) A ∧ (fiber lab t A).card=2 := by
  let m := Function.Embedding.subtype (fun x => x ∈ S)
  let labels (x : S) := lab (m x)
  let flip (x : S) : S := ⟨g x.val,compat.closed x.val x.property⟩
  have inv : Function.Involutive flip := fun x => Subtype.ext (gi x.val)
  have free : ∀ x, flip x ≠ x := fun x eq => gf x.val (congrArg Subtype.val eq)
  let pos := (univ : Finset S).filter (fun x => labels x=t ∨ m x ∈ P)
  let Q := (univ : Finset S).filter (fun x => m x ∈ P)
  have mp (x : S) : x ∈ Q ↔ m x ∈ P := by simp [Q]
  have image : (univ : Finset S).map m = S := attach_map_val
  have counts (l) : (fiber labels l univ).card = (fiber lab l S).card :=
    (fiber_map m lab l univ).symm.trans (congrArg (fun U => (fiber lab l U).card) image)
  have signAway (l) (ne : l ≠ t) (A : Finset S) : charge labels pos l A = charge labels Q l A := by
    apply sum_congr rfl
    intro x _
    by_cases loc : labels x=l
    · simp [loc,pos,Q,ne]
    · simp [loc]
  have signAt (A : Finset S) : charge labels pos t A = (fiber labels t A).card := by
    rw [charge,← sum_filter]
    change (∑ x ∈ fiber labels t A, _) = _
    calc
      _ = ∑ _x ∈ fiber labels t A, (1:ℤ) := by
        apply sum_congr rfl
        intro x hx
        simp [pos,(mem_filter.mp hx).2]
      _ = _ := by simp
  have eqAway l (hl : tracked l ∨ l=t) (ne : l ≠ t) :
      ((atLabel labels l) ∩ pos).card = ((atLabel labels l) \ pos).card := by
    have h := compat.zero l ⟨hl.resolve_right ne,ne⟩
    rw [← image,charge_map m lab P Q l _ mp,← signAway l ne,charge_count] at h
    exact_mod_cast sub_eq_zero.mp h
  have gt : ((atLabel labels t) \ pos).card < ((atLabel labels t) ∩ pos).card := by
    have h : 0 < charge labels pos t univ := by rw [signAt,counts]; exact_mod_cast nonempty
    rw [charge_count] at h
    exact_mod_cast sub_pos.mp h
  obtain ⟨A,closed,even,two,zeros⟩ := correction_of_counts flip inv free labels pos t
    (fun l => tracked l ∨ l=t) (Or.inr rfl) (fun l => (counts l).symm ▸ compat.even l) eqAway gt
  refine ⟨A.map m,?_,⟨?_,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact y.property
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨flip y,closed y hy,rfl⟩
  · intro l
    rw [fiber_map]; exact even l
  · rintro l ⟨hl,ne⟩
    rw [charge_map m lab P Q l A mp,← signAway l ne A]
    exact zeros l (Or.inl hl) ne
  · rw [fiber_map]
    have h : charge labels pos t A = 2 := two
    rw [signAt] at h
    exact_mod_cast h

end Overfull.SwitchPieces
