import LeanPool.Vizing.Endpoints
import Mathlib.Tactic.Linarith

/-! The open alternating trail used to correct a signed part in §3.
Each dart has an opposite end on its edge. Local pairings at labels form a
second involution, with fixed points precisely at unpaired ends. -/

namespace Overfull.SignedTrail
open Finset SimpleGraph
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem card_pairs (S : Finset I) (g : I → I) (inv : Function.Involutive g)
    (closed : ∀ x ∈ S, g x ∈ S) (free : ∀ x ∈ S, g x ≠ x) : Even S.card := by
  classical
  let rank := Fintype.equivFin I
  let low := S.filter (fun x => rank x < rank (g x))
  have eq : low.image g = S \ low := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨inside,order⟩ := mem_filter.mp hy
      exact mem_sdiff.mpr ⟨closed y inside,fun bad => (not_lt_of_ge order.le) (by simpa [inv y] using (mem_filter.mp bad).2)⟩
    · intro hx
      obtain ⟨inside,out⟩ := mem_sdiff.mp hx
      have smaller : rank (g x) < rank x := lt_of_le_of_ne
        (le_of_not_gt (fun big => out (mem_filter.mpr ⟨inside,big⟩)))
        (fun eq => free x inside (rank.injective eq))
      exact mem_image.mpr ⟨g x,mem_filter.mpr ⟨closed x inside,by simpa [inv x] using smaller⟩,inv x⟩
  have h := congrArg Finset.card eq
  have sub : low ⊆ S := filter_subset ..
  rw [card_image_of_injective _ inv.injective,card_sdiff_of_subset sub] at h
  have := card_le_card sub
  exact ⟨low.card,by omega⟩

private def alternating (g h : I → I) (gi : Function.Involutive g) (hi : Function.Involutive h) : SimpleGraph I where
  Adj x y := x ≠ y ∧ (g x=y ∨ h x=y)
  symm := ⟨by rintro x y ⟨ne,rfl|rfl⟩; exact ⟨ne.symm,Or.inl (gi x)⟩; exact ⟨ne.symm,Or.inr (hi x)⟩⟩
  loopless := ⟨fun _ v => v.1 rfl⟩

/-- A component containing an unpaired dart has exactly two such darts.
Selecting all its edges is a valid switch, including for loops of the
quotient multigraph since their two darts are distinct. -/
theorem two_ends (g h : I → I) (gi : Function.Involutive g) (hi : Function.Involutive h)
    (noFix : ∀ x, g x ≠ x) (a : I) (unpaired : h a = a) :
    ∃ S : Finset I, a ∈ S ∧ (∀ x ∈ S, g x ∈ S) ∧ (∀ x ∈ S, h x ∈ S) ∧
      (S.filter (fun x => h x=x)).card=2 := by
  classical
  let J := alternating g h gi hi
  let S := univ.filter (fun x => J.Reachable a x)
  have mem (x : I) : x ∈ S ↔ J.Reachable a x := by simp [S]
  have ga (x : I) : J.Adj x (g x) := ⟨(noFix x).symm,Or.inl rfl⟩
  have gs x (hx : x ∈ S) := (mem _).mpr (((mem _).mp hx).trans (ga x).reachable)
  have hs x (hx : x ∈ S) : h x ∈ S := by
    by_cases eq : h x=x
    · rwa [eq]
    · exact (mem _).mpr (((mem _).mp hx).trans (show J.Adj x (h x) from ⟨Ne.symm eq,Or.inr rfl⟩).reachable)
  have maxD (x : I) : J.degree x ≤ 2 := by
    rw [← J.card_neighborFinset_eq_degree]
    apply (card_le_card (t := {g x,h x}) _).trans card_le_two
    intro y hy
    obtain ⟨_,e|e⟩ := (J.mem_neighborFinset x y).mp hy
    · simp [←e]
    · simp [←e]
  have endD x (eq : h x=x) : J.degree x ≤ 1 := by
    rw [← J.card_neighborFinset_eq_degree]
    apply (card_le_card (t := {g x}) _).trans (card_singleton (g x)).le
    intro y hy
    obtain ⟨ne,e|e⟩ := (J.mem_neighborFinset x y).mp hy
    · simp [e]
    · exact (ne (eq.symm.trans e)).elim
  let ends := S.filter (fun x => h x=x)
  have cap : ends.card ≤ 2 := by
    by_contra! bad
    obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp bad
    obtain ⟨rx,ex⟩ := mem_filter.mp hx
    obtain ⟨ry,ey⟩ := mem_filter.mp hy
    obtain ⟨rz,ez⟩ := mem_filter.mp hz
    exact LeanPool.Vizing.no_three_endpoints maxD xy xz yz (endD x ex) (endD y ey) (endD z ez)
      (((mem _).mp rx).symm.trans ((mem _).mp ry)) (((mem _).mp rx).symm.trans ((mem _).mp rz))
  have inside : a ∈ S := (mem a).mpr .rfl
  have positive : 0 < ends.card := card_pos.mpr ⟨a,mem_filter.mpr ⟨inside,unpaired⟩⟩
  have aEven := card_pairs S g gi gs (fun x _ => noFix x)
  let rest := S.filter (fun x => ¬h x=x)
  have rEven := card_pairs rest h hi (fun x hx =>
    mem_filter.mpr ⟨hs x (mem_filter.mp hx).1,fun eq => (mem_filter.mp hx).2 ((hi x).symm.trans eq).symm⟩)
    (fun _ hx => (mem_filter.mp hx).2)
  have counts : ends.card + rest.card = S.card := card_filter_add_card_filter_not ..
  obtain ⟨k,hk⟩ := aEven
  obtain ⟨l,hl⟩ := rEven
  exact ⟨S,inside,gs,hs,by change ends.card=2; omega⟩

omit [Fintype I] in
/-- Within the selected component every pair of opposite contributions
cancels, leaving precisely the sum over the unpaired incidences. -/
theorem signed_sum (S : Finset I) (h : I → I) (hi : Function.Involutive h)
    (closed : ∀ x ∈ S, h x ∈ S) (weight : I → ℤ)
    (cancel : ∀ x ∈ S, h x ≠ x → weight (h x) = -weight x) :
    ∑ x ∈ S, weight x = ∑ x ∈ S.filter (fun x => h x=x), weight x := by
  classical
  let rest := S.filter (fun x => ¬h x=x)
  have move x (hx : x ∈ rest) : h x ∈ rest :=
    mem_filter.mpr ⟨closed x (mem_filter.mp hx).1,fun eq => (mem_filter.mp hx).2 ((hi x).symm.trans eq).symm⟩
  have sum' : (∑ x ∈ rest, weight x) = ∑ x ∈ rest, weight (h x) :=
    sum_bij' (fun x _ => h x) (fun x _ => h x) move move (fun x _ => hi x) (fun x _ => hi x)
      (fun x _ => by rw [hi])
  have neg : (∑ x ∈ rest, weight (h x)) = -∑ x ∈ rest, weight x := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun x hx => cancel x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have sums := sum_filter_add_sum_filter_not S (fun x => h x=x) weight
  change _ + (∑ x ∈ rest, weight x) = _ at sums
  omega

/-- Select entire alternating paths. The switch gives two positive
incidences at the intended label, zero net change at each previously fixed
signed label, and an even number of ends at every label. -/
theorem correction {L : Type*} [DecidableEq L] (g h : I → I) (gi : Function.Involutive g)
    (hi : Function.Involutive h) (noFix : ∀ x, g x ≠ x) (a : I) (unpaired : h a=a)
    (lab : I → L) (t : L) (tracked : L → Prop) (sign : I → ℤ)
    (target : tracked t) (localPair : ∀ x, lab (h x)=lab x)
    (free : ∀ x, h x=x → lab x=t ∧ sign x=1)
    (opposite : ∀ x, tracked (lab x) → h x ≠ x → sign (h x) = -sign x) :
    ∃ S : Finset I, (∀ x ∈ S, g x ∈ S) ∧ (∀ l, Even (S.filter (fun x => lab x=l)).card) ∧
      (∑ x ∈ S, (if lab x=t then sign x else 0))=2 ∧
      ∀ l, tracked l → l ≠ t → (∑ x ∈ S, (if lab x=l then sign x else 0))=0 := by
  obtain ⟨S,_,gs,hs,count⟩ := two_ends g h gi hi noFix a unpaired
  let ends := S.filter (fun x => h x=x)
  have endData x (hx : x ∈ ends) := free x (mem_filter.mp hx).2
  have sums (l) (hl : tracked l) : (∑ x ∈ S, (if lab x=l then sign x else 0)) =
      ∑ x ∈ ends, (if t=l then (1:ℤ) else 0) := by
    apply (signed_sum S h hi hs _ ?_).trans
    · apply sum_congr rfl
      intro x hx
      rw [(endData x hx).1,(endData x hx).2]
    · intro x _ hx
      simp only [localPair x]
      by_cases yes : lab x=l
      · simp [yes,opposite x (yes ▸ hl) hx]
      · simp [yes]
  refine ⟨S,gs,?_,by simpa [ends,count] using sums t target,fun l hl neq => by simpa [Ne.symm neq] using sums l hl⟩
  intro l
  let part := S.filter (fun x => lab x=l)
  have partClosed x (hx : x ∈ part) : h x ∈ part :=
    mem_filter.mpr ⟨hs x (mem_filter.mp hx).1,(localPair x).trans (mem_filter.mp hx).2⟩
  by_cases eq : l=t
  · let rest := part.filter (fun x => h x≠x)
    have rem := card_pairs rest h hi (fun x hx =>
      mem_filter.mpr ⟨partClosed x (mem_filter.mp hx).1,fun fix => (mem_filter.mp hx).2 ((hi x).symm.trans fix).symm⟩)
      (fun _ hx => (mem_filter.mp hx).2)
    have endEq : part.filter (fun x => h x=x)=ends := by
      ext x
      simp only [part,ends,mem_filter]
      exact ⟨fun ⟨⟨hs,_⟩,e⟩ => ⟨hs,e⟩,fun ⟨hs,e⟩ => ⟨⟨hs,(free x e).1.trans eq.symm⟩,e⟩⟩
    have num := card_filter_add_card_filter_not (s := part) (fun x => h x=x)
    rw [endEq,count] at num
    obtain ⟨k,hk⟩ := rem
    change 2+rest.card=part.card at num
    exact ⟨k+1,by change part.card=_; omega⟩
  · exact card_pairs part h hi partClosed (fun x hx fix => eq ((mem_filter.mp hx).2.symm.trans (free x fix).1))

end Overfull.SignedTrail
