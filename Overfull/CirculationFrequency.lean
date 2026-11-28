import Overfull.CirculationEndpoints

namespace Overfull.FormalCirculation
open Overfull.Cube Finset Endpoints
open scoped Classical

variable {E V : Type} [Fintype E] [Fintype V] {k r : ℕ}
  (tail head : E → V) (g : V → Point k) (c : E → Fin r)

omit [Fintype V] in
private theorem triangle_unique (e : Edge tail head g c) (a b : Triangle E k r)
    (ha : e ∈ distributedTriangle k r tail head g c a)
    (hb : e ∈ distributedTriangle k r tail head g c b) : a=b := by
  rcases e with e | ⟨l,s⟩
  · exact (show (Sum.inl (e,0):Triangle E k r)=a from ha).symm.trans hb
  · rcases ha with ⟨u,ua,eu⟩ | ⟨u,ua,eu⟩ <;> rcases hb with ⟨v,vb,ev⟩ | ⟨v,vb,ev⟩
    · have eq := (address k r tail head g c l false).injective (congrArg Prod.snd (Sum.inl.inj (eu.symm.trans ev)))
      exact ua.symm.trans ((congrArg (owner k r tail head g c l.val false) eq).trans vb)
    · cases eu.symm.trans ev
    · cases eu.symm.trans ev
    · have eq := (address k r tail head g c l true).injective (congrArg Prod.snd (Sum.inr.inj (eu.symm.trans ev)))
      exact ua.symm.trans ((congrArg (owner k r tail head g c l.val true) eq).trans vb)

/-- This is a bound on the entire fixed list, before a remainder is chosen. -/
theorem piece_frequency (e : Edge tail head g c) :
    (univ.filter (fun i => e ∈ family (height k r tail head g c)
      (distributedTriangle k r tail head g c) i)).card ≤ 4 := by
  classical
  let h := height k r tail head g c
  let tri := distributedTriangle k r tail head g c
  let T := univ.filter (fun i => e ∈ tri i)
  have th : T.card≤1 := card_le_one.mpr (fun a ha b hb =>
    triangle_unique tail head g c e a b (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  let dg := univ.filter (fun d : Digons h => e ∈ family h tri (.inr d))
  have de : dg.card≤3 := by
    dsimp only [dg]
    clear th T
    cases e with
    | inl e =>
      have empty : ∀ d : Digons h, Sum.inl e ∉ family h tri (.inr d) := by
        rintro ⟨l,d⟩ ⟨s,hs,eq⟩
        cases eq
      simp [empty]
    | inr e =>
      obtain ⟨l,s⟩ := e
      let F := univ.filter (fun a : Digon (lastStage (h l)) (Point (h l+1)) => s ∈ a.ports (cubeFlip (h l)))
      have cap : F.card≤3 := digon_frequency _ _ (fun t =>
        schedule_involutive _ _ (List.getElem_mem (by
          have ht := t.isLt
          rw [schedule_length]
          unfold lastStage at ht
          omega))) s
      have sub : univ.filter (fun d : Digons h => Sum.inr ⟨l,s⟩ ∈ family h tri (.inr d)) ⊆ F.image (Sigma.mk l) := by
        rintro ⟨j,d⟩ hd
        obtain ⟨s',hit,eq⟩ := (mem_filter.mp hd).2
        have same : (Sigma.mk l s : Copies h)=⟨j,s'⟩ := Sum.inr.inj eq
        cases same
        exact mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,hit⟩,rfl⟩
      exact (card_le_card sub).trans (card_image_le.trans cap)
  have split : univ.filter (fun i => e ∈ family h tri i) ⊆
      T.image (Sum.inl (β:=Digons h)) ∪ dg.image (Sum.inr (α:=Triangle E k r)) := by
    rintro (t|d) hi
    · exact mem_union_left _ (mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,rfl⟩)
  exact (card_le_card split).trans ((card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (Nat.add_le_add th de)))

end Overfull.FormalCirculation
