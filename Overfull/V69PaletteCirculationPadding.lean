import Overfull.V69PaletteCirculationDigons

/-! Simultaneous completion by the prelisted digons on all auxiliary links.
A triangle has exclusive ownership of each arc copy that it uses. -/

namespace Overfull.V69.Palette.Circulation
open Finset
open scoped Classical

variable {L E I : Type*} {k : ℕ} (width : L → ℕ)
abbrev AuxCopies := (l : L) × Ports (width l)
abbrev Arcs := E ⊕ AuxCopies width
variable (T : ∀ l, Templates k (width l))
abbrev ListedDigons := (l : L) × Digons (T l)

def family (owner : Arcs (E := E) width → Option I) :
    I ⊕ ListedDigons width T → Set (Arcs (E := E) width)
  | .inl t => {e | owner e = some t}
  | .inr ⟨l,d⟩ => {e | ∃ z ∈ digonEnds (T l) d, e = .inr ⟨l,z⟩}

def used (owner : Arcs (E := E) width → Option I) (keep : I → Prop) (e : Arcs (E := E) width) : Prop :=
  ∃ t, keep t ∧ owner e = some t

/-- All unselected auxiliary copies are covered by digons. The sole
arithmetic premise is equality of the numbers of selected optional arcs
in the two directions of each link. -/
theorem complete_padding (owner : Arcs (E := E) width → Option I) (keep : I → Prop) (S : Set E)
    (old : ∀ e, used width owner keep (.inl e) ↔ e ∈ S)
    (permanent : ∀ l j, owner (.inr ⟨l,.inl (false,j)⟩) = none ∧
      owner (.inr ⟨l,.inr (false,j)⟩) = none)
    (balance : ∀ l, (univ.filter (fun j => used width owner keep (.inr ⟨l,.inl (true,j)⟩))).card =
      (univ.filter (fun j => used width owner keep (.inr ⟨l,.inr (true,j)⟩))).card) :
    ∃ select, ExactCover (family width T owner) select (Sum.elim S (fun _ => True)) := by
  let A (l : L) := (univ.filter (fun j => used width owner keep (.inr ⟨l,.inl (true,j)⟩)))ᶜ
  let B (l : L) := (univ.filter (fun j => used width owner keep (.inr ⟨l,.inr (true,j)⟩)))ᶜ
  have eq (l : L) : (A l).card = (B l).card := by simp only [A,B,card_compl,balance]
  choose matching covers using (fun l => digon_cover (T l) (A l) (B l) (eq l))
  have free (l : L) (z : Ports (width l)) :
      z ∈ remains (A l) (B l) ↔ ¬used width owner keep (.inr ⟨l,z⟩) := by
    rcases z with ⟨b,j⟩ | ⟨b,j⟩
    · change (b,j) ∈ Template.retained (A l) ↔ _
      rw [retained_iff]
      cases b
      · simp [used,(permanent l j).1]
      · simp [A]
    · change (b,j) ∈ Template.retained (B l) ↔ _
      rw [retained_iff]
      cases b
      · simp [used,(permanent l j).2]
      · simp [B]
  let select := Sum.elim keep (fun d : ListedDigons width T => matching d.1 d.2)
  refine ⟨select,?_,?_⟩
  · intro j hj e he
    cases e with
    | inr => trivial
    | inl e =>
      cases j with
      | inl t => exact (old e).mp ⟨t,hj,he⟩
      | inr d => obtain ⟨_,_,wrong⟩ := he; cases wrong
  · intro e he
    by_cases taken : used width owner keep e
    · obtain ⟨t,kt,et⟩ := taken
      refine ⟨.inl t,⟨kt,et⟩,?_⟩
      rintro (q | ⟨l,d⟩) ⟨kd,hd⟩
      · exact congrArg Sum.inl (Option.some.inj (hd.symm.trans et))
      · obtain ⟨z,hz,rfl⟩ := hd
        exact ((free l z).mp ((covers l).1 d kd hz) ⟨t,kt,et⟩).elim
    · cases e with
      | inl e => exact (taken ((old e).mpr he)).elim
      | inr e =>
        obtain ⟨l,z⟩ := e
        obtain ⟨d,hd,only⟩ := (covers l).2 z ((free l z).mpr taken)
        refine ⟨.inr ⟨l,d⟩,⟨hd.1,z,hd.2,rfl⟩,?_⟩
        rintro (t | ⟨l',d'⟩) ⟨kt,ht⟩
        · exact (taken ⟨t,kt,ht⟩).elim
        · obtain ⟨z',hz',eq'⟩ := ht
          have same : (⟨l,z⟩ : AuxCopies width) = ⟨l',z'⟩ := Sum.inr.inj eq'
          cases same
          exact congrArg (fun q => Sum.inr (Sigma.mk l q)) (only _ ⟨kt,hz'⟩)

/-- Each optional or permanent arc belongs to at most `k` digons and to
at most one private triangle. -/
theorem frequency [Fintype L] [Fintype I] (owner : Arcs (E := E) width → Option I) (e : Arcs width) :
    (univ.filter (fun a => e ∈ family width T owner a)).card ≤ k+1 := by
  classical
  have tris : (univ.filter (fun t => owner e = some t)).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro t q ht hq
    exact Option.some.inj ((mem_filter.mp ht).2.symm.trans (mem_filter.mp hq).2)
  let D := univ.filter (fun d : ListedDigons width T => e ∈ family width T owner (.inr d))
  have dig : D.card ≤ k := by
    cases e with
    | inl x =>
      have empty : D = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro d hd
        obtain ⟨_,_,wrong⟩ := (mem_filter.mp hd).2
        cases wrong
      simp [empty]
    | inr e =>
      obtain ⟨l,z⟩ := e
      let F := univ.filter (fun d : Digons (T l) => z ∈ digonEnds (T l) d)
      have sub : D ⊆ F.image (Sigma.mk l) := by
        rintro ⟨l',d⟩ hd
        obtain ⟨z',hit,eq⟩ := (mem_filter.mp hd).2
        have same : (⟨l,z⟩ : AuxCopies width) = ⟨l',z'⟩ := Sum.inr.inj eq
        cases same
        exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hit⟩)
      exact ((card_le_card sub).trans card_image_le).trans (digon_frequency (T l) z)
  have both : (univ.filter (fun a => e ∈ family width T owner a)).card =
    (univ.filter (fun t => owner e = some t)).card + D.card := by
    simp only [D,card_filter,Fintype.sum_sum_type]
    congr 1
    apply sum_congr rfl; intro t _
    by_cases h : owner e = some t <;> simp [family,h]
  omega

end Overfull.V69.Palette.Circulation
