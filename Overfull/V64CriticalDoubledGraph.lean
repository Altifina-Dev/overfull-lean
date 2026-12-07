import Overfull.V64CriticalMatchingCriterion

/-! The auxiliary simple graph of Corollary 12.1(2): remove the matching
pairs and give the unique missed vertex a second copy. -/

namespace Overfull.V64.CriticalMatching

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {H : SimpleGraph V}

def base (y : V) (x : Option V) : V := x.getD y

def doubled (N : Pairing H) (y : V) : SimpleGraph (Option V) where
  Adj a b := H.Adj (base y a) (base y b) ∧ N.mate (base y a) ≠ base y b
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun eq => h.2 ((congrArg N.mate eq).symm.trans (N.inv _))⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem degree_base_le (N : Pairing H) (y : V) (a : Option V) :
    H.degree (base y a) ≤ (doubled N y).degree a + 1 := by
  let v := base y a
  let S := (H.neighborFinset v).erase (N.mate v)
  have incl : S.image some ⊆ (doubled N y).neighborFinset a := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    obtain ⟨ne,adj⟩ := mem_erase.mp hw
    exact ((doubled N y).mem_neighborFinset ..).mpr ⟨(H.mem_neighborFinset ..).mp adj,ne.symm⟩
  have bound := card_le_card incl
  rw [card_image_of_injective _ (Option.some_injective V)] at bound
  have card : H.degree v ≤ S.card+1 := by
    by_cases h : N.mate v ∈ H.neighborFinset v
    · exact (card_erase_add_one h).symm.le
    · simp [S,erase_eq_of_notMem h]
  exact card.trans (Nat.add_le_add_right bound 1)

theorem degree_base_copy (N : Pairing H) {y : V} (fixed : N.mate y = y)
    (a : Option V) (eq : base y a = y) :
    H.degree y ≤ (doubled N y).degree a := by
  have incl : (H.neighborFinset y).image some ⊆ (doubled N y).neighborFinset a := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    have adj := (H.mem_neighborFinset ..).mp hw
    apply ((doubled N y).mem_neighborFinset ..).mpr
    change H.Adj (base y a) w ∧ N.mate (base y a) ≠ w
    rw [eq,fixed]
    exact ⟨adj,adj.ne⟩
  simpa [card_image_of_injective _ (Option.some_injective V)] using card_le_card incl

omit [Fintype V] in
theorem base_image_card (y : V) (S : Finset (Option V)) :
    S.card ≤ (S.image (base y)).card + 1 := by
  let F := S.erase none
  have inj : Set.InjOn (base y) F := by
    rintro (a | a) ha (b | b) hb eq
    · rfl
    · exact ((mem_erase.mp ha).1 rfl).elim
    · exact ((mem_erase.mp hb).1 rfl).elim
    · exact congrArg some eq
  have le : F.card ≤ (S.image (base y)).card := by
    rw [← card_image_of_injOn inj]
    exact card_le_card (image_subset_image (erase_subset _ _))
  by_cases present : none ∈ S
  · have eq : F.card+1 = S.card := card_erase_add_one present
    omega
  · simpa [F,erase_eq_of_notMem present] using le.trans (Nat.le_succ _)

omit [Fintype V] in
theorem base_image_card_of_no_copy (y : V) (S : Finset (Option V)) (absent : none ∉ S) :
    (S.image (base y)).card = S.card := by
  apply card_image_of_injOn
  rintro (a | a) ha (b | b) hb eq
  · rfl
  · exact (absent ha).elim
  · exact (absent hb).elim
  · exact congrArg some eq

end Overfull.V64.CriticalMatching
