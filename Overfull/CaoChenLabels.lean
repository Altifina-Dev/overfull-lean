import Overfull.CaoChenArms

/-! Extend a finite list of distinct, already assigned marks, preserving their indices. -/
namespace Overfull.CaoChen
open Finset

theorem extend_labels {α : Type*} [Fintype α] {k n : ℕ} (f : Fin k ↪ α)
    (hkn : k≤n) (size : n≤Fintype.card α) :
    ∃ g : Fin n ↪ α, ∀ i : Fin k, g (i.castLE hkn)=f i := by
  classical
  let S := univ.map f
  have cs : S.card=k := by simp [S]
  have room : n-k≤Sᶜ.card := by rw [card_compl,cs]; omega
  obtain ⟨T,sub,cT⟩ := exists_subset_card_eq room
  let b : Fin (n-k) ≃ ↥T :=
    (Fintype.equivFinOfCardEq (by simpa using cT : Fintype.card ↥T=n-k)).symm
  let e : Fin (n-k) ↪ α := ⟨fun j => (b j).val,Subtype.val_injective.comp b.injective⟩
  have apart (i : Fin k) (j : Fin (n-k)) : f i≠e j := by
    intro eq
    apply mem_compl.mp (sub (b j).property)
    change e j∈S
    rw [←eq]
    exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  let g (i : Fin n) := if h : i.val<k then f ⟨_,h⟩ else e ⟨i.val-k,by omega⟩
  have inj : Function.Injective g := by
    intro i j eq
    apply Fin.ext
    by_cases hi : i.val<k <;> by_cases hj : j.val<k
    · simp only [g,dite_eq_left hi,dite_eq_left hj] at eq
      exact congrArg (fun z : Fin k => z.val) (f.injective eq)
    · exact (apart _ _ (by simpa only [g,dite_eq_left hi,dite_eq_right hj] using eq)).elim
    · exact (apart _ _ (by simpa only [g,dite_eq_right hi,dite_eq_left hj] using eq.symm)).elim
    · simp only [g,dite_eq_right hi,dite_eq_right hj] at eq
      have same := congrArg Fin.val (e.injective eq)
      change i.val-k=j.val-k at same
      omega
  exact ⟨⟨g,inj⟩,fun i => by change g (i.castLE hkn)=f i; simp [g,i.isLt]⟩

theorem extend_list {α : Type*} [Fintype α] {n : ℕ} (xs : List α) (nd : xs.Nodup)
    (hn : xs.length≤n) (size : n≤Fintype.card α) :
    ∃ g : Fin n ↪ α, ∀ i : Fin xs.length, g (i.castLE hn)=xs.get i :=
  extend_labels ⟨xs.get,nd.injective_get⟩ hn size

end Overfull.CaoChen
