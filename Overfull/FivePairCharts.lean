import Overfull.FiveTargetPairs
import Overfull.FiveCommonPair

/-! Constructing the auxiliary types from the actual parity target.
There are zero, one or two types. In the last case their first pair
is the physical pair chosen by the most frequent short path. -/

namespace Overfull.BoundaryCrossing

open Finset SimpleGraph FiveActual FiveCorners
open scoped Classical

variable {V B : Type} [Fintype V] [Fintype B]

theorem odd_label_count (old : V→Option B) (component : B→L) (lab : V→L) (p : B→ℕ)
    [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj] (d : ℕ) (large : 0<d)
    (odd : ∀ s,target old component lab p s%2=1 → d≤(graphCutEdges J (portion lab s)).card) :
    let O := oddLabels old component lab p
    O.card=0 ∨ O.card=2 ∨ O.card=4 := by
  classical
  let O := oddLabels old component lab p
  let all (_ : L) := true
  have empty : graphCutEdges J (portion lab all)=∅ := by
    ext e
    simp [graphCutEdges,portion,all]
  have even : target old component lab p all%2≠1 := by
    intro bad
    have le := odd all bad
    rw [empty,card_empty] at le
    omega
  have eq := target_odd_count old component lab p all
  have clean : O.filter (fun i=>all i=true)=O := by simp [all]
  change _=(O.filter _).card%2 at eq; rw [clean] at eq
  have cap : O.card≤5 := (card_le_univ O).trans_eq (Fintype.card_fin 5)
  change O.card=0 ∨ O.card=2 ∨ O.card=4
  omega

noncomputable def noPair (O : Finset L) (size : O.card=0) : Empty×Bool ≃ O :=
  Fintype.equivOfCardEq (by simp [size])

noncomputable def onePair (O : Finset L) (size : O.card=2) : Unit×Bool ≃ O :=
  Fintype.equivOfCardEq (by simp [size])

/-- A precise chart on the four odd labels whose first type has the
specified ends. Its second type pairs the other two labels. -/
theorem twoPairs (O : Finset L) (size : O.card=4) {x y : L} (hx : x∈O) (hy : y∈O) (ne : x≠y) :
    ∃ φ : Bool×Bool ≃ O, (φ (false,false)).val=x ∧ (φ (false,true)).val=y := by
  classical
  let rest := (O.erase x).erase y
  have yx : y∈O.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
  have two : rest.card=2 := by simp [rest,card_erase_of_mem yx,card_erase_of_mem hx,size]
  let g : Bool ≃ rest := Fintype.equivOfCardEq (by simp [two])
  let φ (u : Bool×Bool) : O := match u with
    | (false,false) => ⟨x,hx⟩
    | (false,true) => ⟨y,hy⟩
    | (true,b) => ⟨(g b).val,mem_of_mem_erase (mem_of_mem_erase (g b).property)⟩
  have distinct (b : Bool) : (g b).val≠x ∧ (g b).val≠y :=
    ⟨(mem_erase.mp (mem_erase.mp (g b).property).2).1,(mem_erase.mp (g b).property).1⟩
  have inject : Function.Injective φ := by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    have e := congrArg Subtype.val eq
    cases a <;> cases c
    · cases b <;> cases d <;> simp_all [φ]
    · cases b <;> simp [φ] at e
      · exact ((distinct d).1 e.symm).elim
      · exact ((distinct d).2 e.symm).elim
    · cases d <;> simp [φ] at e
      · exact ((distinct b).1 e).elim
      · exact ((distinct b).2 e).elim
    · exact Prod.ext rfl (g.injective (Subtype.ext e))
  have surj : Function.Surjective φ := by
    intro u
    by_cases x0 : u.val=x
    · exact ⟨(false,false),Subtype.ext x0.symm⟩
    by_cases y0 : u.val=y
    · exact ⟨(false,true),Subtype.ext y0.symm⟩
    let z : rest := ⟨u.val,mem_erase.mpr ⟨y0,mem_erase.mpr ⟨x0,u.property⟩⟩⟩
    obtain ⟨b,eb⟩ := g.surjective z
    exact ⟨(true,b),Subtype.ext (congrArg (fun a : rest=>a.val) eb)⟩
  exact ⟨Equiv.ofBijective φ ⟨inject,surj⟩,rfl,rfl⟩

end Overfull.BoundaryCrossing
