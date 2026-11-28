import Overfull.FiveOddPaths

/-! Select one of the actual three path pairings, retaining at least
one third of the original color classes. -/

namespace Overfull.FiveActual

open Finset FiveCorners ContractCircuit
open scoped Classical

variable {P E C : Type*}

theorem common_partner (A : System L P E) (R : Finset C) (es : C→Finset E)
    (O : Finset L) (x : L) (hx : x∈O) (four : O.card=4)
    (loopless : ∀ c∈R, ∀ e∈es c,(A.left e).1≠(A.right e).1)
    (parity : ∀ c∈R, ∀ v : L, Odd ((es c).filter (incident A v)).card ↔ v∈O) :
    ∃ y∈O.erase x, ∃ kept⊆R, R.card≤3*kept.card ∧ ∀ c∈kept, ShortPath A (es c) O x y := by
  classical
  let K := O.erase x
  have three : K.card=3 := by simp [K,card_erase_of_mem hx,four]
  have chooseOne (c : R) : ∃ y : K, ShortPath A (es c) O x y := by
    obtain ⟨y,hy,ok⟩ := odd_partner A (es c) O x hx four (loopless c c.property) (parity c c.property)
    exact ⟨⟨y,hy⟩,ok⟩
  choose dest legal using chooseOne
  let bucket (y : K) := (univ : Finset R).filter fun c => dest c=y
  have total : ∑ y : K, (bucket y).card=R.card := by
    have eq := sum_fiberwise (univ : Finset R) dest (fun _=>(1:ℕ))
    simpa [bucket] using eq
  have some (Q : K→ℕ) : ∃ y : K, ∀ j, Q j≤Q y := by
    have live : (univ : Finset K).Nonempty := by
      apply card_pos.mp; simp [three]
    obtain ⟨y,_,hy⟩ := exists_max_image univ Q live
    exact ⟨y,fun j=>hy j (mem_univ _)⟩
  obtain ⟨y,big⟩ := some fun j => (bucket j).card
  let lifted := (bucket y).map (Function.Embedding.subtype (fun c=>c∈R))
  have bound := sum_le_sum (s := (univ : Finset K)) (fun j _ => big j)
  rw [total,sum_const,card_univ,Fintype.card_coe,three,nsmul_eq_mul] at bound
  refine ⟨y,y.property,lifted,?_,?_,?_⟩
  · intro c hc
    obtain ⟨j,_,rfl⟩ := mem_map.mp hc
    exact j.property
  · simpa [lifted] using bound
  · intro c hc
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hc
    have eq : dest j=y := (mem_filter.mp hj).2
    exact eq ▸ legal j

end Overfull.FiveActual
