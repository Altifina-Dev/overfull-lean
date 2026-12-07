import Overfull.V64BoundaryAlternative

/-! Recover the named Petersen quotient of a regular obstruction as the
actual contraction on all original vertices, with all fiber sizes. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] {G : Overfull.V64.Multigraph V E}
variable {R : Overfull.V64.Multigraph PetersenVertex F}

theorem PetersenQuotient.whole_projection {k : ℕ} {X : Fin k → Finset V}
    (quotient : G.PetersenQuotient univ X R none) :
    ∃ (π : V → PetersenVertex) (labels : Fin k ↪ PetersenVertex),
      (∀ i, vertexFiber π (labels i) = X i) ∧
      (∀ w ∉ Set.range labels, ∃ v, vertexFiber π w = {v}) ∧
      ∀ a b, (G.contract π).multiplicity a b = R.multiplicity a b := by
  classical
  obtain ⟨p,l,block,single,pairs⟩ := quotient
  let π (v : V) := p ⟨v,mem_univ _⟩
  refine ⟨π,l,?_,?_,?_⟩
  · intro i
    ext v
    rw [mem_vertexFiber,(block i).2,mem_filter]
    simp [π]
  · intro w hw
    have count := single w hw
    rw [ite_eq_right (Option.some_ne_none w)] at count
    obtain ⟨v,hv⟩ := card_eq_one.mp count
    refine ⟨v.val,?_⟩
    ext a
    have m := Finset.ext_iff.mp hv ⟨a,mem_univ _⟩
    simpa [π,Subtype.ext_iff] using m
  · intro a b
    by_cases same : a = b
    · subst b
      rw [multiplicity_self,multiplicity_self]
    have pcount := pairs a b same (Option.some_ne_none a) (Option.some_ne_none b)
    trans (univ.filter fun e : E => (π (G.ends e).1,π (G.ends e).2) = (a,b) ∨
      (π (G.ends e).1,π (G.ends e).2) = (b,a)).card
    · convert G.multiplicity_contract π same using 1
      · congr 2
        exact Subsingleton.elim _ _
      · congr 3
    · refine Eq.trans ?_ pcount
      apply congrArg card
      ext e
      simp [π]

end Overfull.V64.Multigraph
