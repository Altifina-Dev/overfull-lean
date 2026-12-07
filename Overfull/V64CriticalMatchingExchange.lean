import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max

/-! A matching represented by its mate involution. Fixed points are the
missed vertices. The two edit operations are used in the maximum-matching
argument inside a block of Corollary 12.1(2). -/

namespace Overfull.V64.CriticalMatching

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {J : SimpleGraph V}

structure Pairing (J : SimpleGraph V) where
  mate : V → V
  inv : Function.Involutive mate
  edge : ∀ x, mate x ≠ x → J.Adj x (mate x)

namespace Pairing

noncomputable instance : Fintype (Pairing J) := Fintype.ofInjective Pairing.mate (by
  rintro ⟨f,_,_⟩ ⟨g,_,_⟩ eq
  cases eq
  rfl)

def empty (J : SimpleGraph V) : Pairing J := ⟨id,fun _ => rfl,fun x h => (h (rfl : id x = x)).elim⟩

noncomputable def missed (N : Pairing J) : Finset V := univ.filter fun x => N.mate x = x

@[simp] theorem mem_missed (N : Pairing J) (x : V) : x ∈ N.missed ↔ N.mate x = x := by simp [missed]

noncomputable def pair (N : Pairing J) {u v : V} (hu : N.mate u = u) (hv : N.mate v = v)
    (adj : J.Adj u v) : Pairing J := by
  let f (x : V) := if x = u then v else if x = v then u else N.mate x
  have uv := adj.ne
  have fu : f u = v := by simp [f]
  have fv : f v = u := by simp [f,Ne.symm uv]
  refine ⟨f,?_,?_⟩
  · intro x
    by_cases xu : x = u
    · simp only [xu,fu,fv]
    by_cases xv : x = v
    · simp only [xv,fv,fu]
    have nu : N.mate x ≠ u := fun h => xu (N.inv.injective (h.trans hu.symm))
    have nv : N.mate x ≠ v := fun h => xv (N.inv.injective (h.trans hv.symm))
    simp [f,xu,xv,nu,nv,N.inv x]
  · intro x ne
    by_cases xu : x = u
    · simpa only [xu,fu] using adj
    by_cases xv : x = v
    · simpa only [xv,fv] using adj.symm
    simpa only [f,ite_eq_right xu,ite_eq_right xv] using N.edge x (by simpa [f,xu,xv] using ne)

theorem missed_pair (N : Pairing J) {u v : V} (hu hv) (adj : J.Adj u v) :
    (N.pair hu hv adj).missed = (N.missed.erase u).erase v := by
  ext x
  by_cases xu : x = u <;> by_cases xv : x = v <;> simp_all [pair,adj.ne,Ne.symm adj.ne]

noncomputable def unpair (N : Pairing J) (u : V) : Pairing J := by
  let f (x : V) := if x = u ∨ x = N.mate u then x else N.mate x
  refine ⟨f,?_,?_⟩
  · intro x
    by_cases h : x = u ∨ x = N.mate u
    · simp [f,h]
    have other : ¬ (N.mate x = u ∨ N.mate x = N.mate u) := by
      rintro (eq | eq)
      · exact h (Or.inr ((N.inv x).symm.trans (congrArg N.mate eq)))
      · exact h (Or.inl (N.inv.injective eq))
    simp [f,h,other,N.inv x]
  · intro x
    by_cases h : x = u ∨ x = N.mate u
    · simp [f,h]
    · simpa [f,h] using N.edge x

theorem missed_unpair (N : Pairing J) (u : V) :
    (N.unpair u).missed = insert u (insert (N.mate u) N.missed) := by
  ext x
  by_cases h : x = u ∨ x = N.mate u <;> simp [unpair,h] <;> tauto

end Pairing
end Overfull.V64.CriticalMatching
