import Overfull.FiveActual

/-! With four odd labels among five, the path joining a specified odd
label to another odd label can always be chosen to have length one
or two. In the second case its middle is the sole even label. -/

namespace Overfull.FiveActual

open Finset ContractCircuit FiveCorners
open scoped Classical

variable {P E I : Type*} (A : System L P E)

def ShortPath (es : Finset E) (oddLabels : Finset L) (x y : L) :=
  (∃ e∈es, joins A e x y) ∨ ∃ z∉oddLabels, ∃ e∈es, ∃ f∈es,
    e≠f ∧ joins A e x z ∧ joins A f z y

private theorem other_end {e : E} {u : L} (loopless : (A.left e).1≠(A.right e).1) (hit : incident A u e) :
    ∃ v : L, v≠u ∧ joins A e u v := by
  rcases hit with l|r
  · exact ⟨(A.right e).1,fun h => loopless (l.trans h.symm),Or.inl ⟨l,rfl⟩⟩
  · exact ⟨(A.left e).1,fun h => loopless (h.trans r.symm),Or.inr ⟨rfl,r⟩⟩

private theorem hits_right {e : E} {x y : L} (h : joins A e x y) : incident A y e :=
  h.elim (fun p => Or.inr p.2) (fun p => Or.inl p.1)

/-- The actual path edge or edges are selected from the given color
class. No separate existence hypothesis on paths or pairings is needed. -/
theorem odd_partner (es : Finset E) (O : Finset L) (x : L) (hx : x∈O) (four : O.card=4)
    (loopless : ∀ e∈es,(A.left e).1≠(A.right e).1)
    (parities : ∀ v : L, Odd (es.filter (incident A v)).card ↔ v∈O) :
    ∃ y∈O.erase x, ShortPath A es O x y := by
  classical
  have only : Oᶜ.card=1 := by rw [card_compl,four]; decide
  obtain ⟨z,zdef⟩ := card_eq_one.mp only
  have exceptional (v : L) : v∉O ↔ v=z := by
    have hc : v∈Oᶜ ↔ v=z := by rw [zdef,mem_singleton]
    simpa using hc
  have nz : z∉O := (exceptional z).mpr rfl
  have xz : x≠z := fun eq => nz (eq ▸ hx)
  by_contra! no
  have toZ (e : E) (he : e∈es) (hit : incident A x e) : joins A e x z := by
    obtain ⟨u,ux,path⟩ := other_end A (loopless e he) hit
    by_cases odd : u∈O
    · exact (no u (mem_erase.mpr ⟨ux,odd⟩) (Or.inl ⟨e,he,path⟩)).elim
    · exact (exceptional u).mp odd ▸ path
  have pos : 0<(es.filter (incident A x)).card := by obtain ⟨j,hj⟩ := (parities x).mpr hx; omega
  obtain ⟨first,hfirst⟩ := card_pos.mp pos
  obtain ⟨esFirst,hitsX⟩ := mem_filter.mp hfirst
  have leg := toZ first esFirst hitsX
  have same : es.filter (incident A z)=es.filter (incident A x) := by
    apply filter_congr; intro e he
    constructor
    · intro hit
      obtain ⟨u,uz,second⟩ := other_end A (loopless e he) hit
      have odd : u∈O := by_contra fun h => uz ((exceptional u).mp h)
      by_cases eq : u=x
      · exact eq ▸ hits_right A second
      · have distinct : first≠e := by
          rintro rfl
          rcases leg with ⟨l,r⟩|⟨l,r⟩ <;> rcases second with ⟨a,b⟩|⟨a,b⟩
          · exact xz (l.symm.trans a)
          · exact eq (a.symm.trans l)
          · exact eq (b.symm.trans r)
          · exact xz (r.symm.trans b)
        exact (no u (mem_erase.mpr ⟨eq,odd⟩) (Or.inr ⟨z,nz,first,esFirst,e,he,distinct,leg,second⟩)).elim
    · exact fun h => hits_right A (toZ e he h)
  have atX := (parities x).mpr hx
  rw [←same] at atX
  exact nz ((parities z).mp atX)

end Overfull.FiveActual
