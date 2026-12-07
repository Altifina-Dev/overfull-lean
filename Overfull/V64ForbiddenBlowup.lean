import Overfull.V64CriticalMatchingSupport
import Mathlib.Data.ZMod.Basic

/-! The m independent clones of each vertex used in Theorem 12.4.
Each old matching splits into m perfect matchings by the sum of the
two clone indices in the cyclic group of order m. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} (G : Multigraph V E) (m : ℕ) [NeZero m]

def cloneGraph : Multigraph (V × ZMod m) (E × ZMod m × ZMod m) where
  ends e := (((G.ends e.1).1,e.2.1),((G.ends e.1).2,e.2.2))
  loopless e eq := G.loopless e.1 (congrArg Prod.fst eq)

variable [Fintype V] [Fintype E]

omit [Fintype E] in
theorem order_cloneGraph : (G.cloneGraph m).order = G.order*m := by simp [order,ZMod.card]

omit [NeZero m] [Fintype V] [Fintype E] in
theorem clones_join {u v : V} {e : E} (h : G.Joins u v e) (a b : ZMod m) :
    ∃ f, (G.cloneGraph m).Joins (u,a) (v,b) f := by
  rcases h with eq | eq
  · exact ⟨(e,a,b),Or.inl (by simp [cloneGraph,eq])⟩
  · exact ⟨(e,b,a),Or.inr (by simp [cloneGraph,eq])⟩

omit [Fintype V] in
theorem simple_cloneGraph (simple : G.MultiplicityLE 1) : (G.cloneGraph m).MultiplicityLE 1 := by
  intro u v
  apply card_le_one.mpr
  intro a ha b hb
  have asum := (mem_filter.mp ha).2
  have bsum := (mem_filter.mp hb).2
  have project (f : E × ZMod m × ZMod m) (j : (G.cloneGraph m).Joins u v f) : G.Joins u.1 v.1 f.1 := by
    rcases j with h | h <;> first | exact Or.inl (congrArg (Prod.map Prod.fst Prod.fst) h) | exact Or.inr (congrArg (Prod.map Prod.fst Prod.fst) h)
  have old := card_le_one.mp (simple u.1 v.1) a.1 (mem_filter.mpr ⟨mem_univ _,project a asum⟩)
    b.1 (mem_filter.mpr ⟨mem_univ _,project b bsum⟩)
  obtain ⟨e,i,j⟩ := a
  obtain ⟨f,k,l⟩ := b
  change e = f at old
  subst f
  rcases asum with a | a <;> rcases bsum with b | b <;>
    simp only [cloneGraph,Prod.mk.injEq] at a b ⊢ <;> grind [G.loopless e]

omit [Fintype V] in
theorem clone_factorization {d : ℕ} (factors : G.OneFactorization d) :
    (G.cloneGraph m).Regular (d*m) ∧ (G.cloneGraph m).OneFactorization (d*m) := by
  obtain ⟨c,proper,all⟩ := factors
  let L := G.cloneGraph m
  let color (f : E × ZMod m × ZMod m) := (c f.1, f.2.1+f.2.2)
  have pc : L.Proper color := by
    rintro ⟨v,x⟩ ⟨e,a,b⟩ ⟨f,k,l⟩ he hf eq
    have old := congrArg Prod.fst eq
    have sum : a+b=k+l := congrArg Prod.snd eq
    have project {t : E × ZMod m × ZMod m} (inc : L.Incident (v,x) t) : G.Incident v t.1 :=
      inc.elim (fun h => Or.inl (congrArg Prod.fst h)) (fun h => Or.inr (congrArg Prod.fst h))
    obtain rfl : e = f := proper (project he) (project hf) old
    rcases he with h | h <;> rcases hf with h' | h' <;>
      simp only [L,cloneGraph,Prod.mk.injEq] at h h' ⊢ <;> grind [G.loopless e]
  have hits (v : V × ZMod m) (i : Fin d × ZMod m) : ∃ t, L.Incident v t ∧ color t = i := by
    obtain ⟨e,he,eq⟩ := all v.1 i.1
    rcases he with h | h
    · exact ⟨(e,v.2,i.2-v.2),Or.inl (Prod.ext h rfl),Prod.ext eq (by simp [color])⟩
    · exact ⟨(e,i.2-v.2,v.2),Or.inr (Prod.ext h rfl),Prod.ext eq (by simp [color])⟩
  have card : Fintype.card (Fin d × ZMod m) = d*m := by simp [ZMod.card]
  let idx := Fintype.equivFinOfCardEq card
  refine ⟨?_,fun t => idx (color t),fun {v e f} he hf h => pc he hf (idx.injective h),?_⟩
  · intro v
    have surj : Function.Surjective (fun t : L.incidentEdges v => color t.val) := by
      intro i
      obtain ⟨e,inc,eq⟩ := hits v i
      exact ⟨⟨e,L.mem_incidentEdges.mpr inc⟩,eq⟩
    have inj : Function.Injective (fun t : L.incidentEdges v => color t.val) := fun a b eq =>
      Subtype.ext (pc (L.mem_incidentEdges.mp a.property) (L.mem_incidentEdges.mp b.property) eq)
    exact (Fintype.card_coe _).symm.trans ((Fintype.card_congr (Equiv.ofBijective _ ⟨inj,surj⟩)).trans card)
  · intro v i
    obtain ⟨e,inc,eq⟩ := hits v (idx.symm i)
    exact ⟨e,inc,(congrArg idx eq).trans (idx.apply_symm_apply _)⟩

end Overfull.V64.Multigraph
