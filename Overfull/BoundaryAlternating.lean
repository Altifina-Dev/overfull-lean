import Overfull.BoundaryParityColoring

/-! Simultaneous switches of actual alternating components in §4.2. -/

namespace Overfull.BoundaryParity

open Finset SimpleGraph PaletteBounds KempeSelection BalancePaletteCounts
open scoped Classical

variable {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    {J : SimpleGraph V} [DecidableRel J.Adj] {d : ℕ}

private def atVertex (S : Finset V) (a b : Fin d) (v : V) : Equiv.Perm (Fin d) :=
  if v∈S then Equiv.swap a b else Equiv.refl _

omit [Fintype V] [DecidableRel J.Adj] in
/-- Switching the two colours throughout a union of their components is
proper, and its colour at each incidence is the local transposition. -/
theorem switch_closed (f : J.lineGraph.Coloring (Fin d)) (a b : Fin d) (S : Finset V)
    (closed : ∀ (e : J.edgeSet), active f a b e → ∀ x ∈ e.val, ∀ y ∈ e.val, x∈S ↔ y∈S) :
    ∃ g : J.lineGraph.Coloring (Fin d), ∀ (e : J.edgeSet) v, v∈e.val →
      g e=if v∈S then Equiv.swap a b (f e) else f e := by
  let col (e : J.edgeSet) := atVertex S a b e.val.out.1 (f e)
  have value (e : J.edgeSet) (v : V) (hv : v∈e.val) : col e=atVertex S a b v (f e) := by
    have base : e.val.out.1∈e.val := by
      exact (congrArg (fun w => e.val.out.1∈w) e.val.out_eq) ▸ Sym2.mem_mk_left ..
    by_cases act : active f a b e
    · have equal := closed e act _ base _ hv
      simp only [col,atVertex,equal]
    · have no : f e≠a ∧ f e≠b := not_or.mp act
      by_cases h : e.val.out.1∈S <;> by_cases w : v∈S <;>
        simp [col,atVertex,h,w,Equiv.swap_apply_of_ne_of_ne no.1 no.2]
  have valid {e e' : J.edgeSet} (edge : J.lineGraph.Adj e e') : col e≠col e' := by
    obtain ⟨_,v,hm,hm'⟩ := lineGraph_adj_iff_exists.mp edge
    rw [value _ _ hm,value _ _ hm']
    exact fun eq => f.valid edge ((atVertex S a b v).injective eq)
  refine ⟨Coloring.mk col valid,?_⟩
  intro e v hv
  change col e=_
  rw [value _ _ hv]
  by_cases selected : v∈S <;> simp [atVertex,selected]

omit [Fintype V] [DecidableRel J.Adj] in
private theorem switched_hit (f g : J.lineGraph.Coloring (Fin d)) (a b : Fin d) (S : Finset V)
    (value : ∀ (e : J.edgeSet) v, v∈e.val → g e=if v∈S then Equiv.swap a b (f e) else f e)
    (v : V) (c : Fin d) :
    hit g v c ↔ hit f v (if v∈S then Equiv.swap a b c else c) := by
  constructor
  · rintro ⟨e,he,col⟩
    refine ⟨e,he,?_⟩
    rw [value e v he] at col
    by_cases vm : v∈S
    · simpa [vm] using congrArg (Equiv.swap a b) col
    · simpa [vm] using col
  · rintro ⟨e,he,col⟩
    refine ⟨e,he,?_⟩
    rw [value e v he,col]
    by_cases vm : v∈S <;> simp [vm]

private theorem sum_coverage (f : J.lineGraph.Coloring (Fin d)) (P : Finset V) (c : Fin d) :
    (covered f (Function.Embedding.refl V) P c:Bit) = ∑ v ∈ P, if hit f v c then (1:Bit) else 0 := by
  classical
  simp only [covered,Function.Embedding.refl_apply,hit_iff_endpoint,← Finset.sum_boole]

/-- The parity change on an original part is the number of endpoints of
the chosen alternating paths in that part. Internal vertices, where both
colours occur, do not contribute. The same assertion applies to all other
colours and records their exact preservation. -/
theorem switch_endpoints (f : J.lineGraph.Coloring (Fin d)) {a b : Fin d} (_ab : a≠b) (S : Finset V)
    (closed : ∀ (e : J.edgeSet), active f a b e → ∀ x ∈ e.val, ∀ y ∈ e.val, x∈S ↔ y∈S) :
    ∃ g : J.lineGraph.Coloring (Fin d),
      (∀ (e : J.edgeSet) v, v∈e.val → g e=if v∈S then Equiv.swap a b (f e) else f e) ∧
      ∀ (P : Finset V) (c : Fin d),
        (covered g (Function.Embedding.refl V) P c:Bit) - (covered f (Function.Embedding.refl V) P c:Bit) =
          if c=a ∨ c=b then ((P.filter (fun v => v∈S ∧ ¬ (hit f v a ↔ hit f v b))).card:Bit) else 0 := by
  classical
  obtain ⟨g,value⟩ := switch_closed f a b S closed
  refine ⟨g,value,?_⟩
  intro P c
  have use := switched_hit f g a b S value
  rw [sum_coverage,sum_coverage,←sum_sub_distrib]
  by_cases pair : c=a ∨ c=b
  · simp only [pair,ite_true]
    rw [show ((P.filter (fun v => v∈S ∧ ¬(hit f v a ↔ hit f v b))).card:Bit) =
        ∑ v ∈ P, if v∈S ∧ ¬(hit f v a ↔ hit f v b) then (1:Bit) else 0 by rw [←sum_boole]]
    apply sum_congr rfl
    intro v _
    rw [use]
    rcases pair with ca|cb
    · subst c
      by_cases vm : v∈S <;> by_cases ha : hit f v a <;> by_cases hb : hit f v b <;> simp_all
    · subst c
      by_cases vm : v∈S <;> by_cases ha : hit f v a <;> by_cases hb : hit f v b <;> simp_all
  · simp only [pair,ite_false]
    apply sum_eq_zero
    intro v _
    have no := not_or.mp pair
    rw [use]
    simp [Equiv.swap_apply_of_ne_of_ne no.1 no.2]

omit [DecidableEq L] in
/-- If each label contains an even number of selected path endpoints, the
switch preserves the entire original parity table while changing the actual
edge colours on its components. -/
theorem neutral_switch (f : J.lineGraph.Coloring (Fin d)) {a b : Fin d} (ab : a≠b) (S : Finset V)
    (closed : ∀ (e : J.edgeSet), active f a b e → ∀ x ∈ e.val, ∀ y ∈ e.val, x∈S ↔ y∈S)
    (P : L → Finset V) (target : L → Bit)
    (even : ∀ i, ((P i).filter (fun v => v∈S ∧ ¬(hit f v a ↔ hit f v b))).card % 2=0) :
    ∃ g : J.lineGraph.Coloring (Fin d),
      (∀ (e : J.edgeSet) v, v∈e.val → g e=if v∈S then Equiv.swap a b (f e) else f e) ∧
      ∀ i c, partDefect P target g i c=partDefect P target f i c := by
  obtain ⟨g,values,change⟩ := switch_endpoints f ab S closed
  refine ⟨g,values,?_⟩
  intro i c
  have z : (((P i).filter (fun v => v∈S ∧ ¬(hit f v a ↔ hit f v b))).card:Bit)=0 := by
    exact (ZMod.natCast_eq_zero_iff ..).mpr (Nat.dvd_of_mod_eq_zero (even i))
  have h := change (P i) c
  simp [z] at h
  unfold partDefect
  rw [sub_eq_zero.mp h]

end Overfull.BoundaryParity
