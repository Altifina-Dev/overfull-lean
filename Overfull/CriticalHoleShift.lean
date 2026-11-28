import Overfull.CaoChenFans

/-! Moving the unique uncoloured edge along a fan while preserving the
colours of every other edge. The endpoint formulas describe exactly
which missing colours change. -/
namespace Overfull.CaoChen
open SimpleGraph LeanPool.Vizing
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {D : ℕ}

private def dropEdge (c : PEC G (Fin D)) (x z : V) : PEC G (Fin D) where
  col u v := if s(u,v)=s(x,z) then none else c.col u v
  col_symm u v := by rw [show s(u,v)=s(v,u) from Sym2.eq_swap,c.col_symm u v]
  col_adj := by intro u v b h; split at h <;> simp_all [c.col_adj]
  col_proper := by
    intro u v w b hv hw
    split at hv <;> split at hw <;> first | contradiction | exact c.col_proper hv hw

private theorem drop_free {c : PEC G (Fin D)} {x z : V} {b : Fin D}
    (edge : c.col x z=some b) : (dropEdge c x z).IsFree x b := by
  intro v use
  change (if s(x,v)=s(x,z) then none else c.col x v)=some b at use
  split at use
  · contradiction
  · exact ‹s(x,v)≠s(x,z)› (congrArg (fun w => s(x,w)) (c.col_proper use edge))

private theorem drop_persists (c : PEC G (Fin D)) {u x z : V} {b : Fin D}
    (h : c.IsFree u b) : (dropEdge c x z).IsFree u b := by
  intro v use
  change (if s(u,v)=s(x,z) then none else c.col u v)=some b at use
  split at use
  · contradiction
  · exact h _ use

/-- Replace the missing edge xy by the missing edge xz. The colour of
xz must be absent at y. -/
theorem shift_hole {c : PEC G (Fin D)} {x y z : V} {b : Fin D} (hole : Hole c x y)
    (edge : c.col x z=some b) (free : c.IsFree y b) :
    ∃ f : PEC G (Fin D), Hole f x z ∧ f.col x y=some b ∧
      (∀ u v, s(u,v)≠s(x,y) → s(u,v)≠s(x,z) → f.col u v=c.col u v) ∧
      (∀ a, f.IsFree x a ↔ c.IsFree x a) ∧
      (∀ a, f.IsFree y a ↔ c.IsFree y a ∧ a≠b) ∧
      (∀ a, f.IsFree z a ↔ c.IsFree z a ∨ a=b) := by
  let f := (dropEdge c x z).setEdge b hole.1 (drop_free edge) (drop_persists c free)
  have xy := hole.1.ne
  have xz := (c.col_adj edge).ne
  have yz : y≠z := fun h => by rw [←h,hole.2.1] at edge; contradiction
  have hit : f.col x y=some b := PEC.updFun_left _
  have gap : f.col x z=none := by
    change PEC.updFun _ x y _ x z=none
    rw [PEC.updFun_of_ne _ (by tauto)]
    simp [dropEdge]
  have off (u v : V) (a : s(u,v)≠s(x,y)) (b' : s(u,v)≠s(x,z)) : f.col u v=c.col u v := by
    change PEC.updFun _ x y _ u v=c.col u v
    rw [PEC.updFun_of_ne _ (fun h => a (Sym2.eq_iff.mpr h))]
    exact ite_eq_right b'
  have orig : Hole f x z := by
    refine ⟨c.col_adj edge,gap,?_⟩
    intro u v adj neq
    by_cases eq : s(u,v)=s(x,y)
    · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simp [hit]
      · rw [f.col_symm,hit]; simp
    · rw [off u v eq neq]
      exact hole.2.2 u v adj eq
  have nx (u v : V) (ux : u≠x) (vx : v≠x) (w : V) : s(u,v)≠s(x,w) :=
    fun h => (Sym2.eq_iff.mp h).elim (fun p => ux p.1) (fun p => vx p.2)
  have diff (u v : V) (a : Fin D) (ab : a≠b) : f.col u v=some a ↔ c.col u v=some a := by
    by_cases eq : s(u,v)=s(x,y)
    · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp [hit,hole.2.1,ab.symm]
      · rw [f.col_symm,c.col_symm]; simp [hit,hole.2.1,ab.symm]
    by_cases eq' : s(u,v)=s(x,z)
    · rcases Sym2.eq_iff.mp eq' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp [gap,edge,ab.symm]
      · rw [f.col_symm,c.col_symm]; simp [gap,edge,ab.symm]
    rw [off u v eq eq']
  have other (v : V) (a : Fin D) (ab : a≠b) : f.IsFree v a ↔ c.IsFree v a := by
    exact ⟨fun h u he => h u ((diff v u a ab).mpr he),fun h u he => h u ((diff v u a ab).mp he)⟩
  refine ⟨f,orig,hit,off,?_,?_,?_⟩
  · intro a
    by_cases ab : a=b
    · subst a; exact iff_of_false (fun h => h y hit) (fun h => h z edge)
    · exact other _ _ ab
  · intro a
    by_cases ab : a=b
    · subst a
      exact iff_of_false (fun h => h x ((f.col_symm _ _).trans hit)) (fun h => h.2 rfl)
    · simp [other y a ab,ab]
  · intro a
    by_cases ab : a=b
    · subst a
      refine iff_of_true ?_ (Or.inr rfl)
      intro v hg
      by_cases vx : v=x
      · subst v; rw [f.col_symm,gap] at hg; contradiction
      · rw [off z v (nx _ _ xz.symm vx _) (nx _ _ xz.symm vx _)] at hg
        exact vx (c.col_proper hg ((c.col_symm _ _).trans edge))
    · simp [other z a ab,ab]

end Overfull.CaoChen
