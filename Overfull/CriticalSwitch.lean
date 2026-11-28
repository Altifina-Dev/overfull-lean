import Overfull.CriticalRowIdentity
import Overfull.CaoChenInterchange

/-! The change of colouring from Lemma 6 of Cao and Chen's first paper:
a colour leading to a low neighbour becomes missing at the other endpoint
of the uncoloured edge. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (c : PEC G (Fin D))

omit [DecidableEq V] in
theorem bad_iff (q : ℝ) (u : V) (a : Fin D) :
    a∈badColours c q u ↔ ∀ v, c.col u v=some a → (G.degree v:ℝ)<q := by
  constructor
  · intro h v hv
    obtain free|⟨w,hw,low⟩ := (mem_filter.mp h).2
    · exact (free v hv).elim
    · exact c.col_proper hw hv ▸ low
  · intro h
    apply mem_filter.mpr
    by_cases miss : c.IsFree u a
    · exact ⟨mem_univ _,Or.inl miss⟩
    · obtain ⟨v,hv⟩ := not_forall.mp miss
      have col := not_not.mp hv
      exact ⟨mem_univ _,Or.inr ⟨v,col,h v col⟩⟩

omit [DecidableEq V] in
theorem common_missing {x y w : V} (hole : Hole c x y) (sm : G.degree x+G.degree w<D) :
    2 ≤ (missing c x ∩ missing c w).card := by
  have a := missing_exact_at c hole
  have b := missing_degree c w
  have part := card_union_add_card_inter (missing c x) (missing c w)
  have fits := (card_le_univ (missing c x ∪ missing c w)).trans_eq (Fintype.card_fin _)
  omega

theorem low_switch {x y w : V} (hole : Hole c x y) (nc : ¬G.lineGraph.Colorable D)
    {q : ℝ} (low : (G.degree w:ℝ)<q) {a b d : Fin D}
    (edge : c.col y w=some a) (yb : c.IsFree y b) (xd : c.IsFree x d)
    (wd : c.IsFree w d) (_ad : a≠d) :
    ∃ f : PEC G (Fin D), Hole f x y ∧ f.col y w=some b ∧ f.IsFree y a ∧
      (∀ u, f.col x u=c.col x u) ∧ (∀ v, v≠w → f.col y v=c.col y v) ∧
      badColours f q y=badColours c q y ∧
      ∀ u v i, i≠a → i≠b → i≠d → (f.col u v=some i ↔ c.col u v=some i) := by
  classical
  have ab : a≠b := fun h => yb w (h ▸ edge)
  have wx : w≠x := fun h => by rw [h,c.col_symm y x,hole.2.1] at edge; contradiction
  have wy := (c.col_adj edge).ne.symm
  let f₁ := outside c d b x
  have reach := linked hole nc (first_tip hole) xd yb
  have nowhere := linked_excludes hole nc xd yb wx wy (Or.inl wd)
  have sameX (v : V) : f₁.col x v=c.col x v := outside_on x (SimpleGraph.Reachable.refl _)
  have sameY (v : V) : f₁.col y v=c.col y v := outside_on x reach
  have freeY : f₁.IsFree y b := fun v h => yb v ((sameY v).symm.trans h)
  have freeW : f₁.IsFree w b := (outside_free_off nowhere b).mpr (by simpa using wd)
  let f := f₁.setEdge b (c.col_adj edge) freeY freeW
  have hit : f.col y w=some b := PEC.updFun_left _
  have yv (v : V) (ne : v≠w) : f.col y v=c.col y v := by
    change PEC.updFun _ y w _ y v=c.col y v
    rw [PEC.updFun_of_ne _ (by tauto)]
    exact sameY v
  have xv (v : V) : f.col x v=c.col x v :=
    (f₁.setEdge_col_of_ne_left _ _ _ _ hole.1.ne wx.symm v).trans (sameX v)
  have h₁ := hole.outside d b x
  have h₂ : Hole f x y := ⟨hole.1,(xv y).trans hole.2.1,fun u v adj diff =>
    f₁.extends_setEdge _ _ _ _ u v (h₁.2.2 _ _ adj diff)⟩
  have ya : f.IsFree y a := by
    intro v hv
    by_cases same : v=w
    · subst v; rw [hit] at hv; exact ab (Option.some.inj hv).symm
    · exact same (c.col_proper ((yv v same).symm.trans hv) edge)
  refine ⟨f,h₂,hit,ya,xv,yv,?_,?_⟩
  · ext i
    simp only [bad_iff]
    constructor <;> intro h v hv <;> by_cases same : v=w
    · exact same ▸ low
    · exact h v ((yv v same).trans hv)
    · exact same ▸ low
    · exact h v ((yv v same).symm.trans hv)
  · intro u v i ia ib id
    have before : f₁.col u v=some i ↔ c.col u v=some i := by
      by_cases r : (c.kempeGraph d b).Reachable x u
      · rw [show f₁.col u v=c.col u v from outside_on x r]
      · rw [show f₁.col u v=(c.col u v).map (Equiv.swap d b) from outside_off x r]
        cases h : c.col u v with
        | none => simp
        | some t =>
          simp only [Option.map_some,Option.some.injEq]
          rw [Equiv.swap_apply_eq_iff,Equiv.swap_apply_of_ne_of_ne id ib]
    by_cases uv : (u=y ∧ v=w) ∨ (u=w ∧ v=y)
    · rcases uv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp [hit,edge,ib.symm,ia.symm]
      · rw [f.col_symm,c.col_symm]; simp [hit,edge,ib.symm,ia.symm]
    · change PEC.updFun _ y w _ u v=some i ↔ _
      rw [PEC.updFun_of_ne _ uv]; exact before

end Overfull.CaoChen
