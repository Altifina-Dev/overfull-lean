import Overfull.CaoChenAdjacency

/-! Kempe operations on and off a component, bounds for its marked
endpoints, and a reachability certificate after changing one incident edge. -/
namespace Overfull.CaoChen
open SimpleGraph Finset LeanPool.Vizing
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {D : ℕ} (c : PEC G (Fin D))

/-- Globally transpose two colors. This preserves partially colored edges. -/
def relabel (a b : Fin D) : PEC G (Fin D) where
  col u v := (c.col u v).map (Equiv.swap a b)
  col_symm u v := congrArg _ (c.col_symm u v)
  col_adj := by
    intro u v d h
    cases eq : c.col u v with
    | none => simp [eq] at h
    | some d' => exact c.col_adj eq
  col_proper := by
    intro u v w d h h'
    cases e : c.col u v with
    | none => simp [e] at h
    | some e' =>
      cases f : c.col u w with
      | none => simp [f] at h'
      | some f' =>
        simp only [e,f,Option.map_some,Option.some.injEq] at h h'
        have eq := (Equiv.swap a b).injective (h.trans h'.symm)
        exact c.col_proper (e.trans (congrArg some eq)) f

noncomputable def outside (a b : Fin D) (v : V) : PEC G (Fin D) := relabel (c.kempeSwap a b v) a b

variable {c} {x y u v : V} {a b : Fin D}

theorem swap_on (center : V) (r : (c.kempeGraph a b).Reachable center u) :
    (c.kempeSwap a b center).col u v=(c.col u v).map (Equiv.swap a b) :=
  c.kempeSwapFun_of_reachable a b r v

theorem swap_off (center : V) (r : ¬(c.kempeGraph a b).Reachable center u) :
    (c.kempeSwap a b center).col u v=c.col u v := c.kempeSwapFun_of_not_reachable a b r v

theorem outside_on (center : V) (r : (c.kempeGraph a b).Reachable center u) :
    (outside c a b center).col u v=c.col u v := by
  change ((c.kempeSwap a b center).col u v).map _=_
  rw [swap_on center r]
  cases h : c.col u v <;> simp

theorem outside_off (center : V) (r : ¬(c.kempeGraph a b).Reachable center u) :
    (outside c a b center).col u v=(c.col u v).map (Equiv.swap a b) := by
  change ((c.kempeSwap a b center).col u v).map _=_
  rw [swap_off center r]

theorem Hole.swap (hole : Hole c x y) (a b : Fin D) (v : V) : Hole (c.kempeSwap a b v) x y :=
  ⟨hole.1,(c.kempeSwapFun_isSome a b v x y).mpr hole.2.1,
   fun u w adj diff => c.extends_kempeSwap a b v _ _ (hole.2.2 u w adj diff)⟩

theorem Hole.outside (hole : Hole c x y) (a b : Fin D) (v : V) : Hole (outside c a b v) x y := by
  have h := hole.swap a b v
  refine ⟨h.1,?_,?_⟩
  · change Option.map _ ((c.kempeSwap a b v).col x y)=none
    rw [h.2.1]
    rfl
  · intro u w adj ne
    obtain ⟨d,hd⟩ := Option.ne_none_iff_exists'.mp (h.2.2 u w adj ne)
    change Option.map _ ((c.kempeSwap a b v).col u w)≠none
    simp [hd]

theorem outside_free_on {center : V} (r : (c.kempeGraph a b).Reachable center u) (t : Fin D) :
    (outside c a b center).IsFree u t ↔ c.IsFree u t := by
  simp only [PEC.IsFree,outside_on center r]

theorem outside_free_off {center : V} (r : ¬(c.kempeGraph a b).Reachable center u) (t : Fin D) :
    (outside c a b center).IsFree u t ↔ c.IsFree u (Equiv.swap a b t) := by
  constructor
  · intro h w hw
    apply h w
    rw [outside_off center r,hw]
    simp
  · intro h w hw
    rw [outside_off center r] at hw
    cases col : c.col u w with
    | none => simp [col] at hw
    | some d =>
      simp only [col,Option.map_some,Option.some.injEq] at hw
      exact h w (col.trans (congrArg some (by rw [←hw]; simp)))

variable [Fintype V] [DecidableEq V]

theorem linked_excludes (hole : Hole c x y) (notcol : ¬G.lineGraph.Colorable D)
    (ha : c.IsFree x a) (hb : c.IsFree y b) {t : V} (tx : t≠x) (ty : t≠y)
    (free : c.IsFree t a ∨ c.IsFree t b) : ¬(c.kempeGraph a b).Reachable x t := by
  classical
  have dt : (c.kempeGraph a b).degree t≤1 := free.elim
    (fun h => c.kempe_degree_le_one_of_isFree (Or.inl rfl) h)
    (fun h => c.kempe_degree_le_one_of_isFree (Or.inr rfl) h)
  exact fun reach => no_three_endpoints (c.kempe_degree_le_two a b) hole.1.ne tx.symm ty.symm
    (c.kempe_degree_le_one_of_isFree (Or.inl rfl) ha) (c.kempe_degree_le_one_of_isFree (Or.inr rfl) hb) dt
    (linked hole notcol (first_tip hole) ha hb) reach

omit [DecidableEq V] in
/-- Any component contains at most two marked vertices missing a specified
one of its two colors. This applies also to components which are cycles or
isolated vertices. -/
theorem two_hits {I : Type} [DecidableEq I] (tips : I ↪ V) (S : Finset I) (w : V)
    (miss : ∀ i∈S, c.IsFree (tips i) a) :
    (S.filter (fun i => (c.kempeGraph a b).Reachable w (tips i))).card≤2 := by
  classical
  let H := c.kempeGraph a b
  let T := S.filter (fun i => H.Reachable w (tips i))
  have deg {i : I} (hi : i∈T) : H.degree (tips i)≤1 :=
    c.kempe_degree_le_one_of_isFree (Or.inl rfl) (miss i (mem_filter.mp hi).1)
  by_contra! big
  change 2<T.card at big
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<T.card by omega)
  have one := card_erase_of_mem hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<(T.erase i).card by omega)
  have two := card_erase_of_mem hj
  obtain ⟨l,hl⟩ := card_pos.mp (show 0<((T.erase i).erase j).card by omega)
  obtain ⟨ji,jS⟩ := mem_erase.mp hj
  obtain ⟨lj,le'⟩ := mem_erase.mp hl
  obtain ⟨li,lS⟩ := mem_erase.mp le'
  exact no_three_endpoints (c.kempe_degree_le_two a b) (tips.injective.ne ji.symm) (tips.injective.ne li.symm)
    (tips.injective.ne lj.symm) (deg hi) (deg jS) (deg lS)
    ((mem_filter.mp hi).2.symm.trans (mem_filter.mp jS).2)
    ((mem_filter.mp hi).2.symm.trans (mem_filter.mp lS).2)

end Overfull.CaoChen
