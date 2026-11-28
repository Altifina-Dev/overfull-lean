import LeanPool.Vizing.Main
import Overfull.Statements
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! Multifan elementarity in a critical graph, using paths of fan rotations.
The partial edge coloring has just one missing edge. -/
namespace Overfull.CaoChen
open SimpleGraph Finset LeanPool.Vizing
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {D : ℕ}

def Hole (c : PEC G (Fin D)) (x y : V) : Prop :=
  G.Adj x y ∧ c.col x y=none ∧
    ∀ u v, G.Adj u v → s(u,v)≠s(x,y) → c.col u v≠none

/-- Interpret a coloring of the graph with a deleted edge as a partial
coloring on the original graph. -/
noncomputable def fromColoring (J : SimpleGraph V) (hj : J≤G) (f : J.lineGraph.Coloring (Fin D)) :
    PEC G (Fin D) where
  col u v := if h : J.Adj u v then some (f ⟨s(u,v),h⟩) else none
  col_symm u v := by
    by_cases h : J.Adj u v
    · simp only [dite_eq_left h,dite_eq_left h.symm,Option.some.injEq]
      exact congrArg f (Subtype.ext (Sym2.eq_swap ..))
    · have hn : ¬J.Adj v u := fun hs => h hs.symm
      simp only [dite_eq_right h,dite_eq_right hn]
  col_adj := by
    intro u v a he
    split at he
    · exact hj ‹J.Adj u v›
    · contradiction
  col_proper := by
    intro u v w a hv hw
    split at hv <;> rename_i hv'
    · split at hw <;> rename_i hw'
      · have same := incidentColor_injective J f u
          (a₁:=⟨s(u,v),hv',Sym2.mem_mk_left ..⟩) (a₂:=⟨s(u,w),hw',Sym2.mem_mk_left ..⟩)
          ((Option.some.inj hv).trans (Option.some.inj hw).symm)
        simpa [hv'.ne,hw'.ne] using congrArg Subtype.val same
      · contradiction
    · contradiction

omit [Fintype V] in
theorem deleted_hole {x y : V} (xy : G.Adj x y)
    (f : (G.deleteEdges {s(x,y)}).lineGraph.Coloring (Fin D)) :
    Hole (fromColoring _ (G.deleteEdges_le _) f) x y := by
  refine ⟨xy,?_,?_⟩
  · simp [fromColoring,deleteEdges_adj]
  · intro u v hv hne
    have ok : (G.deleteEdges {s(x,y)}).Adj u v := by
      rw [deleteEdges_adj]
      exact ⟨hv,hne⟩
    simp only [fromColoring,dite_eq_left ok,ne_eq,reduceCtorEq,not_false_eq_true]

omit [Fintype V] in
theorem Hole.blocked {c : PEC G (Fin D)} {x y : V} (hole : Hole c x y)
    (notcolor : ¬G.lineGraph.Colorable D) (c' : PEC G (Fin D))
    (ext : c.Extends c') (hit : c'.col x y≠none) : False := by
  apply notcolor
  refine ⟨c'.lineGraphColoring (fun u v adj => ?_)⟩
  by_cases eq : s(u,v)=s(x,y)
  · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hit
    · rwa [c'.col_symm u v]
  · exact ext u v (hole.2.2 u v adj eq)

def Tip (c : PEC G (Fin D)) (x y z : V) : Prop :=
  ∃ n f, c.IsFan x y n f ∧ f n=z

omit [Fintype V] [DecidableEq V] in
theorem fan_prefix {c : PEC G (Fin D)} {x y : V} {n : ℕ} {f : ℕ → V}
    (fan : c.IsFan x y n f) {i : ℕ} (hi : i≤n) : c.IsFan x y i f :=
  ⟨fan.start,fan.uncoloured,fun k hk => fan.adj k (hk.trans hi),
   fun k hk l hl => fan.inj k (hk.trans hi) l (hl.trans hi),
   fun k hk => fan.step k (hk.trans_le hi)⟩

omit [Fintype V] in
theorem center_tip_disjoint {c : PEC G (Fin D)} {x y z : V} (hole : Hole c x y)
    (notcolor : ¬G.lineGraph.Colorable D) (tip : Tip c x y z)
    {b : Fin D} (hx : c.IsFree x b) (hz : c.IsFree z b) : False := by
  obtain ⟨n,f,fan,rfl⟩ := tip
  obtain ⟨q,ext,hit⟩ := PEC.fan_rotate x y f n c b fan hx hz
  exact hole.blocked notcolor q ext hit

omit [Fintype V] in
/-- A missing color at a fan tip is linked to every free color of the
center. A prefix ending before the unique central edge of the second color
can be swapped independently. -/
theorem linked {c : PEC G (Fin D)} {x y z : V} (hole : Hole c x y)
    (notcolor : ¬G.lineGraph.Colorable D) (tip : Tip c x y z) {a b : Fin D}
    (ha : c.IsFree x a) (hb : c.IsFree z b) : (c.kempeGraph a b).Reachable x z := by
  classical
  obtain ⟨n,f,fan,rfl⟩ := tip
  let K := c.kempeGraph a b
  have force (i : ℕ) (hi : i≤n) (free : c.IsFree (f i) b)
      (protect : ∀ k < i, c.col x (f (k+1))=some b → K.Reachable x (f k)) :
      K.Reachable x (f i) := by
    by_contra miss
    have off : ¬K.Reachable (f i) x := fun h => miss h.symm
    have swapFan := c.isFan_kempeSwap fan ha (f i) hi (by
      intro k hk step
      exact ⟨fun h => (off (h.trans (protect k hk step).symm)).elim,fun h => (off h).elim⟩)
    have center := (c.isFree_kempeSwap_of_not_reachable a b off a).mpr ha
    have last := (c.isFree_kempeSwap_of_reachable a b (Reachable.refl (f i)) a).mpr
      (by simpa using free)
    obtain ⟨q,ext,hit⟩ := PEC.fan_rotate x y f i _ a swapFan center last
    exact hole.blocked notcolor q ((c.extends_kempeSwap a b (f i)).trans ext) hit
  apply force n le_rfl hb
  intro k hk step
  obtain ⟨b',color,free⟩ := fan.step k hk
  have eq : b'=b := Option.some.inj (color.symm.trans step)
  subst b'
  apply force k (by omega) free
  intro i hi other
  have seq := fan.inj (i+1) (by omega) (k+1) (by omega) (c.col_proper other step)
  omega

theorem tips_disjoint {c : PEC G (Fin D)} {x y z w : V} (hole : Hole c x y)
    (notcolor : ¬G.lineGraph.Colorable D) (tz : Tip c x y z) (tw : Tip c x y w)
    (zw : z≠w) {a b : Fin D} (ha : c.IsFree x a) (hz : c.IsFree z b) (hw : c.IsFree w b) : False := by
  classical
  have diff {v : V} (t : Tip c x y v) : x≠v := by
    obtain ⟨n,f,fan,rfl⟩ := t
    exact (fan.adj n le_rfl).ne
  exact no_three_endpoints (c.kempe_degree_le_two a b) (diff tz) (diff tw) zw
    (c.kempe_degree_le_one_of_isFree (Or.inl rfl) ha)
    (c.kempe_degree_le_one_of_isFree (Or.inr rfl) hz)
    (c.kempe_degree_le_one_of_isFree (Or.inr rfl) hw)
    (linked hole notcolor tz ha hz) (linked hole notcolor tw ha hw)


omit [Fintype V] [DecidableEq V] in
theorem first_tip {c : PEC G (Fin D)} {x y : V} (hole : Hole c x y) : Tip c x y y := by
  refine ⟨0,fun _ => y,⟨rfl,hole.2.1,fun _ _ => hole.1,?_,?_⟩,rfl⟩
  · intro i hi j hj _
    omega
  · intro i hi
    omega

omit [Fintype V] [DecidableEq V] in
theorem Tip.adj {c : PEC G (Fin D)} {x y z : V} (tip : Tip c x y z) : G.Adj x z := by
  obtain ⟨n,f,fan,rfl⟩ := tip
  exact fan.adj n le_rfl

omit [Fintype V] [DecidableEq V] in
/-- Appending the uniquely colored edge at the center keeps its other
endpoint inside the multifan closure, including when it is already on the fan. -/
theorem Tip.next {c : PEC G (Fin D)} {x y z w : V} (tip : Tip c x y z) {b : Fin D}
    (miss : c.IsFree z b) (edge : c.col x w=some b) : Tip c x y w := by
  classical
  obtain ⟨n,f,fan,rfl⟩ := tip
  by_cases seen : ∃ i ≤ n, f i=w
  · obtain ⟨i,hi,hit⟩ := seen
    exact ⟨i,f,fan_prefix fan hi,hit⟩
  · let g (i : ℕ) := if i≤n then f i else w
    refine ⟨n+1,g,⟨by simpa [g] using fan.start,fan.uncoloured,?_,?_,?_⟩,by simp [g]⟩
    · intro i _
      by_cases hi : i≤n
      · simpa [g,hi] using fan.adj i hi
      · simpa [g,hi] using c.col_adj edge
    · intro i hi j hj eq
      by_cases a : i≤n <;> by_cases b' : j≤n
      · exact fan.inj i a j b' (by simpa [g,a,b'] using eq)
      · exact (seen ⟨i,a,by simpa [g,a,b'] using eq⟩).elim
      · exact (seen ⟨j,b',by simpa [g,a,b'] using eq.symm⟩).elim
      · omega
    · intro i hi
      by_cases h : i<n
      · simpa [g,h.le,show i+1≤n by omega] using fan.step i h
      · obtain rfl : i=n := by omega
        exact ⟨b,by simpa [g] using edge,by simpa [g] using miss⟩

end Overfull.CaoChen
