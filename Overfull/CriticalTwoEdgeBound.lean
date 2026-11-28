import Overfull.CriticalSparePairs
import Overfull.CriticalTwoEdgeLabels

/-! Every colour missing at x, missing at y, or leading to a low
neighbour of y reaches a high vertex in the second step of the fan. -/

namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing TwoEdgeCertificate
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (c : PEC G (Fin D))

private theorem low_ends_impossible {x y z w v : V} {a b : Fin D}
    (nv : 7≤Fintype.card V) (nd : 13≤D) (hole : Hole c x y) (nc : ¬G.lineGraph.Colorable D)
    (xz : c.col x z=some a) (yw : c.col y w=some b) (zv : c.col z v=some b)
    (free : c.IsFree y a) (lw : G.degree x+G.degree w<D) (lv : G.degree x+G.degree v<D) : False := by
  classical
  have ab : a≠b := fun eq => free w (eq ▸ yw)
  have xy := hole.1.ne
  have xz' := (c.col_adj xz).ne
  have yz : y≠z := fun e => by rw [←e,hole.2.1] at xz; contradiction
  have wx : w≠x := fun e => by rw [e,c.col_symm y x,hole.2.1] at yw; contradiction
  have vx : v≠x := fun e => by rw [e,c.col_symm z x,xz] at zv; exact ab (Option.some.inj zv)
  have wy := (c.col_adj yw).ne.symm
  have vz := (c.col_adj zv).ne.symm
  have wv : w≠v := by
    intro eq
    subst v
    exact yz (c.col_proper ((c.col_symm _ _).trans yw) ((c.col_symm _ _).trans zv))
  have yHigh := hole_degree_sum c hole nc
  obtain ⟨f,hf,_⟩ := shift_hole hole xz free
  have zHigh := hole_degree_sum f hf nc
  have vy : v≠y := fun e => by rw [e] at lv; omega
  have wz : w≠z := fun e => by rw [e] at lw; omega
  have nodes : [x,y,z,w,v].Nodup := by
    simp [xy,xz',wx.symm,vx.symm,yz,wy.symm,vy.symm,wz.symm,vz.symm,wv]
  let W := missing c x ∩ missing c w
  let T := missing c x ∩ missing c v
  have third {p : Fin D} (mem : p∈W ∨ p∈T) : a≠p ∧ b≠p := by
    rcases mem with hp|hp
    · obtain ⟨atX,atW⟩ := mem_inter.mp hp
      exact ⟨fun e => (mem_missing ..).mp atX z (e ▸ xz),
        fun e => (mem_missing ..).mp atW y (e ▸ (c.col_symm w y).trans yw)⟩
    · obtain ⟨atX,atV⟩ := mem_inter.mp hp
      exact ⟨fun e => (mem_missing ..).mp atX z (e ▸ xz),
        fun e => (mem_missing ..).mp atV z (e ▸ (c.col_symm v z).trans zv)⟩
  have fw {p : Fin D} (hp : p∈W) : c.IsFree x p ∧ c.IsFree w p :=
    ⟨(mem_missing ..).mp (mem_inter.mp hp).1,(mem_missing ..).mp (mem_inter.mp hp).2⟩
  have ft {p : Fin D} (hp : p∈T) : c.IsFree x p ∧ c.IsFree v p :=
    ⟨(mem_missing ..).mp (mem_inter.mp hp).1,(mem_missing ..).mp (mem_inter.mp hp).2⟩
  rcases choose_spare_pairs W T (common_missing c hole lw) (common_missing c hole lv) with
    ⟨p,q,r,s,distinct,pw,qw,rt,st⟩|⟨p,q,r,distinct,pw,pt,qw,rt⟩|⟨p,q,pq,pw,pt,qw,qt⟩
  · have prep : [a,b,p,q,r,s].Nodup := by
      simp only [List.nodup_cons] at distinct ⊢
      simp_all [(third (Or.inl pw)).1,(third (Or.inl pw)).2,(third (Or.inl qw)).1,
        (third (Or.inl qw)).2,(third (Or.inr rt)).1,(third (Or.inr rt)).2,
        (third (Or.inr st)).1,(third (Or.inr st)).2]
    exact separate_impossible c nv nd nodes nc hole xz yw zv prep free
      (fw pw).1 (fw pw).2 (fw qw).1 (fw qw).2 (ft rt).1 (ft rt).2 (ft st).1 (ft st).2
  · have prep : [a,b,p,q,r].Nodup := by
      simp only [List.nodup_cons] at distinct ⊢
      simp_all [(third (Or.inl pw)).1,(third (Or.inl pw)).2,(third (Or.inl qw)).1,
        (third (Or.inl qw)).2,(third (Or.inr rt)).1,(third (Or.inr rt)).2]
    exact oneShared_impossible c nv nd nodes nc hole xz yw zv prep free
      (fw pw).1 (fw pw).2 (ft pt).2 (fw qw).1 (fw qw).2 (ft rt).1 (ft rt).2
  · have prep : [a,b,p,q].Nodup := by
      simp [ab,pq,(third (Or.inl pw)).1,(third (Or.inl pw)).2,
        (third (Or.inl qw)).1,(third (Or.inl qw)).2]
    exact twoShared_impossible c nv nd nodes nc hole xz yw zv prep free
      (fw pw).1 (fw pw).2 (ft pt).2 (fw qw).1 (fw qw).2 (ft qt).2

/-- The two-edge assertion with the first colour missing at y.
The second colour may itself go to a low neighbour at y. -/
theorem high_second_edge {x y z : V} (nv : 7≤Fintype.card V) (nd : 13≤D)
    (hole : Hole c x y) (nc : ¬G.lineGraph.Colorable D) (maximum : G.maxDegree≤D)
    {a b : Fin D} (xz : c.col x z=some a) (free : c.IsFree y a) (ab : a≠b)
    {q : ℝ} (dx : (G.degree x:ℝ)+q≤D) (wanted : b∈badColours c q y ∪ missing c x) :
    ∃ v, c.col z v=some b ∧ q≤G.degree v := by
  rcases mem_union.mp wanted with bad|mb
  · obtain ⟨v,hv⟩ := not_forall.mp (occurs_at_tip c hole nc maximum xz free ab dx bad)
    have zv := not_not.mp hv
    refine ⟨v,zv,?_⟩
    by_contra! vl
    rcases (mem_filter.mp bad).2 with my|⟨w,yw,wl⟩
    · obtain ⟨u,h,high⟩ := two_edges_other_free c hole nc maximum xz free my ab dx
      exact (not_lt_of_ge (c.col_proper h zv ▸ high)) vl
    · have bound {u : V} (ul : (G.degree u:ℝ)<q) : G.degree x+G.degree u<D := by
        exact_mod_cast (show (G.degree x:ℝ)+G.degree u<D by linarith)
      exact low_ends_impossible c nv nd hole nc xz yw zv free (bound wl) (bound vl)
  · obtain ⟨v,h,high⟩ := two_edges_from_missing c hole nc maximum xz free ((mem_missing ..).mp mb)
    have g : (D:ℝ)+2≤G.degree x+G.degree v := by exact_mod_cast high
    exact ⟨v,h,by linarith⟩

end Overfull.CaoChen
