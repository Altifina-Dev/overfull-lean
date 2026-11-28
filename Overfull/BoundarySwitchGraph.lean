import Overfull.BoundaryHelperArms
import Overfull.BoundaryHelperDensity
import Overfull.BoundaryArmPair

/-! The graph-degree switch criterion from §4.2, Step 1. -/

namespace Overfull.BoundaryStars

open Finset SimpleGraph KempeSelection BoundaryParity BoundaryRecords BoundarySwitchChoice
open scoped Classical
open private point from Overfull.BoundaryParitySwitch

variable {V : Type*} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj] {d : ℕ}

private theorem big_links (f : J.lineGraph.Coloring (Fin d)) (part : V → Option (Fin 5))
    (u : V) {α : ℝ} (ha : 0≤α) (dp : 0<d) {i j : Fin 5}
    (large : 100*α<linkWeight J d part u i * linkWeight J d part u j) : Large J d part α u i := by
  have pd : (0:ℝ)<d := by exact_mod_cast dp
  let w := linkWeight J d part u
  have num (l : Fin 5) : w l * d = ((link J part u l).card:ℝ) := div_mul_cancel₀ _ pd.ne'
  have bounded (l : Fin 5) : w l ≤ 1 := by
    have c := card_le_univ (colorsAt f u (fun v => part v=some l))
    rw [card_colorsAt,Fintype.card_fin] at c
    exact (div_le_iff₀ pd).mpr (by simpa using (show ((link J part u l).card:ℝ) ≤ d by exact_mod_cast c))
  have lp : 0≤w i := div_nonneg (Nat.cast_nonneg _) pd.le
  have h := mul_le_mul_of_nonneg_left (bounded j) lp
  change 100*α<w i*w j at large
  have li : 8*α≤w i := by linarith
  change 8*α*d≤((link J part u i).card:ℝ)
  rw [←num]
  exact mul_le_mul_of_nonneg_right li pd.le

private structure PairSite (f : J.lineGraph.Coloring (Fin d)) (part : V → Option (Fin 5)) (U : Finset V)
    (u : V) (i j : Fin 5) (a b : Fin d) (h : Fin d × Fin d) where
  left : Site f part U u a h.1 i
  right : Site f part U u b h.2 j
  ah : a≠h.1
  bk : b≠h.2
  ka : h.2≠a
  bh : b≠h.1
  kh : h.2≠h.1

set_option maxHeartbeats 1000000 in
/-- Every switch-graph edge allows an actual proper recolouring that toggles
two specified colours at its two original parts, preserving the other
parities, including those of both helper colours. -/
theorem graph_switch (f : J.lineGraph.Coloring (Fin d)) (part : V → Option (Fin 5)) (U : Finset V)
    (ex : ∀ v, part v=none ↔ v∈U) {α : ℝ} (positive : 0<d) (ha : 0≤α) (one : 1≤α*d)
    (small : (U.card:ℝ)≤α*d) (full : ∀ v∈U, J.degree v=d) (ordinary : ∀ v∉U, (J.degree v:ℝ)≤α*d)
    (priv : HasPrivateLarge J d part α) (target : Fin 5 → Bit) {i j : Fin 5}
    (edge : (switchGraph U (linkWeight J d part) α).Adj i j) {a b : Fin d} (ab : a≠b) :
    ∃ g : J.lineGraph.Coloring (Fin d), Switch (partDefect (fun l => univ.filter (fun v => part v=some l)) target) f g i j a b := by
  classical
  let w := linkWeight J d part
  let loc (u : V) (l : Fin 5) := colorsAt f u (fun v => part v=some l)
  let bad (u : V) (c : Fin d) := {a,b} ∪ blocked f part U α (mate f u c)
  let active (u : V) := 100*α < w u i*w u j
  let choices (u : V) := if active u then goodPairs (loc u i) (loc u j) (bad u a) (bad u b) else ∅
  have locSize (l u) : ((loc u l).card:ℝ) = w u l*d := by
    rw [show (loc u l).card=(link J part u l).card from card_colorsAt f u _]
    exact (div_mul_cancel₀ _ (show (d:ℝ)≠0 by exact_mod_cast positive.ne')).symm
  have badSize (u c) : ((bad u c).card:ℝ) ≤ 43*α*d := by
    have bound := card_union_le ({a,b}:Finset (Fin d)) (blocked f part U α (mate f u c))
    have size : ({a,b}:Finset (Fin d)).card=2 := by simp [ab]
    have up : ((bad u c).card:ℝ) ≤ 2+(blocked f part U α (mate f u c)).card := by
      rw [size] at bound
      exact_mod_cast bound
    linarith only [one,up,blocked_small f part U ex ha small ordinary (mate f u c)]
  have volume := helper_volume U w ha i j edge positive (fun u => loc u i) (fun u => loc u j) (fun u => bad u a)
    (fun u => bad u b) (fun u _ => locSize i u) (fun u _ => locSize j u) (fun u _ _ => badSize u a) (fun u _ _ => badSize u b)
  let ok (u : V) (h : Fin d×Fin d) := u∈U ∧ h∈choices u
  have witnesses (u h) (good : ok u h) : Nonempty (PairSite f part U u i j a b h) := by
    obtain ⟨uu,hc⟩ := good
    have high : active u := by
      by_contra no
      simp [choices,no] at hc
    have chosen : h∈goodPairs (loc u i) (loc u j) (bad u a) (bad u b) := by simpa [choices,high] using hc
    obtain ⟨left,right⟩ := mem_product.mp chosen
    obtain ⟨li,lbad⟩ := mem_sdiff.mp left
    obtain ⟨rj,rbad⟩ := mem_sdiff.mp right
    have ah : a≠h.1 := fun e => lbad (mem_union_left _ (e ▸ mem_insert_self ..))
    have bh : b≠h.1 := fun e => lbad (mem_union_left _ (e ▸ mem_insert_of_mem (mem_singleton_self _)))
    have ka : h.2≠a := fun e => rbad (mem_union_left _ (e ▸ mem_insert_self ..))
    have bk : b≠h.2 := fun e => rbad (mem_union_left _ (e ▸ mem_insert_of_mem (mem_singleton_self _)))
    have bigI := big_links f part u ha positive high
    have reverse : 100*α < w u j*w u i := by rw [mul_comm (w u j)]; exact high
    have bigJ := big_links f part u ha positive reverse
    obtain ⟨A⟩ := make_site f part U ex priv full uu bigI ah li (fun m => lbad (mem_union_right _ m))
    obtain ⟨B⟩ := make_site f part U ex priv full uu bigJ bk rj (fun m => rbad (mem_union_right _ m))
    have diff : h.2≠h.1 := by
      intro eq
      have ax := (A.privateEnd u).mpr rfl
      have bx := (B.privateEnd u).mpr rfl
      have ca : f ⟨s(u,A.start),ax.symm⟩=h.1 := (congrArg f (Subtype.ext Sym2.eq_swap)).trans A.helper
      have cb : f ⟨s(u,B.start),bx.symm⟩=h.2 := (congrArg f (Subtype.ext Sym2.eq_swap)).trans B.helper
      have same := same_neighbor f ax.symm bx.symm (ca.trans (eq.symm.trans cb.symm))
      exact edge.1 (Option.some.inj (A.atStart.symm.trans ((congrArg part same).trans B.atStart)))
    exact ⟨⟨A,B,ah,bk,ka,bh,diff⟩⟩
  let site u h (p : ok u h) := Classical.choice (witnesses u h p)
  let terminal h u := if p : ok u h then ((site u h p).left.lastLabel,(site u h p).right.lastLabel) else (0,0)
  let left h u := if p : ok u h then (site u h p).left.arm.vertices∩U else ∅
  let right h u := if p : ok u h then (site u h p).right.arm.vertices∩U else ∅
  have room : 3*(Fintype.card (Fin 5))^2*(univ:Finset (Fin d×Fin d)).card <
      ∑ u∈U, (choices u).card := volume
  obtain ⟨h,_,u,uu,v,vu,hu,hv,agree,_,freeA,freeB⟩ := select_centres U univ (fun u h => h∈choices u)
    terminal left right (lt_of_lt_of_eq room (sum_congr rfl (fun u _ => congrArg card (by ext h; simp)))) (fun h _ u uu hc => by
      have good : ok u h := ⟨uu,hc⟩
      simpa [left,right,good,uu,(site u h good).left.arm.centre,(site u h good).right.arm.centre] using
        And.intro (site u h good).left.arm.exceptional (site u h good).right.arm.exceptional)
  have su : ok u h := ⟨uu,hu⟩
  have sv : ok v h := ⟨vu,hv⟩
  let X := site u h su
  let Y := site v h sv
  have eqP : X.left.lastLabel=Y.left.lastLabel ∧ X.right.lastLabel=Y.right.lastLabel := by
    simpa [terminal,su,sv,Prod.mk.injEq] using agree
  have identity (w : V) (r : Fin 5) (tag : part w=some r) (l : Fin 5) :
      w∈univ.filter (fun v => part v=some l) ↔ l=r := by simp [tag,eq_comm]
  obtain ⟨g,step⟩ := two_helpers f ab X.ah X.bk X.ka X.bh X.kh U X.left.arm Y.left.arm X.right.arm Y.right.arm
    (by simpa [left,su,vu,X] using freeA) (by simpa [right,su,vu,X] using freeB) _ target
    (identity _ _ X.left.atStart) (identity _ _ X.right.atStart)
    (fun l => (identity _ _ X.left.atStart l).trans (identity _ _ Y.left.atStart l).symm)
    (fun l => (identity _ _ X.right.atStart l).trans (identity _ _ Y.right.atStart l).symm)
    (fun l => by rw [identity _ _ X.left.atLast,identity _ _ Y.left.atLast,eqP.1])
    (fun l => by rw [identity _ _ X.right.atLast,identity _ _ Y.right.atLast,eqP.2])
    X.left.privateEnd X.right.privateEnd X.left.helper X.right.helper
  refine ⟨g,fun l c => ?_⟩
  by_cases li : l=i <;> by_cases lj : l=j <;> by_cases ca : c=a <;> by_cases cb : c=b <;>
    simpa only [point,li,lj,ca,cb,ite_true,ite_false] using step l c

end Overfull.BoundaryStars
