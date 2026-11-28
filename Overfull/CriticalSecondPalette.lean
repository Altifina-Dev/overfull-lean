import Overfull.CriticalSecondRow

/-! A bad colour at a selected neighbour gives a second neighbour at
which every colour in the original set reaches a high vertex. -/

namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (c : PEC G (Fin D))

private theorem second_row_free_y {x y z t : V} (nv : 7≤Fintype.card V) (nd : 13≤D)
    (hole : Hole c x y) (nc : ¬G.lineGraph.Colorable D) (maxD : G.maxDegree≤D)
    {q : ℝ} (small : (G.degree x:ℝ)+q≤D) {a b p : Fin D}
    (xz : c.col x z=some a) (sel : a∈badColours c q y)
    (xt : c.col x t=some b) (ba : b≠a) (bad : b∈badColours c q z) (yp : c.IsFree y p) :
    ∃ u, c.col t u=some p ∧ q≤G.degree u := by
  classical
  have py : p∈badColours c q y := mem_filter.mpr ⟨mem_univ _,Or.inl yp⟩
  have bp : b≠p := by
    intro e
    obtain ⟨u,bc,high⟩ := high_edge_in_selected_row c nv nd hole nc maxD small xz sel ba.symm
      (mem_union_left _ (e ▸ py))
    exact not_lt_of_ge high ((bad_iff c q z b).mp bad u bc)
  have tx := (c.col_adj xt).ne.symm
  have ty : t≠y := fun e => by rw [e,hole.2.1] at xt; contradiction
  have swap_case {d : Fin D} (xd : c.IsFree x d)
      (away : ¬(c.kempeGraph d p).Reachable x t) : ∃ u, c.col t u=some p ∧ q≤G.degree u := by
    let f := outside c d p x
    have xx : (c.kempeGraph d p).Reachable x x := SimpleGraph.Reachable.refl _
    have yy := linked hole nc (first_tip hole) xd yp
    have bd : b≠d := fun e => xd t (e ▸ xt)
    have stable (v) : f.col z v=some b ↔ c.col z v=some b := by
      by_cases r : (c.kempeGraph d p).Reachable x z
      · rw [show f.col z v=c.col z v from outside_on x r]
      · rw [show f.col z v=(c.col z v).map (Equiv.swap d p) from outside_off x r]
        cases h : c.col z v with
        | none => simp
        | some j =>
          simp only [Option.map_some,Option.some.injEq]
          rw [Equiv.swap_apply_eq_iff,Equiv.swap_apply_of_ne_of_ne bd bp]
    have selected : a∈badColours f q y := (bad_iff_of_colour c (fun v => by
      rw [show f.col y v=c.col y v from outside_on x yy])).mpr sel
    obtain ⟨u,du,high⟩ := second_row_missing f nv nd (hole.outside d p x) nc maxD small
      ((outside_on x xx).trans xz) selected ((outside_on x xx).trans xt) ba
      ((bad_iff_of_colour c stable).mpr bad) ((outside_free_on xx d).mpr xd)
    change (outside c d p x).col t u=some d at du
    rw [outside_off x away] at du
    refine ⟨u,?_,high⟩
    cases color : c.col t u with
    | none => simp [color] at du
    | some i =>
      rw [color,Option.map_some,Option.some.injEq] at du
      have eq := congrArg (Equiv.swap d p) du
      simpa using eq
  by_cases absent : c.IsFree t p
  · have mx := missing_exact_at c hole
    have lim := (G.degree_le_maxDegree x).trans maxD
    obtain ⟨d,dm⟩ := card_pos.mp (show 0<(missing c x).card by omega)
    have free := (mem_missing ..).mp dm
    exact swap_case free (linked_excludes hole nc free yp tx ty (Or.inr absent))
  obtain ⟨v,notnot⟩ := not_forall.mp absent
  have tv := not_not.mp notnot
  by_cases high : q≤G.degree v
  · exact ⟨v,tv,high⟩
  have low := lt_of_not_ge high
  have limit : G.degree x+G.degree v<D := by
    exact_mod_cast (show (G.degree x:ℝ)+G.degree v<D by linarith)
  obtain ⟨d,dm⟩ := card_pos.mp ((by decide : 0<2).trans_le (common_missing c hole limit))
  have xd := (mem_missing ..).mp (mem_inter.mp dm).1
  have vd := (mem_missing ..).mp (mem_inter.mp dm).2
  have vx : v≠x := fun e => by rw [e,c.col_symm t x,xt] at tv; exact bp (Option.some.inj tv)
  have vy : v≠y := fun e => yp t (e ▸ (c.col_symm v t).trans tv)
  have away := linked_excludes hole nc xd yp vx vy (Or.inl vd)
  exact swap_case xd (fun reach => away (reach.trans (PEC.kempeGraph_adj_of_col (a:=d) (Or.inr tv)).reachable))

theorem high_edge_in_second_row {x y z t : V} (nv : 7≤Fintype.card V) (nd : 13≤D)
    (hole : Hole c x y) (nc : ¬G.lineGraph.Colorable D) (maxD : G.maxDegree≤D)
    {q : ℝ} (small : (G.degree x:ℝ)+q≤D) {a b p : Fin D}
    (xz : c.col x z=some a) (sel : a∈badColours c q y) (xt : c.col x t=some b)
    (ba : b≠a) (bad : b∈badColours c q z) (wanted : p∈badColours c q y ∪ missing c x) :
    ∃ u, c.col t u=some p ∧ q≤G.degree u := by
  classical
  rcases mem_union.mp wanted with py|px
  · rcases (mem_filter.mp py).2 with yp|⟨w,yw,low⟩
    · exact second_row_free_y c nv nd hole nc maxD small xz sel xt ba bad yp
    have noB : b∉badColours c q y ∪ missing c x := by
      intro inside
      obtain ⟨u,col,high⟩ := high_edge_in_selected_row c nv nd hole nc maxD small xz sel ba.symm inside
      exact not_lt_of_ge high ((bad_iff c q z b).mp bad u col)
    have raw : G.degree x+G.degree w<D := by
      exact_mod_cast (show (G.degree x:ℝ)+G.degree w<D by linarith)
    obtain ⟨d,hd⟩ := card_pos.mp ((by decide : 0<2).trans_le (common_missing c hole raw))
    obtain ⟨dx,dw⟩ := mem_inter.mp hd
    have cardY := missing_exact_at c (hole.reverse c)
    have degreeY := (G.degree_le_maxDegree y).trans maxD
    obtain ⟨h,hy⟩ := card_pos.mp (show 0<(missing c y).card by omega)
    have yh := (mem_missing ..).mp hy
    have bd : b≠d := fun e => noB (mem_union_right _ (e ▸ dx))
    have bh : b≠h := fun e => noB (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,Or.inl (e ▸ yh)⟩))
    have bp : b≠p := fun e => noB (mem_union_left _ (e ▸ py))
    have pd : p≠d := fun e => (mem_missing ..).mp dw y (e ▸ (c.col_symm w y).trans yw)
    have ph : p≠h := fun e => yh w (e ▸ yw)
    obtain ⟨f,hf,fp,xv,fy,_,protect⟩ := low_switch_rows c hole nc low yw yh
      ((mem_missing ..).mp dx) ((mem_missing ..).mp dw)
    have bad' := (bad_iff_of_colour c (fun u => ⟨(protect b bd bh z u).1,
      (protect b bd bh z u).2 bp⟩)).mpr bad
    obtain ⟨u,col,high⟩ := second_row_free_y f nv nd hf nc maxD small ((xv z).trans xz)
      (fy ▸ sel) ((xv t).trans xt) ba bad' fp
    exact ⟨u,(protect p pd ph t u).1 col,high⟩
  · exact second_row_missing c nv nd hole nc maxD small xz sel xt ba bad ((mem_missing ..).mp px)

end Overfull.CaoChen
