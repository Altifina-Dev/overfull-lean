import Overfull.CaoChenBoard
import Overfull.CaoChenLowFork

/-! Realize the seven distinguished vertices and thirteen tracked colors
on an actual rainbow fork. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing Board
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def openingDiagram : Diagram :=
  ⟨0,1,[⟨1,2,0⟩,⟨2,3,1⟩,⟨2,4,2⟩,⟨3,5,3⟩,⟨4,6,4⟩],
    [(0,0),(0,1),(0,2),(0,3),(6,3),(0,4),(5,4),
     (0,5),(5,5),(6,5),(0,6),(5,6),(6,6),(0,7),(5,7),(6,7),(0,8),(5,8),(6,8),
     (0,9),(5,9),(6,9),(0,10),(5,10),(6,10),(0,11),(5,11),(6,11),(1,12)]⟩

omit [DecidableEq V] in
private theorem extra_colors (c : PEC G (Fin G.maxDegree)) {k : ℕ} (degrees : 3*k+13≤G.maxDegree)
    (S : Finset V) (F : Finset (Fin G.maxDegree)) (ls : S.card≤3) (lf : F.card≤6)
    (small : ∀ v∈S, G.degree v≤k) :
    ∃ e : Fin 7 ↪ Fin G.maxDegree, ∀ i, e i∉F ∧ ∀ v∈S, c.IsFree v (e i) := by
  classical
  let U := S.biUnion (fun v => (missing c v)ᶜ)
  have bound : U.card≤3*k := (card_biUnion_le_card_mul S _ k
    (fun v h => (used_le_degree c v).trans (small v h))).trans (Nat.mul_le_mul_right _ ls)
  have cu := card_union_le U F
  have room : 7≤(U ∪ F)ᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨T,sub,count⟩ := exists_subset_card_eq room
  let b : Fin 7 ≃ ↥T := (Fintype.equivFinOfCardEq (by simpa using count : Fintype.card ↥T=7)).symm
  let e : Fin 7 ↪ Fin G.maxDegree := ⟨fun i => (b i).val,Subtype.val_injective.comp b.injective⟩
  refine ⟨e,fun i => ?_⟩
  have off := mem_compl.mp (sub (b i).property)
  refine ⟨fun f => off (mem_union_right _ f),fun v hv => ?_⟩
  apply (mem_missing c _ _).mp
  by_contra missed
  exact off (mem_union_left F (mem_biUnion.mpr ⟨v,hv,mem_compl.mpr missed⟩))

theorem realize_fork {k : ℕ} (space : 3*k+13≤G.maxDegree) {c : PEC G (Fin G.maxDegree)} {x y z : V}
    {α : Fin G.maxDegree} (crit : CriticalDischarging.Critical G) (low : G.degree x≤k)
    (hole : Hole c y x) (base : c.col y z=some α) (free : c.IsFree x α)
    (R : Rainbow G k c x y z α) :
    ∃ L : Labels V G.maxDegree, Holds L c openingDiagram := by
  classical
  let u := R.inner
  let t := R.tip
  let b := R.stem
  let g := R.terminal
  have yx := hole.1.ne
  have yz := (c.col_adj base).ne
  have xz : x≠z := fun eq => by rw [←eq,hole.2.1] at base; contradiction
  have xu (i : Fin 2) : x≠u i := fun eq =>
    R.stem_free i z (((congrArg (fun v => c.col v z) eq).trans (c.col_symm ..)).trans (R.first i))
  have yu (i : Fin 2) : y≠u i := (R.inner_ne i).symm
  have zu (i : Fin 2) : z≠u i := (c.col_adj (R.first i)).ne
  have xt (i : Fin 2) : x≠t i := fun eq => (R.tip_out i).1 (by
    change t i∈closed G y
    rw [←eq]
    exact mem_insert_of_mem ((G.mem_neighborFinset ..).mpr hole.1))
  have yt (i : Fin 2) : y≠t i := fun eq => (R.tip_out i).1 (by change t i∈closed G y; rw [←eq]; exact mem_insert_self ..)
  have zt (i : Fin 2) : z≠t i := fun eq => (R.tip_out i).2 (by change t i∈closed G z; rw [←eq]; exact mem_insert_self ..)
  have ut (i j : Fin 2) : u i≠t j := fun eq => (R.tip_out j).2 (by
    change t j∈closed G z
    rw [←eq]
    exact mem_insert_of_mem ((G.mem_neighborFinset ..).mpr (c.col_adj (R.first i))))
  have uu : u 0≠u 1 := u.injective.ne (by decide)
  have tt : t 0≠t 1 := t.injective.ne (by decide)
  let nodes := [x,y,z,u 0,u 1,t 0,t 1]
  have nd : nodes.Nodup := by
    simp [nodes,yx.symm,xz,yz,xu,yu,zu,xt,yt,zt,ut,uu,tt]
  let node : Port ↪ V := ⟨nodes.get,nd.injective_get⟩
  let B := [α,b 0,b 1,g 0,g 1]
  have ab (i : Fin 2) : α≠b i := fun eq =>
    (yu i) (c.col_proper (((c.col_symm ..).trans base).trans (congrArg some eq)) (R.first i))
  have ag (i : Fin 2) : α≠g i := (R.terminal_off i).symm
  have bg (i j : Fin 2) : b i≠g j := (R.terminal_stem j i).symm
  have bb : b 0≠b 1 := fun eq => uu (c.col_proper ((R.first 0).trans (congrArg some eq)) (R.first 1))
  have gg : g 0≠g 1 := fun eq => R.cross_free 1 0 (by decide) (u 1)
    (((c.col_symm ..).trans (R.second 1)).trans (congrArg some eq.symm))
  have bd : B.Nodup := by simp [B,ab,ag,bg,bb,gg]
  have allx (a : Fin G.maxDegree) (ha : a∈B) : c.IsFree x a := by
    simp only [B,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl
    exacts [free,R.stem_free 0,R.stem_free 1,R.terminal_free 0,R.terminal_free 1]
  have dy := hole.endpoint c
  have dmax := G.degree_le_maxDegree y
  obtain ⟨η,hη⟩ := card_pos.mp (show 0<(missing c y).card by omega)
  have fy := (mem_missing c _ _).mp hη
  have eta : η∉B := fun h => center_tip_disjoint hole (no_coloring G crit) (first_tip hole) fy (allx _ h)
  let S := [x,t 0,t 1].toFinset
  let F := (η::B).toFinset
  obtain ⟨e,ep⟩ := extra_colors G c space S F
    (List.toFinset_card_le _) (List.toFinset_card_le _) (by
      intro v hv
      simp only [S,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl
      exacts [low,(R.tip_low 0).le,(R.tip_low 1).le])
  have avoid (i) : e i∉η::B := fun h => (ep i).1 (List.mem_toFinset.mpr h)
  have extx (i) : c.IsFree x (e i) := (ep i).2 _ (by simp [S])
  have extt (i) (j : Fin 2) : c.IsFree (t j) (e i) := (ep i).2 _ (by
    have h : j=0 ∨ j=1 := by omega
    rcases h with rfl|rfl <;> simp [S])
  let colors := B ++ List.ofFn (fun i => e i) ++ [η]
  have ndc : colors.Nodup := by
    have ed := List.nodup_ofFn_ofInjective e.injective
    rw [show colors=(B ++ List.ofFn (fun i => e i)) ++ [η] by rfl,List.nodup_append,List.nodup_append]
    refine ⟨⟨bd,ed,?_⟩,by simp,?_⟩
    · intro p hp q hq he
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      exact avoid i (List.mem_cons_of_mem _ (he ▸ hp))
    · intro p hp q hq he
      obtain rfl := List.mem_singleton.mp hq
      subst p
      rcases List.mem_append.mp hp with h|h
      · exact eta h
      · obtain ⟨i,eq⟩ := List.mem_ofFn.mp h
        exact avoid i (List.mem_cons.mpr (Or.inl eq))
  let ink : Tone ↪ Fin G.maxDegree := ⟨colors.get,ndc.injective_get⟩
  let L : Labels V G.maxDegree := ⟨node,ink⟩
  refine ⟨L,⟨hole.reverse c,?_,?_⟩⟩
  · intro E h
    simp only [openingDiagram,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    exacts [base,R.first 0,R.first 1,R.second 0,R.second 1]
  · intro a h
    simp only [openingDiagram,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact free
      | exact R.stem_free _
      | exact R.terminal_free _
      | exact R.cross_free 1 0 (by decide)
      | exact R.cross_free 0 1 (by decide)
      | exact extx _
      | exact extt _ 0
      | exact extt _ 1
      | exact fy

end Overfull.CaoChen
