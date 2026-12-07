import Overfull.V64BoundaryRemainderAdmissible
import Overfull.V64BoundaryPathCircuit

/-! The separate circuits of the reserve colors in the proof of Theorem 4.1
(TeX lines 2444–2447 and 2580–2581). A reserve color realizes the forest
record `T₀`: it has one crossing copy in each category of `T₀`, and its
copies avoid `W`. "In the quotient on the labels, the auxiliary edge
associated with each pair in `ℳ` closes the corresponding path of `T₀`. Thus,
in any color assigned to `T₀`, different auxiliary types lie on separate
circuits." For a reserve color `c` and a path of `T₀`, that is, an auxiliary
type `t`, the copies of the color on the path and the auxiliary edge `(t,c)`
form a compatible circuit of `Q`. -/

namespace Overfull.V64

open Finset ContractCircuit Forbidden
open scoped Classical

namespace BoundaryData

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {k : ℕ}
  {part : V → Option (Fin k)} {a : ℝ} {D : ℕ} {S : BoundaryData G part a D} {r : ℕ}
  {paths : List (Σ x y : G.CombinedLabel part a D, (Crossings.recordGraph S.T₀).Walk x y)}

/-- The category of a copy of a reserve color is the pair of the labels of
its ends: "all these reserve colors avoid `W`". -/
theorem Valid.reserve_category (h : S.Valid r) {c : Fin D} (hc : S.recOf c = some S.T₀)
    {e : ↥(G.boundaryCopies part)} (he : e ∈ S.cls c) :
    Crossings.category (G.detachedBoundary part a D) S.final S.W e =
      Sum.inr s(S.final ((G.detachedBoundary part a D).ends e).1,
        S.final ((G.detachedBoundary part a D).ends e).2) := by
  obtain ⟨h1,h2⟩ := h.coloring.reserve_avoid c hc e he
  exact Crossings.category_of_avoid h1 h2

/-- The labels of the ends of a copy of a reserve color in a category. -/
theorem Valid.reserve_labels (h : S.Valid r) {c : Fin D} (hc : S.recOf c = some S.T₀)
    {e : ↥(G.boundaryCopies part)} (he : e ∈ S.cls c) {u v : G.CombinedLabel part a D}
    (cat : Crossings.category (G.detachedBoundary part a D) S.final S.W e = Sum.inr s(u,v)) :
    (S.final ((G.detachedBoundary part a D).ends e).1 = u ∧
        S.final ((G.detachedBoundary part a D).ends e).2 = v) ∨
      (S.final ((G.detachedBoundary part a D).ends e).1 = v ∧
        S.final ((G.detachedBoundary part a D).ends e).2 = u) := by
  rw [h.reserve_category hc he] at cat
  exact Sym2.eq_iff.mp (Sum.inr.inj cat)

/-- A reserve color has a crossing copy in every category of the forest. -/
theorem Valid.reserve_copy (h : S.Valid r) {c : Fin D} (hc : S.recOf c = some S.T₀)
    {u v : G.CombinedLabel part a D} (adj : (Crossings.recordGraph S.T₀).Adj u v) :
    ∃ f : ↥S.crossing, f.val ∈ S.cls c ∧
      Crossings.category (G.detachedBoundary part a D) S.final S.W f.val = Sum.inr s(u,v) := by
  have real := h.coloring.system.realizes c S.T₀ hc
  unfold Crossings.recordGraph at adj
  have mem : Sum.inr s(u,v) ∈
      Crossings.recordOf (G.detachedBoundary part a D) S.final S.W (S.cls c) := by
    rw [real.image]
    exact ((SimpleGraph.fromEdgeSet_adj _).mp adj).1
  unfold Crossings.recordOf at mem
  obtain ⟨e,he,cat⟩ := mem_image_inst.mp mem
  exact ⟨⟨e,mem_crossing.mpr (real.cat e he).1⟩,he,cat⟩

/-- The circuit of a reserve color along a path of the forest: its edges are
the copies of the color in the categories of the path, and the auxiliary edge
of the type of the path whose index is the color. -/
theorem Valid.reserve_circuit (h : S.Valid r) {c : Fin D} (hc : S.recOf c = some S.T₀)
    (t : PairType paths) (path : t.val.2.2.IsPath) (ne : t.val.1 ≠ t.val.2.1) :
    ∃ C : Circuit (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D),
      ∀ e, e ∈ C.edges ↔ e = Sum.inr (t,c) ∨
        ∃ f : ↥S.crossing, e = Sum.inl f ∧ f.val ∈ S.cls c ∧ ∃ s ∈ t.val.2.2.edges,
          Crossings.category (G.detachedBoundary part a D) S.final S.W f.val = Sum.inr s := by
  have real := h.coloring.system.realizes c S.T₀ hc
  -- the copy of the color in each category of the forest
  have copy : ∀ u v : G.CombinedLabel part a D,
      ∃ e : ↥S.crossing ⊕ PairType paths × Fin D, (Crossings.recordGraph S.T₀).Adj u v →
        ∃ f : ↥S.crossing, e = Sum.inl f ∧ f.val ∈ S.cls c ∧
          Crossings.category (G.detachedBoundary part a D) S.final S.W f.val =
            Sum.inr s(u,v) := by
    intro u v
    by_cases adj : (Crossings.recordGraph S.T₀).Adj u v
    · obtain ⟨f,mem,cat⟩ := h.reserve_copy hc adj
      exact ⟨Sum.inl f,fun _ => ⟨f,rfl,mem,cat⟩⟩
    · exact ⟨Sum.inr (t,c),fun adj' => (adj adj').elim⟩
  choose ed hed using copy
  -- the forbidden part of the copy at its first label
  obtain ⟨pt,hpt⟩ : ∃ pt : G.CombinedLabel part a D → G.CombinedLabel part a D →
      G.DetachedBoundaryVertex part a D ⊕ PairType paths × Bool, ∀ u v, pt u v =
        Sum.elim (fun f : ↥S.crossing => Sum.inl
          (if S.final (S.crossingGraph.ends f).1 = u then (S.crossingGraph.ends f).1
            else (S.crossingGraph.ends f).2))
          (fun _ => Sum.inr (t,false)) (ed u v) := ⟨_,fun _ _ => rfl⟩
  have key : ∀ u v, (Crossings.recordGraph S.T₀).Adj u v → ∃ f : ↥S.crossing,
      ed u v = Sum.inl f ∧ f.val ∈ S.cls c ∧
        Crossings.category (G.detachedBoundary part a D) S.final S.W f.val = Sum.inr s(u,v) ∧
      ∃ wu wv, pt u v = Sum.inl wu ∧ pt v u = Sum.inl wv ∧ S.final wu = u ∧ S.final wv = v ∧
        (G.detachedBoundary part a D).Incident wu f.val ∧
        (S.crossingGraph.ends f = (wu,wv) ∨ S.crossingGraph.ends f = (wv,wu)) := by
    intro u v adj
    obtain ⟨f,eq₁,mem,cat⟩ := hed u v adj
    obtain ⟨f',eq₂,mem',cat'⟩ := hed v u adj.symm
    have same : f' = f := by
      apply Subtype.ext
      apply real.inj (mem_coe.mpr mem') (mem_coe.mpr mem)
      rw [cat',cat,Sym2.eq_swap]
    rw [same] at eq₂
    have ptuv := hpt u v
    have ptvu := hpt v u
    rw [eq₁,Sum.elim_inl] at ptuv
    rw [eq₂,Sum.elim_inl] at ptvu
    refine ⟨f,eq₁,mem,cat,?_⟩
    rcases h.reserve_labels hc mem cat with ⟨l1,l2⟩ | ⟨l1,l2⟩
    · have first : S.final (S.crossingGraph.ends f).1 = u := l1
      have notV : S.final (S.crossingGraph.ends f).1 ≠ v := fun eq => adj.ne (first.symm.trans eq)
      rw [ite_eq_left first] at ptuv
      rw [ite_eq_right notV] at ptvu
      exact ⟨_,_,ptuv,ptvu,l1,l2,Or.inl rfl,Or.inl rfl⟩
    · have first : S.final (S.crossingGraph.ends f).1 = v := l1
      have notU : S.final (S.crossingGraph.ends f).1 ≠ u :=
        fun eq => adj.ne (eq.symm.trans first)
      rw [ite_eq_right notU] at ptuv
      rw [ite_eq_left first] at ptvu
      exact ⟨_,_,ptuv,ptvu,l2,l1,Or.inr rfl,Or.inr rfl⟩
  have edge : ∀ u v, (Crossings.recordGraph S.T₀).Adj u v →
      ((S.crossingGraph.augmentedQuotient S.final (pairOf paths) D).left (ed u v) = (u,pt u v) ∧
        (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D).right (ed u v) =
          (v,pt v u)) ∨
      ((S.crossingGraph.augmentedQuotient S.final (pairOf paths) D).left (ed u v) = (v,pt v u) ∧
        (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D).right (ed u v) =
          (u,pt u v)) := by
    intro u v adj
    obtain ⟨f,eq,_,_,wu,wv,pu,pv,lu,lv,_,ends⟩ := key u v adj
    rw [eq,pu,pv]
    have left : (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D).left (Sum.inl f) =
        (S.final (S.crossingGraph.ends f).1,Sum.inl (S.crossingGraph.ends f).1) := rfl
    have right : (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D).right (Sum.inl f) =
        (S.final (S.crossingGraph.ends f).2,Sum.inl (S.crossingGraph.ends f).2) := rfl
    rw [left,right]
    rcases ends with e | e
    · left
      rw [e,lu,lv]
      exact ⟨rfl,rfl⟩
    · right
      rw [e,lu,lv]
      exact ⟨rfl,rfl⟩
  have apart : ∀ v u w, (Crossings.recordGraph S.T₀).Adj v u →
      (Crossings.recordGraph S.T₀).Adj v w → u ≠ w → pt v u ≠ pt v w := by
    intro v u w adjU adjW different same
    obtain ⟨f,_,mem,cat,x,_,px,_,_,_,inc,_⟩ := key v u adjU
    obtain ⟨f',_,mem',cat',x',_,px',_,_,_,inc',_⟩ := key v w adjW
    have xx : x = x' := Sum.inl.inj (px.symm.trans (same.trans px'))
    rw [← xx] at inc'
    have ff : f.val = f'.val := real.matching mem mem' inc inc'
    rw [ff,cat'] at cat
    rcases Sym2.eq_iff.mp (Sum.inr.inj cat) with ⟨_,eq⟩ | ⟨eq,_⟩
    · exact different eq.symm
    · exact adjU.ne eq
  have nodup : (t.val.2.2.darts.map fun d => ed d.fst d.snd).Nodup := by
    have edgesNodup : (t.val.2.2.darts.map SimpleGraph.Dart.edge).Nodup :=
      path.isTrail.edges_nodup
    refine List.Nodup.map_on (fun d hd d' hd' eq => ?_) (List.Nodup.of_map _ edgesNodup)
    apply List.inj_on_of_nodup_map edgesNodup hd hd'
    obtain ⟨f,e1,_,cat,_⟩ := key d.fst d.snd d.adj
    obtain ⟨f',e1',_,cat',_⟩ := key d'.fst d'.snd d'.adj
    have same : f = f' := Sum.inl.inj (e1.symm.trans (eq.trans e1'))
    rw [same] at cat
    exact Sum.inr.inj (cat.symm.trans cat')
  obtain ⟨C,hC⟩ := circuit_of_path
    (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) (Crossings.recordGraph S.T₀)
    ed pt edge apart t.val.2.2 path ne (Sum.inr (t,c)) (Sum.inr (t,false)) (Sum.inr (t,true))
    rfl rfl
    (fun u adj => by
      obtain ⟨_,_,_,_,wu,_,pu,_⟩ := key _ u adj
      rw [pu]
      exact Sum.inl_ne_inr)
    (fun w adj => by
      obtain ⟨_,_,_,_,wu,_,pu,_⟩ := key _ w adj
      rw [pu]
      exact Sum.inl_ne_inr)
    (fun d _ => by
      obtain ⟨f,eq,_⟩ := key d.fst d.snd d.adj
      rw [eq]
      exact Sum.inl_ne_inr)
    nodup
  refine ⟨C,fun e => ?_⟩
  rw [hC e]
  apply or_congr_right
  constructor
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨f,eq,mem,cat,_⟩ := key d.fst d.snd d.adj
    exact ⟨f,eq,mem,d.edge,List.mem_map_of_mem hd,cat⟩
  · rintro ⟨f,rfl,mem,s,hs,cat⟩
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hs
    obtain ⟨f',eq,mem',cat',_⟩ := key d.fst d.snd d.adj
    have same : f' = f := by
      apply Subtype.ext
      apply real.inj (mem_coe.mpr mem') (mem_coe.mpr mem)
      rw [cat',cat]
      rfl
    rw [same] at eq
    exact ⟨d,hd,eq⟩

end BoundaryData

end Overfull.V64
