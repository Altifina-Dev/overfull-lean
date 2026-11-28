import Overfull.BoundaryCrossingBudget
import Overfull.BoundaryArms

/-! Colour sets on incident edges and the small-link exclusions used to
prepare a helper-colour switch. -/

namespace Overfull.BoundaryStars

open Finset SimpleGraph BoundaryRecords KempeSelection
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj] {d : ℕ}

noncomputable def colorsAt (f : J.lineGraph.Coloring (Fin d)) (u : V) (P : V → Prop) [DecidablePred P] :=
  univ.filter (fun c => ∃ v, ∃ h : J.Adj u v, P v ∧ f ⟨s(u,v),h⟩=c)

omit [Fintype V] [DecidableRel J.Adj] in
theorem same_neighbor (f : J.lineGraph.Coloring (Fin d)) {u x y : V}
    (ux : J.Adj u x) (uy : J.Adj u y) (eq : f ⟨s(u,x),ux⟩=f ⟨s(u,y),uy⟩) : x=y := by
  by_contra ne
  have adj : J.lineGraph.Adj ⟨s(u,x),ux⟩ ⟨s(u,y),uy⟩ := lineGraph_adj_iff_exists.mpr
    ⟨fun h => ne (Sym2.congr_right.mp (congrArg (fun z : J.edgeSet => z.val) h)),u,Sym2.mem_mk_left ..,Sym2.mem_mk_left ..⟩
  exact f.valid adj eq

theorem card_colorsAt (f : J.lineGraph.Coloring (Fin d)) (u : V) (P : V → Prop) [DecidablePred P] :
    (colorsAt f u P).card=((J.neighborFinset u).filter P).card := by
  classical
  let col (v : V) : Option (Fin d) := if h : J.Adj u v then some (f ⟨s(u,v),h⟩) else none
  let N := (J.neighborFinset u).filter P
  have eq : (colorsAt f u P).map Function.Embedding.some = N.image col := by
    ext o
    constructor
    · intro ho
      obtain ⟨c,hc,rfl⟩ := mem_map.mp ho
      obtain ⟨_,v,h,p,colv⟩ := mem_filter.mp hc
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨(J.mem_neighborFinset u v).mpr h,p⟩,by simp [col,h,colv]⟩
    · intro ho
      obtain ⟨v,vm,rfl⟩ := mem_image.mp ho
      have h := (J.mem_neighborFinset u v).mp (mem_filter.mp vm).1
      exact mem_map.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,v,h,(mem_filter.mp vm).2,rfl⟩,by simp [col,h]⟩
  have inj : (↑N:Set V).InjOn col := by
    intro x hx y hy eq
    have a := (J.mem_neighborFinset u x).mp (mem_filter.mp hx).1
    have b := (J.mem_neighborFinset u y).mp (mem_filter.mp hy).1
    exact same_neighbor f a b (by simpa [col,a,b] using eq)
  rw [←card_map Function.Embedding.some (s := colorsAt f u P),eq,card_image_of_injOn inj]

theorem saturated_neighbor (f : J.lineGraph.Coloring (Fin d)) {u : V} (full : J.degree u=d) (c : Fin d) :
    ∃ w, ∃ h : J.Adj u w, f ⟨s(u,w),h⟩=c := by
  have card : (colorsAt f u (fun _ => True)).card=Fintype.card (Fin d) := by
    rw [card_colorsAt]; simp [full]
  have hc := (eq_univ_iff_forall.mp (eq_univ_of_card _ card)) c
  obtain ⟨_,w,h,_,col⟩ := mem_filter.mp hc
  exact ⟨w,h,col⟩

omit [DecidableEq V] in
theorem color_missing {f : J.lineGraph.Coloring (Fin d)} {v : V} {c : Fin d}
    (h : c∉colorsAt f v (fun _ => True)) : ¬hit f v c := by
  rintro ⟨⟨e,he⟩,ve,col⟩
  apply h
  induction e using Sym2.inductionOn with
  | _ w z =>
    obtain rfl|rfl := Sym2.mem_iff.mp ve
    · exact mem_filter.mpr ⟨mem_univ _,z,he,trivial,col⟩
    · exact mem_filter.mpr ⟨mem_univ _,w,(show J.Adj w v from he).symm,trivial,
        (congrArg f (Subtype.ext Sym2.eq_swap)).trans col⟩

def Large (J : SimpleGraph V) [DecidableRel J.Adj] (d : ℕ) (part : V → Option (Fin 5))
    (α : ℝ) (u : V) (i : Fin 5) := 8*α*d ≤ ((link J part u i).card:ℝ)

def HasPrivateLarge (J : SimpleGraph V) [DecidableRel J.Adj] (d : ℕ) (part : V → Option (Fin 5))
    (α : ℝ) : Prop := ∀ u, part u=none → ∀ i, Large J d part α u i →
    ∀ x, J.Adj u x → part x=some i → ∀ w, J.Adj x w ↔ w=u

/-- At an exceptional centre at most 41αd colours use either a small link
or a second exceptional vertex. -/
theorem outside_large_links (f : J.lineGraph.Coloring (Fin d)) (part : V → Option (Fin 5))
    (U : Finset V) (ex : ∀ v, part v=none ↔ v∈U) (u : V) {α : ℝ}
    (small : (U.card:ℝ) ≤ α*d) (ha : 0≤α) :
    ((colorsAt f u (fun w => ¬∃ i, part w=some i ∧ Large J d part α u i)).card:ℝ) ≤ 41*α*d := by
  rw [card_colorsAt]
  let smallParts := univ.filter (fun i => ¬Large J d part α u i)
  let rest := (J.neighborFinset u).filter (fun w => ¬∃ i, part w=some i ∧ Large J d part α u i)
  have covered : rest⊆U∪smallParts.biUnion (link J part u) := by
    intro w hw
    cases tag : part w with
    | none => exact mem_union_left _ ((ex w).mp tag)
    | some i =>
      obtain ⟨near,smallLink⟩ := mem_filter.mp hw
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,fun large => smallLink ⟨i,tag,large⟩⟩,
        mem_filter.mpr ⟨near,tag⟩⟩)
  have total := (card_le_card covered).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
  have bound : (rest.card:ℝ) ≤ U.card+∑ i∈smallParts, ((link J part u i).card:ℝ) := by exact_mod_cast total
  have each := sum_le_sum (s := smallParts) (fun i hi => (le_of_not_ge (mem_filter.mp hi).2 :
    ((link J part u i).card:ℝ) ≤ 8*α*d))
  simp only [sum_const,nsmul_eq_mul] at each
  have size : (smallParts.card:ℝ)≤5 := by exact_mod_cast (by simpa using card_le_univ smallParts : smallParts.card≤5)
  change (rest.card:ℝ) ≤ _
  nlinarith only [small,bound,each,mul_le_mul_of_nonneg_right size (show 0≤8*α*d by positivity)]

end Overfull.BoundaryStars
