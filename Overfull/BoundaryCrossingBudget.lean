import Overfull.BoundarySelection
import Overfull.BoundarySwitchWeights

/-! Maximum-neighbour assignments and their actual crossing degrees before
the colour-record selection in §4.2, Step 2. -/

namespace Overfull.BoundaryRecords

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj] {d : ℕ}

noncomputable def link (J : SimpleGraph V) [DecidableRel J.Adj] (part : V → Option (Fin 5)) (u : V) (i : Fin 5) :=
  (J.neighborFinset u).filter fun v => part v=some i

noncomputable def linkWeight (J : SimpleGraph V) [DecidableRel J.Adj] (d : ℕ) (part : V → Option (Fin 5)) (u : V) (i : Fin 5) : ℝ :=
  ((link J part u i).card:ℝ)/d

omit [DecidableEq V] in
private theorem crosses_le {L : Type*} [DecidableEq L] (f : J.lineGraph.Coloring (Fin d)) (lab : V → L) (u : V) :
    (crossingColors f lab univ u).card ≤ ((J.neighborFinset u).filter fun v => lab u≠lab v).card := by
  let toColor (v : V) : Option (Fin d) := if h : J.Adj u v then some (f ⟨s(u,v),h⟩) else none
  have sub : (crossingColors f lab univ u).map Function.Embedding.some ⊆
      ((J.neighborFinset u).filter (fun v => lab u≠lab v)).image toColor := by
    intro o ho
    obtain ⟨c,hc,rfl⟩ := mem_map.mp ho
    obtain ⟨_,v,h,unlike,col⟩ := mem_filter.mp hc
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨(J.mem_neighborFinset u v).mpr h,unlike⟩,by simp [toColor,h,col]⟩
  simpa using (card_le_card sub).trans card_image_le

/-- Number of crossing neighbours is bounded by the exceptional set plus
the aggregate size of just the original parts that cross. -/
private theorem covered_neighbors (part : V → Option (Fin 5)) (U : Finset V)
    (ex : ∀ v, part v=none ↔ v∈U) (u : V) (S : Finset V) (out : S⊆J.neighborFinset u)
    (I : Finset (Fin 5)) (labels : ∀ v∈S, ∀ i, part v=some i → i∈I) :
    S.card≤U.card + ∑ i∈I, (link J part u i).card := by
  have cover : S⊆U∪I.biUnion (link J part u) := by
    intro v hv
    cases eq : part v with
    | none => exact mem_union_left _ ((ex v).mp eq)
    | some i => exact mem_union_right _ (mem_biUnion.mpr ⟨i,labels v hv i eq,mem_filter.mpr ⟨out hv,eq⟩⟩)
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))

/-- The initial assignment on the genuine graph. At heavy exceptional
vertices the total crossing degree is at most 120000d. At every other
vertex it is at most 10001αd. These bounds apply to every proper colouring. -/
theorem initial_assignment (part : V → Option (Fin 5)) (U : Finset V)
    (ex : ∀ v, part v=none ↔ v∈U) {α : ℝ} (ha : 0<α) (tiny : α≤1/2) (pos : 0<d)
    (small : (U.card:ℝ) ≤ α*d) (full : ∀ u∈U, J.degree u=d)
    (low : ∀ u∉U, (J.degree u:ℝ) ≤ α*d) :
    let G := switchGraph U (linkWeight J d part) α
    ∃ (lab : V → G.ConnectedComponent) (T : Finset V), T⊆U ∧
      (∀ v i, part v=some i → lab v=G.connectedComponentMk i) ∧
      ∀ f : J.lineGraph.Coloring (Fin d),
        (∑ u∈T, (crossingColors f lab univ u).card) ≤ 120000*d ∧
        ∀ u∉T, ((crossingColors f lab univ u).card:ℝ) ≤ 10001*α*d := by
  classical
  intro G
  let w := linkWeight J d part
  have dp : 0<(d:ℝ) := by exact_mod_cast pos
  have num (u i) : w u i*(d:ℝ) = (link J part u i).card := div_mul_cancel₀ _ dp.ne'
  have nonneg (u i) : 0≤w u i := div_nonneg (Nat.cast_nonneg _) dp.le
  have maxima (u : V) := exists_max_image (univ : Finset (Fin 5)) (w u) univ_nonempty
  choose dom _ best using maxima
  let lab (v : V) := G.connectedComponentMk ((part v).getD (dom v))
  have regular (v i) (h : part v=some i) : lab v=G.connectedComponentMk i := by simp [lab,h]
  let outside (u : V) := univ.filter (fun i => ¬G.Reachable (dom u) i)
  let partialW (u : V) (i : Fin 5) := if i∈outside u then w u i else 0
  have extremal (u : V) := exists_max_image (univ : Finset (Fin 5)) (partialW u) univ_nonempty
  choose alt _ maximal using extremal
  let t (u : V) := partialW u (alt u)
  let T := U.filter (fun u => 2000*α≤t u)
  have posT (u) (hu : u∈T) : 0<t u := by linarith [(mem_filter.mp hu).2]
  have altOut (u) (hu : u∈T) : alt u ∈ outside u := by
    by_contra no
    have e : t u=0 := by simp [t,partialW,no]
    exact (posT u hu).ne' e
  have altEq (u) (hu : u∈T) : t u=w u (alt u) := by simp [t,partialW,altOut u hu]
  have maxDom (u) (hu : u∈U) : 1/10≤w u (dom u) := by
    have cap := covered_neighbors (J := J) part U ex u (J.neighborFinset u) Subset.rfl univ (fun _ _ _ _ => mem_univ _)
    rw [card_neighborFinset_eq_degree,full u hu] at cap
    have upper : (d:ℝ) ≤ U.card + ∑ i, ((link J part u i).card:ℝ) := by exact_mod_cast cap
    have masses := sum_le_sum (s := univ) (fun i hi => mul_le_mul_of_nonneg_right (best u i hi) dp.le)
    simp only [num,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at masses
    have sumBound : (∑ i, ((link J part u i).card:ℝ)) ≤ 5*(w u (dom u)*d) := by
      rw [num]
      exact_mod_cast masses
    have scaled : (1/10:ℝ)*d ≤ w u (dom u)*d := by
      linarith only [upper,small,sumBound,mul_le_mul_of_nonneg_right tiny dp.le]
    exact le_of_mul_le_mul_right scaled dp
  have mass : ∑ u∈T, t u ≤ 20000 := by
    rw [sum_congr rfl altEq]
    exact heavy_mass U T (filter_subset ..) w α ha dom alt (fun u hu => maxDom u (mem_filter.mp hu).1)
      (fun u hu => altEq u hu ▸ (mem_filter.mp hu).2) (fun u hu => (mem_filter.mp (altOut u hu)).2)
  have major (f : J.lineGraph.Coloring (Fin d)) (u : V) (hu : u∈U) :
      ((crossingColors f lab univ u).card:ℝ) ≤ U.card + 5*t u*d := by
    let S := (J.neighborFinset u).filter (fun v => lab u≠lab v)
    have labU : lab u=G.connectedComponentMk (dom u) := by simp [lab,(ex u).mpr hu]
    have bound := covered_neighbors (J := J) part U ex u S (filter_subset ..) (outside u) (fun v hv i vi => by
      refine mem_filter.mpr ⟨mem_univ _,fun reach => ?_⟩
      exact (mem_filter.mp hv).2 (labU.trans ((ConnectedComponent.sound reach).trans (regular v i vi).symm)))
    have n := (crosses_le f lab u).trans bound
    have r : ((crossingColors f lab univ u).card:ℝ) ≤ U.card+∑ i∈outside u, ((link J part u i).card:ℝ) := by exact_mod_cast n
    have avg := sum_le_sum (s := outside u) (fun i hi => mul_le_mul_of_nonneg_right
      (show w u i≤t u by simpa [partialW,hi] using maximal u i (mem_univ i)) dp.le)
    simp only [num,sum_const,nsmul_eq_mul] at avg
    have count : ((outside u).card:ℝ)≤5 := by exact_mod_cast (by simpa using card_le_univ (outside u) : (outside u).card≤5)
    have tn : 0≤t u := by dsimp [t,partialW]; split <;> first | apply nonneg | rfl
    nlinarith only [r,avg,mul_le_mul_of_nonneg_right count (mul_nonneg tn dp.le)]
  refine ⟨lab,T,filter_subset ..,regular,fun f => ⟨?_,?_⟩⟩
  · have each (u) (hu : u∈T) :
        ((crossingColors f lab univ u).card:ℝ) ≤ 6*d*t u := by
      have high := (mem_filter.mp hu).2
      change 2000*α≤t u at high
      have bound := major f u (mem_filter.mp hu).1
      nlinarith only [bound,small,mul_le_mul_of_nonneg_right (show α≤t u by linarith) dp.le]
    have all := sum_le_sum (s := T) each
    rw [←mul_sum] at all
    have up := mul_le_mul_of_nonneg_left mass (show 0≤6*(d:ℝ) by positivity)
    exact_mod_cast (by linarith only [all,up] : (∑ u∈T, ((crossingColors f lab univ u).card:ℝ)) ≤ 120000*d)
  · intro u ut
    by_cases hu : u∈U
    · have notHeavy : t u<2000*α := by simpa [T,hu] using ut
      have bound := major f u hu
      nlinarith only [bound,small,mul_le_mul_of_nonneg_right notHeavy.le dp.le]
    · have deg := (crosses_le f lab u).trans (card_filter_le ..)
      rw [card_neighborFinset_eq_degree] at deg
      have q : ((crossingColors f lab univ u).card:ℝ) ≤ J.degree u := by exact_mod_cast deg
      nlinarith only [q,low u hu,mul_nonneg ha.le dp.le]

end Overfull.BoundaryRecords
