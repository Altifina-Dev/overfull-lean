import Overfull.BoundaryStarColors

/-! Producing the physical short or long alternating arm from each available
helper colour at an exceptional centre. -/

namespace Overfull.BoundaryStars

open Finset SimpleGraph KempeSelection BoundaryParity BoundaryRecords
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj] {d : ℕ}

/-- The vertex paired to a given colour at an exceptional hub. Outside
saturated hubs the fallback value is immaterial. -/
noncomputable def mate (f : J.lineGraph.Coloring (Fin d)) (u : V) (c : Fin d) : V :=
  if h : ∃ w, ∃ adj : J.Adj u w, f ⟨s(u,w),adj⟩=c then h.choose else u

theorem mate_spec (f : J.lineGraph.Coloring (Fin d)) {u : V} (full : J.degree u=d) (c : Fin d) :
    ∃ adj : J.Adj u (mate f u c), f ⟨s(u,mate f u c),adj⟩=c := by
  have h := saturated_neighbor f full c
  simpa only [mate,dite_eq_left h] using h.choose_spec

noncomputable def blocked (f : J.lineGraph.Coloring (Fin d)) (part : V → Option (Fin 5)) (U : Finset V)
    (α : ℝ) (v : V) :=
  if v∈U then colorsAt f v (fun w => ¬∃ i, part w=some i ∧ Large J d part α v i)
  else colorsAt f v (fun _ => True)

theorem blocked_small (f : J.lineGraph.Coloring (Fin d)) (part : V → Option (Fin 5)) (U : Finset V)
    (ex : ∀ v, part v=none ↔ v∈U) {α : ℝ} (ha : 0≤α) (small : (U.card:ℝ)≤α*d)
    (ordinary : ∀ v∉U, (J.degree v:ℝ)≤α*d) (v : V) :
    ((blocked f part U α v).card:ℝ)≤41*α*d := by
  by_cases vu : v∈U
  · simpa [blocked,vu] using outside_large_links f part U ex v small ha
  · have bound := ordinary v vu
    simp only [blocked,vu,ite_false,card_colorsAt,filter_true_of_mem (fun _ _ => trivial),card_neighborFinset_eq_degree]
    nlinarith only [bound,mul_nonneg ha (Nat.cast_nonneg d (α:=ℝ))]

structure Site (f : J.lineGraph.Coloring (Fin d)) (part : V → Option (Fin 5)) (U : Finset V)
    (u : V) (a h : Fin d) (i : Fin 5) where
  start : V
  last : V
  lastLabel : Fin 5
  atStart : part start=some i
  atLast : part last=some lastLabel
  privateEnd : ∀ w, J.Adj start w ↔ w=u
  helper : f ⟨s(start,u),(privateEnd u).mpr rfl⟩=h
  arm : Arm f a h U u start last

/-- Every helper chosen on a large link and passing the exclusion test at
the specified-colour mate produces one of the two native alternating paths. -/
theorem make_site (f : J.lineGraph.Coloring (Fin d)) (part : V → Option (Fin 5)) (U : Finset V)
    (ex : ∀ v, part v=none ↔ v∈U) {α : ℝ} (priv : HasPrivateLarge J d part α)
    (saturated : ∀ v∈U, J.degree v=d) {u : V} (hu : u∈U)
    {i : Fin 5} (large : Large J d part α u i) {a h : Fin d} (ah : a≠h)
    (location : h∈colorsAt f u (fun w => part w=some i))
    (allowed : h∉blocked f part U α (mate f u a)) : Nonempty (Site f part U u a h i) := by
  obtain ⟨_,x,ux,tagX,paintX⟩ := mem_filter.mp location
  have first := priv u ((ex u).mpr hu) i large x ux tagX
  have blue : f ⟨s(x,u),(first u).mpr rfl⟩=h := (congrArg f (Subtype.ext Sym2.eq_swap)).trans paintX
  let z := mate f u a
  obtain ⟨uz,red⟩ := mate_spec f (saturated u hu) a
  change J.Adj u z at uz
  have notX : x∉U := fun m => by rw [(ex x).mpr m] at tagX; contradiction
  by_cases zu : z∈U
  · obtain ⟨y,zy,paintY⟩ := saturated_neighbor f (saturated z zu) h
    have good : ∃ j, part y=some j ∧ Large J d part α z j := by
      by_contra bad
      apply allowed
      change h∈blocked f part U α z
      simp only [blocked,zu,ite_true]
      exact mem_filter.mpr ⟨mem_univ _,y,zy,bad,paintY⟩
    obtain ⟨j,tagY,big⟩ := good
    have last := priv z ((ex z).mpr zu) j big y zy tagY
    have paint : f ⟨s(y,z),(last z).mpr rfl⟩=h := (congrArg f (Subtype.ext Sym2.eq_swap)).trans paintY
    have notY : y∉U := fun m => by rw [(ex y).mpr m] at tagY; contradiction
    exact ⟨⟨x,y,j,tagX,tagY,first,blue,long_arm f ah U first last uz blue red paint ⟨notX,notY⟩⟩⟩
  · obtain ⟨j,tagZ⟩ := Option.ne_none_iff_exists'.mp (fun h => zu ((ex z).mp h))
    have absent : h∉colorsAt f z (fun _ => True) := by
      change h∉blocked f part U α z at allowed
      simpa [blocked,zu] using allowed
    exact ⟨⟨x,z,j,tagX,tagZ,first,blue,short_arm f ah U first uz blue red ⟨notX,zu⟩ (color_missing absent)⟩⟩

end Overfull.BoundaryStars
