import Overfull.V64SwitchLinks
import Overfull.V64SwitchPairCount

/-! Combined labels and the estimates (4.3) in the proof of Theorem 4.1 (TeX
lines 2153–2196), for an arbitrary multigraph with labels: the connected
components of `Q₀` as combined labels, the edges set aside, the assignment of
the vertices to combined labels, crossing edges and the crossing degree
`d_×`, the number `t(u)`, the set `U₁`, the bound `a_{i(u)}(u) ≥ 1/(2k)`, and
the two estimates (4.3).

The assignment of an exceptional vertex `u` uses a label `main u = i(u)`. The
results hold for every function `main` that maximizes `a_i(u)` at each
exceptional vertex. -/

set_option autoImplicit false

namespace Overfull.V64

open Finset
open scoped Classical

/-- The pair of two labels, written with increasing entries. -/
def orderedPair {k : ℕ} (i j : Fin k) : Fin k × Fin k :=
  if i < j then (i,j) else (j,i)

theorem orderedPair_cases {k : ℕ} (i j : Fin k) :
    (i < j ∧ orderedPair i j = (i,j)) ∨ (¬ i < j ∧ orderedPair i j = (j,i)) := by
  unfold orderedPair
  by_cases h : i < j
  · exact Or.inl ⟨h,ite_eq_left h⟩
  · exact Or.inr ⟨h,ite_eq_right h⟩

theorem orderedPair_lt {k : ℕ} {i j : Fin k} (ne : i ≠ j) :
    (orderedPair i j).1 < (orderedPair i j).2 := by
  rcases orderedPair_cases i j with ⟨h,eq⟩ | ⟨h,eq⟩
  · rw [eq]
    exact h
  · rw [eq]
    exact lt_of_le_of_ne (not_lt.mp h) ne.symm

namespace Multigraph

variable {W F : Type*} [Fintype W] [Fintype F] (H : Multigraph W F) {k : ℕ}
  (lab : W → Option (Fin k)) (a : ℝ) (D : ℕ)

/-- "Use the connected components of `Q₀` as combined labels" (TeX line 2153):
the combined label that contains an original label. -/
noncomputable def combinedLabel (i : Fin k) : (H.switchGraph lab a D).ConnectedComponent :=
  (H.switchGraph lab a D).connectedComponentMk i

/-- Two original labels have the same combined label exactly when they are
joined by a path of `Q₀`. -/
theorem combinedLabel_eq_iff {i j : Fin k} :
    H.combinedLabel lab a D i = H.combinedLabel lab a D j ↔
      (H.switchGraph lab a D).Reachable i j :=
  SimpleGraph.ConnectedComponent.eq

/-- The edges set aside (TeX lines 2154–2155): "the edges with neither end in
`U` that join distinct sets `V_i,V_j` whose original labels lie in the same
component". -/
noncomputable def setAside : Finset F :=
  univ.filter fun e => ∃ i j, lab (H.ends e).1 = some i ∧ lab (H.ends e).2 = some j ∧
    i ≠ j ∧ H.combinedLabel lab a D i = H.combinedLabel lab a D j

omit [Fintype W] in
/-- A label `i(u)` maximizing `a_i(u)` exists at every vertex (TeX line 2157). -/
theorem exists_main (k1 : 1 ≤ k) : ∃ main : W → Fin k,
    ∀ u j, H.linkWeight lab D u j ≤ H.linkWeight lab D u (main u) := by
  have nonempty : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,k1⟩,mem_univ _⟩
  have ex (u : W) := exists_max_image (univ : Finset (Fin k))
    (fun j => H.linkWeight lab D u j) nonempty
  choose main _ best using ex
  exact ⟨main,fun u j => best u j (mem_univ j)⟩

variable (main : W → Fin k)

/-- The assignment of the vertices to combined labels (TeX lines 2156–2159):
an exceptional vertex `u` is assigned to the combined label that contains
`main u`, and every other vertex to the combined label that contains its
label. -/
noncomputable def assigned (w : W) : (H.switchGraph lab a D).ConnectedComponent :=
  H.combinedLabel lab a D ((lab w).getD (main w))

theorem assigned_of_exceptional {u : W} (hu : lab u = none) :
    H.assigned lab a D main u = H.combinedLabel lab a D (main u) := by
  unfold assigned
  rw [hu]
  rfl

theorem assigned_of_label {v : W} {i : Fin k} (hv : lab v = some i) :
    H.assigned lab a D main v = H.combinedLabel lab a D i := by
  unfold assigned
  rw [hv]
  rfl

/-- "An edge crosses if its ends have different combined labels" (TeX line 2162). -/
def Crossing (e : F) : Prop :=
  H.assigned lab a D main (H.ends e).1 ≠ H.assigned lab a D main (H.ends e).2

/-- The crossing degree `d_×(v)`: the degree of `v` in the crossing subgraph
(TeX lines 2164–2165). -/
noncomputable def crossDegree (v : W) : ℕ :=
  ((H.incidentEdges v).filter (H.Crossing lab a D main)).card

/-- The number `t(u)`: "the largest `a_j(u)` outside the assigned component,
zero if there is none" (TeX lines 2165–2166). -/
noncomputable def outsideWeight (u : W) : ℝ :=
  (insert 0 ((univ.filter fun j =>
    H.combinedLabel lab a D j ≠ H.combinedLabel lab a D (main u)).image
      fun j => H.linkWeight lab D u j)).max' (insert_nonempty _ _)

/-- The set `U₁ = {u : t(u) ≥ 2000a}` (TeX line 2167). -/
noncomputable def heavyVertices : Finset W :=
  univ.filter fun u => lab u = none ∧ 2000 * a ≤ H.outsideWeight lab a D main u

theorem mem_heavyVertices {u : W} : u ∈ H.heavyVertices lab a D main ↔
    lab u = none ∧ 2000 * a ≤ H.outsideWeight lab a D main u := by
  rw [heavyVertices,mem_filter]
  exact and_iff_right (mem_univ _)

/-- The set `U₁` is a subset of the exceptional set. -/
theorem heavyVertices_subset :
    H.heavyVertices lab a D main ⊆ univ.filter fun u => lab u = none := by
  intro u hu
  exact mem_filter.mpr ⟨mem_univ _,((H.mem_heavyVertices lab a D main).mp hu).1⟩

/-- The edges set aside do not cross. -/
theorem not_crossing_of_setAside {e : F} (h : e ∈ H.setAside lab a D) :
    ¬ H.Crossing lab a D main e := by
  rw [setAside,mem_filter] at h
  obtain ⟨i,j,h1,h2,_,same⟩ := h.2
  unfold Crossing
  rw [H.assigned_of_label lab a D main h1,H.assigned_of_label lab a D main h2]
  exact fun ne => ne same

/-- A copy at `u` crosses exactly when `u` and its other end have different
combined labels. -/
theorem crossing_iff_of_incident {u : W} {e : F} (inc : H.Incident u e) :
    H.Crossing lab a D main e ↔
      H.assigned lab a D main u ≠ H.assigned lab a D main (H.otherEnd u e) := by
  unfold Crossing
  rcases H.joins_otherEnd inc with h | h
  · have e1 : (H.ends e).1 = u := congrArg Prod.fst h
    have e2 : (H.ends e).2 = H.otherEnd u e := congrArg Prod.snd h
    rw [e1,e2]
  · have e1 : (H.ends e).1 = H.otherEnd u e := congrArg Prod.fst h
    have e2 : (H.ends e).2 = u := congrArg Prod.snd h
    rw [e1,e2]
    exact ne_comm

theorem outsideWeight_nonneg (u : W) : 0 ≤ H.outsideWeight lab a D main u :=
  le_max' _ 0 (mem_insert_self _ _)

theorem linkWeight_le_outsideWeight {u : W} {j : Fin k}
    (hj : H.combinedLabel lab a D j ≠ H.combinedLabel lab a D (main u)) :
    H.linkWeight lab D u j ≤ H.outsideWeight lab a D main u := by
  unfold outsideWeight
  apply le_max'
  apply mem_insert_of_mem
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩

/-- The number `t(u)` is zero or is attained at a label outside the assigned
component. -/
theorem outsideWeight_eq (u : W) : H.outsideWeight lab a D main u = 0 ∨
    ∃ j, H.combinedLabel lab a D j ≠ H.combinedLabel lab a D (main u) ∧
      H.outsideWeight lab a D main u = H.linkWeight lab D u j := by
  have mem := max'_mem (insert 0 ((univ.filter fun j =>
    H.combinedLabel lab a D j ≠ H.combinedLabel lab a D (main u)).image
      fun j => H.linkWeight lab D u j)) (insert_nonempty _ _)
  rcases mem_insert.mp mem with zero | inImage
  · exact Or.inl zero
  · obtain ⟨j,hj,eq⟩ := mem_image.mp inImage
    exact Or.inr ⟨j,(mem_filter.mp hj).2,eq.symm⟩

omit [Fintype W] in
/-- "At most `r|U|` edges at `u` go to `U`, so
`a_{i(u)}(u) ≥ (1-a)/k ≥ 1/(2k)`" (TeX lines 2167–2168). -/
theorem main_weight_ge (half : a ≤ 1/2) (hD : 0 < D) (k1 : 1 ≤ k) {u : W}
    (deg : H.degree u = D) (toU : ((H.exceptionalCopies lab u).card : ℝ) ≤ a * D) {m : Fin k}
    (maximal : ∀ j, H.linkWeight lab D u j ≤ H.linkWeight lab D u m) :
    (1 - a) / k ≤ H.linkWeight lab D u m ∧ 1 / (2 * (k:ℝ)) ≤ H.linkWeight lab D u m := by
  have Dr : (0:ℝ) < D := by exact_mod_cast hD
  have kr : (0:ℝ) < k := by exact_mod_cast k1
  have split := H.degree_eq_exceptional_add_links lab u
  rw [deg] at split
  have cast : (D:ℝ) = (H.exceptionalCopies lab u).card +
      ∑ i, ((H.link lab u i).card : ℝ) := by
    exact_mod_cast split
  have each : ∑ i, ((H.link lab u i).card : ℝ) ≤
      ∑ _i : Fin k, H.linkWeight lab D u m * D := by
    apply sum_le_sum
    intro i _
    rw [← H.linkWeight_mul lab hD u i]
    exact mul_le_mul_of_nonneg_right (maximal i) Dr.le
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at each
  have key : 1 - a ≤ k * H.linkWeight lab D u m := by
    have h : (1 - a) * D ≤ k * H.linkWeight lab D u m * D := by nlinarith
    exact le_of_mul_le_mul_right h Dr
  constructor
  · rw [div_le_iff₀ kr]
    linarith
  · rw [div_le_iff₀ (by linarith : (0:ℝ) < 2 * k)]
    linarith

omit [Fintype W] in
/-- The summand of (4.2) does not depend on the order of the two labels. -/
theorem switchSurplus_orderedPair (i j : Fin k) (v : W) :
    H.switchSurplus lab a D (orderedPair i j).1 (orderedPair i j).2 v =
      H.switchSurplus lab a D i j v := by
  rcases orderedPair_cases i j with ⟨_,eq⟩ | ⟨_,eq⟩
  · have e1 : (orderedPair i j).1 = i := congrArg Prod.fst eq
    have e2 : (orderedPair i j).2 = j := congrArg Prod.snd eq
    rw [e1,e2]
  · have e1 : (orderedPair i j).1 = j := congrArg Prod.fst eq
    have e2 : (orderedPair i j).2 = i := congrArg Prod.snd eq
    rw [e1,e2]
    exact H.switchSurplus_comm lab a D j i v

omit [Fintype W] in
/-- "Since `t(u) ≥ 2000a` and `4k ≤ 20`, we have `t(u)/(4k) ≥ 100a`. Their
contribution to that sum is therefore at least
`t(u)/(2k) - 100a ≥ t(u)/(2k) - t(u)/(4k) = t(u)/(4k)`" (TeX lines
2170–2176): if `a_i(u) ≥ 1/(2k)` and `a_j(u) ≥ 2000a`, the summand of (4.2) at
`u` for the pair `i,j` is at least `a_j(u)/(4k)`. -/
theorem linkWeight_le_surplus (apos : 0 < a) (k1 : 1 ≤ k) (k5 : k ≤ 5) {u : W} {i j : Fin k}
    (major : 1 / (2 * (k:ℝ)) ≤ H.linkWeight lab D u i)
    (heavy : 2000 * a ≤ H.linkWeight lab D u j) :
    H.linkWeight lab D u j ≤ 4 * k * H.switchSurplus lab a D i j u := by
  have kr : (0:ℝ) < k := by exact_mod_cast k1
  have k5r : (k:ℝ) ≤ 5 := by exact_mod_cast k5
  have bound : H.linkWeight lab D u i * H.linkWeight lab D u j - 100 * a ≤
      H.switchSurplus lab a D i j u := by
    unfold switchSurplus
    exact le_max_left _ _
  have nonneg := H.linkWeight_nonneg lab D u j
  have m1 : 1 ≤ H.linkWeight lab D u i * (2 * k) :=
    (div_le_iff₀ (by linarith : (0:ℝ) < 2 * k)).mp major
  have m2 := mul_le_mul_of_nonneg_right m1 nonneg
  have s2 := mul_le_mul_of_nonneg_left bound (by linarith : (0:ℝ) ≤ 4 * k)
  have ka := mul_le_mul_of_nonneg_right k5r apos.le
  linarith

/-- "For each pair of labels in different components of `Q₀`, the sum in (4.2)
is at most `4k²`" (TeX lines 2177–2178). -/
theorem sum_switchSurplus_le {i j : Fin k} (ne : i ≠ j)
    (notAdj : ¬ (H.switchGraph lab a D).Adj i j) :
    ∑ v ∈ univ.filter (fun v => lab v = none), H.switchSurplus lab a D i j v ≤
      4 * (k:ℝ)^2 := by
  by_contra big
  exact notAdj ((H.switchGraph_adj lab).mpr ⟨ne,not_le.mp big⟩)

/-- The vertices of `T` whose pair of labels is a given one contribute at
most `4k²` to the sums in (4.2). -/
theorem sum_fiber_surplus_le (T : Finset W) (sub : ∀ u ∈ T, lab u = none)
    (dom alt : W → Fin k)
    (away : ∀ u ∈ T, ¬ (H.switchGraph lab a D).Reachable (dom u) (alt u))
    (p : Fin k × Fin k) (hp : p ∈ T.image fun u => orderedPair (dom u) (alt u)) :
    ∑ u ∈ T.filter (fun u => orderedPair (dom u) (alt u) = p),
      H.switchSurplus lab a D (dom u) (alt u) u ≤ 4 * (k:ℝ)^2 := by
  obtain ⟨w,wT,rfl⟩ := mem_image.mp hp
  have sep : dom w ≠ alt w := by
    intro eq
    apply away w wT
    rw [eq]
  have total := H.sum_switchSurplus_le lab a D sep (fun adj => away w wT adj.reachable)
  have same : ∀ u ∈ T.filter
      (fun u => orderedPair (dom u) (alt u) = orderedPair (dom w) (alt w)),
      H.switchSurplus lab a D (dom u) (alt u) u =
        H.switchSurplus lab a D (dom w) (alt w) u := by
    intro u hu
    rw [← H.switchSurplus_orderedPair lab a D (dom u) (alt u) u,
      ← H.switchSurplus_orderedPair lab a D (dom w) (alt w) u,(mem_filter.mp hu).2]
  rw [sum_congr rfl same]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_
    fun v _ _ => H.switchSurplus_nonneg lab a D _ _ v) total
  intro u hu
  exact mem_filter.mpr ⟨mem_univ _,sub u (mem_filter.mp hu).1⟩

/-- "For `u ∈ U₁` a label attaining `t(u)` and `i(u)` are nonadjacent in (4.2).
... For each pair of labels in different components of `Q₀`, the sum in (4.2)
is at most `4k²`. Summing over at most `C(k,2) ≤ 10` such pairs gives
`∑ t(u) ≤ 4k·10·4k² ≤ 20000`" (TeX lines 2168–2180), for given labels `dom u`
and `alt u` at the vertices of a set `T` of exceptional vertices. -/
theorem heavy_mass (apos : 0 < a) (k1 : 1 ≤ k) (k5 : k ≤ 5) (T : Finset W)
    (sub : ∀ u ∈ T, lab u = none) (dom alt : W → Fin k)
    (major : ∀ u ∈ T, 1 / (2 * (k:ℝ)) ≤ H.linkWeight lab D u (dom u))
    (heavy : ∀ u ∈ T, 2000 * a ≤ H.linkWeight lab D u (alt u))
    (away : ∀ u ∈ T, ¬ (H.switchGraph lab a D).Reachable (dom u) (alt u)) :
    ∑ u ∈ T, H.linkWeight lab D u (alt u) ≤ 20000 := by
  have kr : (0:ℝ) < k := by exact_mod_cast k1
  have k5r : (k:ℝ) ≤ 5 := by exact_mod_cast k5
  have count : (T.image fun u => orderedPair (dom u) (alt u)).card ≤ 10 := by
    apply card_increasing_pairs_le k k5
    intro p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    apply orderedPair_lt
    intro eq
    apply away u hu
    rw [eq]
  have partition : ∑ p ∈ T.image (fun u => orderedPair (dom u) (alt u)),
      ∑ u ∈ T.filter (fun u => orderedPair (dom u) (alt u) = p),
        H.switchSurplus lab a D (dom u) (alt u) u =
      ∑ u ∈ T, H.switchSurplus lab a D (dom u) (alt u) u :=
    sum_fiberwise_of_maps_to (fun u hu => mem_image_of_mem _ hu) _
  have all := sum_le_sum (H.sum_fiber_surplus_le lab a D T sub dom alt away)
  rw [partition,sum_const,nsmul_eq_mul] at all
  have h := sum_le_sum fun u hu =>
    H.linkWeight_le_surplus lab a D apos k1 k5 (major u hu) (heavy u hu)
  rw [← mul_sum] at h
  have c10 : ((T.image fun u => orderedPair (dom u) (alt u)).card : ℝ) ≤ 10 := by
    exact_mod_cast count
  have bound := le_trans all
    (mul_le_mul_of_nonneg_right c10 (by positivity : (0:ℝ) ≤ 4 * (k:ℝ)^2))
  have step := mul_le_mul_of_nonneg_left bound (by linarith : (0:ℝ) ≤ 4 * k)
  have sq : (k:ℝ) * k ≤ 25 := by
    have h1 := mul_le_mul_of_nonneg_right k5r kr.le
    linarith
  have cube : (k:ℝ) * (k * k) ≤ 125 := by
    have h1 := mul_le_mul_of_nonneg_left sq kr.le
    linarith
  linarith

/-- "`∑_{u ∈ U₁} t(u) ≤ 4k·10·4k² ≤ 20000`" (TeX line 2180). -/
theorem sum_outsideWeight_le (apos : 0 < a) (k1 : 1 ≤ k) (k5 : k ≤ 5)
    (major : ∀ u, lab u = none → 1 / (2 * (k:ℝ)) ≤ H.linkWeight lab D u (main u)) :
    ∑ u ∈ H.heavyVertices lab a D main, H.outsideWeight lab a D main u ≤ 20000 := by
  have ex (u : W) : ∃ j : Fin k, u ∈ H.heavyVertices lab a D main →
      (H.combinedLabel lab a D j ≠ H.combinedLabel lab a D (main u) ∧
        H.outsideWeight lab a D main u = H.linkWeight lab D u j) := by
    by_cases hu : u ∈ H.heavyVertices lab a D main
    · rcases H.outsideWeight_eq lab a D main u with zero | ⟨j,hj,eq⟩
      · have heavy := ((H.mem_heavyVertices lab a D main).mp hu).2
        rw [zero] at heavy
        exact absurd heavy (not_le.mpr (by linarith))
      · exact ⟨j,fun _ => ⟨hj,eq⟩⟩
    · exact ⟨⟨0,k1⟩,fun h => (hu h).elim⟩
  choose alt halt using ex
  have mass := H.heavy_mass lab a D apos k1 k5 (H.heavyVertices lab a D main)
    (fun u hu => ((H.mem_heavyVertices lab a D main).mp hu).1) main alt
    (fun u hu => major u ((H.mem_heavyVertices lab a D main).mp hu).1)
    (fun u hu => by
      rw [← (halt u hu).2]
      exact ((H.mem_heavyVertices lab a D main).mp hu).2)
    (fun u hu reach => (halt u hu).1 (SimpleGraph.ConnectedComponent.sound reach).symm)
  rw [sum_congr rfl (fun u hu => (halt u hu).2)]
  exact mass

/-- "At `u` there are at most `k t(u)Δ + r|U|` crossing edges: at most `t(u)Δ`
go to each outside label, and at most `r|U|` go to `U`" (TeX lines
2181–2183). -/
theorem crossDegree_le (hD : 0 < D) {u : W} (hu : lab u = none) :
    (H.crossDegree lab a D main u : ℝ) ≤
      k * H.outsideWeight lab a D main u * D + (H.exceptionalCopies lab u).card := by
  unfold crossDegree
  obtain ⟨outside,hout⟩ : ∃ S : Finset (Fin k), S = univ.filter fun j =>
      H.combinedLabel lab a D j ≠ H.combinedLabel lab a D (main u) := ⟨_,rfl⟩
  have cover : (H.incidentEdges u).filter (H.Crossing lab a D main) ⊆
      H.exceptionalCopies lab u ∪ outside.biUnion (H.link lab u) := by
    intro e he
    obtain ⟨inc',cross⟩ := mem_filter.mp he
    have inc := H.mem_incidentEdges.mp inc'
    cases tag : lab (H.otherEnd u e) with
    | none => exact mem_union_left _ ((H.mem_exceptionalCopies lab).mpr ⟨inc,tag⟩)
    | some j =>
      refine mem_union_right _ (mem_biUnion.mpr ⟨j,?_,(H.mem_link lab).mpr ⟨inc,tag⟩⟩)
      rw [hout]
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have ne := (H.crossing_iff_of_incident lab a D main inc).mp cross
      rw [H.assigned_of_exceptional lab a D main hu,H.assigned_of_label lab a D main tag] at ne
      exact ne.symm
  have total := (card_le_card cover).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have bound : (((H.incidentEdges u).filter (H.Crossing lab a D main)).card : ℝ) ≤
      (H.exceptionalCopies lab u).card + ∑ j ∈ outside, ((H.link lab u j).card : ℝ) := by
    exact_mod_cast total
  have each : ∑ j ∈ outside, ((H.link lab u j).card : ℝ) ≤
      ∑ _j ∈ outside, H.outsideWeight lab a D main u * D := by
    apply sum_le_sum
    intro j hj
    rw [hout] at hj
    rw [← H.linkWeight_mul lab hD u j]
    exact mul_le_mul_of_nonneg_right
      (H.linkWeight_le_outsideWeight lab a D main (mem_filter.mp hj).2) (Nat.cast_nonneg D)
  rw [sum_const,nsmul_eq_mul] at each
  have size : (outside.card : ℝ) ≤ k := by
    exact_mod_cast (by simpa using card_le_univ outside : outside.card ≤ k)
  have tn := H.outsideWeight_nonneg lab a D main u
  have scaled := mul_le_mul_of_nonneg_right size (mul_nonneg tn (Nat.cast_nonneg D))
  linarith

/-- The estimates (4.3) (TeX lines 2183–2196):
`∑_{u ∈ U₁} d_×(u) ≤ 120000Δ` and `d_×(u) ≤ 10001aΔ` for `u ∈ U \ U₁`. -/
theorem crossing_estimates (apos : 0 < a) (half : a ≤ 1/2) (k1 : 1 ≤ k) (k5 : k ≤ 5)
    (hD : 0 < D) (full : ∀ u, lab u = none → H.degree u = D)
    (toU : ∀ u, lab u = none → ((H.exceptionalCopies lab u).card : ℝ) ≤ a * D)
    (maximal : ∀ u, lab u = none →
      ∀ j, H.linkWeight lab D u j ≤ H.linkWeight lab D u (main u)) :
    ∑ u ∈ H.heavyVertices lab a D main, (H.crossDegree lab a D main u : ℝ) ≤ 120000 * D ∧
      ∀ u, lab u = none → u ∉ H.heavyVertices lab a D main →
        (H.crossDegree lab a D main u : ℝ) ≤ 10001 * a * D := by
  have Dr : (0:ℝ) < D := by exact_mod_cast hD
  have k5r : (k:ℝ) ≤ 5 := by exact_mod_cast k5
  have major (u : W) (hu : lab u = none) :
      1 / (2 * (k:ℝ)) ≤ H.linkWeight lab D u (main u) :=
    (H.main_weight_ge lab a D half hD k1 (full u hu) (toU u hu) (maximal u hu)).2
  have mass := H.sum_outsideWeight_le lab a D main apos k1 k5 major
  constructor
  · have each (u : W) (hu : u ∈ H.heavyVertices lab a D main) :
        (H.crossDegree lab a D main u : ℝ) ≤
          (5 + 1/2000) * D * H.outsideWeight lab a D main u := by
      obtain ⟨uU,heavy⟩ := (H.mem_heavyVertices lab a D main).mp hu
      have bound := H.crossDegree_le lab a D main hD uU
      have exc := toU u uU
      have tn := H.outsideWeight_nonneg lab a D main u
      have kt := mul_le_mul_of_nonneg_right k5r (mul_nonneg tn Dr.le)
      have ad := mul_le_mul_of_nonneg_right heavy Dr.le
      nlinarith
    have total := sum_le_sum each
    rw [← mul_sum] at total
    have scaled := mul_le_mul_of_nonneg_left mass (by positivity : (0:ℝ) ≤ (5 + 1/2000) * D)
    linarith
  · intro u uU notHeavy
    have light : H.outsideWeight lab a D main u < 2000 * a := by
      by_contra no
      exact notHeavy ((H.mem_heavyVertices lab a D main).mpr ⟨uU,not_lt.mp no⟩)
    have bound := H.crossDegree_le lab a D main hD uU
    have exc := toU u uU
    have tn := H.outsideWeight_nonneg lab a D main u
    have kt := mul_le_mul_of_nonneg_right k5r (mul_nonneg tn Dr.le)
    have td := mul_le_mul_of_nonneg_right light.le Dr.le
    nlinarith

/-- The second estimate of (4.3) in the form "`d_×(u) ≤ 10001aΔ` for
`u ∈ U \ U₁`" (TeX lines 2190–2195). -/
theorem crossDegree_le_of_light (apos : 0 < a) (half : a ≤ 1/2) (k1 : 1 ≤ k) (k5 : k ≤ 5)
    (hD : 0 < D) (full : ∀ u, lab u = none → H.degree u = D)
    (toU : ∀ u, lab u = none → ((H.exceptionalCopies lab u).card : ℝ) ≤ a * D)
    (maximal : ∀ u, lab u = none →
      ∀ j, H.linkWeight lab D u j ≤ H.linkWeight lab D u (main u)) :
    ∀ u ∈ (univ.filter fun u => lab u = none) \ H.heavyVertices lab a D main,
      (H.crossDegree lab a D main u : ℝ) ≤ 10001 * a * D := by
  intro u hu
  obtain ⟨uU,light⟩ := mem_sdiff.mp hu
  exact (H.crossing_estimates lab a D main apos half k1 k5 hD full toU maximal).2 u
    (mem_filter.mp uU).2 light

end Multigraph

end Overfull.V64
