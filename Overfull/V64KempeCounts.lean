import Overfull.V64KempeSelection

/-! Changes in the weighted coverage of the vertices under a simultaneous
two-color switch in a multigraph, and the correspondence between dart
counts and the numbers of covered vertices on the two sides of a part. -/

namespace Overfull.V64.Kempe

open Finset Overfull.SignedTrail
open scoped Classical

variable {V E C L : Type*} [Fintype V] [Fintype E] {G : Multigraph V E}

noncomputable def weightedCoverage (f : Coloring G C) (c : C) (w : V → ℤ) : ℤ :=
  ∑ v ∈ univ.filter (fun v => hit f v c), w v

theorem coverage_eq_dart_sum (f : Coloring G C) (c : C) (w : V → ℤ) :
    weightedCoverage f c w = ∑ r : E × Bool, if f r.1 = c then w (start G r) else 0 := by
  rw [weightedCoverage, ← Finset.sum_filter]
  symm
  apply sum_bij (fun (r : E × Bool) _ => start G r)
  · intro r hr
    exact mem_filter.mpr ⟨mem_univ _, r.1, start_incident G r, (mem_filter.mp hr).2⟩
  · intro r hr s hs same
    exact one_end f r s same ((mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm)
  · intro v hv
    obtain ⟨e,mem,col⟩ := (mem_filter.mp hv).2
    obtain ⟨x,hx,ex⟩ := point_end e v mem
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,by rw [ex]; exact col⟩,hx⟩
  · intro _ _
    rfl

noncomputable def transfer {f : Coloring G C} {a b : C} (w : V → ℤ) (x : End f a b) : ℤ :=
  if f x.val.1 = a then w (start G x.val) else -w (start G x.val)

omit [Fintype V] [Fintype E] in
theorem chosen_iff_dart_chosen {f : Coloring G C} {a b : C}
    (S : Finset (End f a b)) (closed : ∀ x ∈ S, reverse f a b x ∈ S) (r : E × Bool) :
    r.1 ∈ chosenEdges S ↔ r ∈ S.image Subtype.val := by
  constructor
  · intro hr
    obtain ⟨z,hz,eq⟩ := mem_image.mp hr
    obtain h|h := same_edge r z.val eq.symm
    · exact mem_image.mpr ⟨z,hz,h.symm⟩
    · exact mem_image.mpr ⟨reverse f a b z,closed z hz,h.symm⟩
  · rintro hr
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    exact mem_image_of_mem _ hz

/-- The sum is over selected darts, even when both ends of a copy belong
to the same part. Each weight is attached to the original vertex. -/
theorem switch_coverage_change {f f' : Coloring G C} {a b : C}
    (S : Finset (End f a b)) (closed : ∀ x ∈ S, reverse f a b x ∈ S)
    (values : ∀ e, f' e = switchedValue f a b S e) (c : C) (w : V → ℤ) :
    weightedCoverage f c w - weightedCoverage f' c w =
      ∑ x ∈ S, ((if f x.val.1 = c then w (start G x.val) else 0) -
        (if Equiv.swap a b (f x.val.1) = c then w (start G x.val) else 0)) := by
  rw [coverage_eq_dart_sum,coverage_eq_dart_sum,← sum_sub_distrib]
  let delta (r : E × Bool) :=
    ((if f r.1 = c then w (start G r) else 0) - (if f' r.1 = c then w (start G r) else 0))
  change ∑ r, delta r = _
  calc
    _ = ∑ r ∈ S.image Subtype.val, delta r := by
      symm
      apply sum_subset (subset_univ _)
      intro r _ hr
      have no := mt (chosen_iff_dart_chosen S closed r).mp hr
      simp only [delta,values,switchedValue,no,ite_false,sub_self]
    _ = ∑ x ∈ S, delta x.val := sum_image (fun _ _ _ _ h => Subtype.ext h)
    _ = _ := by
      apply sum_congr rfl
      intro x hx
      have sel : x.val.1 ∈ chosenEdges S := mem_image_of_mem _ hx
      simp only [delta,values,switchedValue,sel,ite_true]

/-- The two switched colors have opposite changes for every vertex weight. -/
theorem switch_transfer {f f' : Coloring G C} {a b : C} (ab : a ≠ b)
    (S : Finset (End f a b)) (closed : ∀ x ∈ S, reverse f a b x ∈ S)
    (values : ∀ e, f' e = switchedValue f a b S e) (w : V → ℤ) :
    weightedCoverage f a w - weightedCoverage f' a w = ∑ x ∈ S, transfer w x ∧
    weightedCoverage f' b w - weightedCoverage f b w = ∑ x ∈ S, transfer w x := by
  constructor
  · rw [switch_coverage_change S closed values]
    apply sum_congr rfl
    intro x _
    rcases x.property with h|h <;> simp [transfer,h,ab.symm]
  · rw [← neg_sub, switch_coverage_change S closed values,← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    rcases x.property with h|h <;> simp [transfer,h,ab,ab.symm]

noncomputable def sideWeight (side : V → Bool) (v : V) : ℤ := if side v then 1 else -1

noncomputable def partScore (f : Coloring G C) (c : C) (lab : V → L) (l : L)
    (side : V → Bool) : ℤ :=
  weightedCoverage f c (fun v => if lab v = l then sideWeight side v else 0)

noncomputable def vertexLabel (f : Coloring G C) (a b : C) (lab : V → L) (v : V) : V ⊕ L :=
  if hit f v a ∧ hit f v b then .inl v else .inr (lab v)

noncomputable def positiveEnds (f : Coloring G C) (a b : C) (side : V → Bool) :
    Finset (End f a b) :=
  univ.filter (fun x => f x.val.1 = a ↔ side (start G x.val) = true)

noncomputable def endSum {f : Coloring G C} {a b : C} (S : Finset (End f a b))
    (lab : V → L) (j : V ⊕ L) (side : V → Bool) : ℤ :=
  ∑ x ∈ S, if label f a b lab x = j then (if x ∈ positiveEnds f a b side then 1 else -1) else 0

omit [Fintype V] in
private theorem endSum_eq_transfer {f : Coloring G C} {a b : C} (S : Finset (End f a b))
    (lab : V → L) (j : V ⊕ L) (side : V → Bool) :
    endSum S lab j side = ∑ x ∈ S,
      transfer (fun v => if vertexLabel f a b lab v = j then sideWeight side v else 0) x := by
  apply sum_congr rfl
  intro x _
  have labEq : label f a b lab x = vertexLabel f a b lab (start G x.val) := rfl
  by_cases eq : vertexLabel f a b lab (start G x.val) = j <;>
    by_cases col : f x.val.1 = a <;> cases ss : side (start G x.val) <;>
    simp [transfer,sideWeight,positiveEnds,labEq,eq,col,ss]

private theorem all_transfer (f : Coloring G C) {a b : C} (ab : a ≠ b) (w : V → ℤ) :
    (∑ x : End f a b, transfer w x) = weightedCoverage f a w - weightedCoverage f b w := by
  let act := univ.filter (fun r : E × Bool => active f a b r.1)
  have sub := sum_subtype (F := inferInstanceAs (Fintype (End f a b)))
    (p := fun r : E × Bool => active f a b r.1)
    act (fun r => by simp [act]) (fun r =>
    (if f r.1 = a then w (start G r) else -w (start G r)))
  change (∑ x : End f a b, if f x.val.1 = a then w (start G x.val) else -w (start G x.val)) = _
  rw [← sub,coverage_eq_dart_sum,coverage_eq_dart_sum,← sum_sub_distrib,Finset.sum_filter]
  apply sum_congr rfl
  intro r _
  by_cases ra : f r.1 = a <;> by_cases rb : f r.1 = b <;>
    simp_all [active]

theorem full_endSum (f : Coloring G C) {a b : C} (ab : a ≠ b)
    (lab : V → L) (j : V ⊕ L) (side : V → Bool) :
    endSum (univ : Finset (End f a b)) lab j side =
      weightedCoverage f a (fun v => if vertexLabel f a b lab v = j then sideWeight side v else 0) -
      weightedCoverage f b (fun v => if vertexLabel f a b lab v = j then sideWeight side v else 0) := by
  rw [endSum_eq_transfer,all_transfer f ab]

omit [Fintype V] [Fintype E] in
/-- A vertex initially covered by both colors is still covered by both
after a proper switch. The two incident copies retain different colors. -/
theorem double_covered_after {f f' : Coloring G C} {a b : C} (ab : a ≠ b)
    (S : Finset (End f a b)) (values : ∀ e, f' e = switchedValue f a b S e) (v : V)
    (both : hit f v a ∧ hit f v b) : hit f' v a ∧ hit f' v b := by
  obtain ⟨ea,ha,ca⟩ := both.1
  obtain ⟨eb,hb,cb⟩ := both.2
  have ne : ea ≠ eb := fun eq => ab (ca.symm.trans (eq ▸ cb))
  have diff : f' ea ≠ f' eb := fun h => ne (f'.proper ha hb h)
  have ca' : f' ea = a ∨ f' ea = b := by
    rw [values,switchedValue]; split <;> simp [ca]
  have cb' : f' eb = a ∨ f' eb = b := by
    rw [values,switchedValue]; split <;> simp [cb]
  rcases ca' with left|left <;> rcases cb' with right|right
  · exact (diff (left.trans right.symm)).elim
  · exact ⟨⟨ea,ha,left⟩,⟨eb,hb,right⟩⟩
  · exact ⟨⟨eb,hb,right⟩,⟨ea,ha,left⟩⟩
  · exact (diff (left.trans right.symm)).elim

omit [Fintype E] in
private theorem remove_doubles {f g h : Coloring G C} {a b c d : C}
    (lab : V → L) (l : L) (side : V → Bool)
    (both : ∀ v, hit f v a ∧ hit f v b → (hit g v c ↔ hit h v d)) :
    weightedCoverage g c (fun v => if vertexLabel f a b lab v = .inr l then sideWeight side v else 0) -
      weightedCoverage h d (fun v => if vertexLabel f a b lab v = .inr l then sideWeight side v else 0) =
      partScore g c lab l side - partScore h d lab l side := by
  simp only [partScore,weightedCoverage,Finset.sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  by_cases dbl : hit f v a ∧ hit f v b
  · simp only [both v dbl,sub_self]
  · simp only [vertexLabel,dbl,ite_false,Sum.inr.injEq]

theorem full_real_endSum (f : Coloring G C) {a b : C} (ab : a ≠ b)
    (lab : V → L) (l : L) (side : V → Bool) :
    endSum (univ : Finset (End f a b)) lab (.inr l) side =
      partScore f a lab l side - partScore f b lab l side := by
  rw [full_endSum f ab]
  exact remove_doubles lab l side (fun _ h => iff_of_true h.1 h.2)

theorem full_double_endSum (f : Coloring G C) {a b : C} (ab : a ≠ b)
    (lab : V → L) (u : V) (side : V → Bool) :
    endSum (univ : Finset (End f a b)) lab (.inl u) side = 0 := by
  rw [full_endSum f ab,sub_eq_zero]
  simp only [weightedCoverage,Finset.sum_filter]
  apply sum_congr rfl
  intro v _
  by_cases both : hit f v a ∧ hit f v b
  · simp [both.1,both.2]
  · simp [vertexLabel,both]

theorem switched_real_endSum {f f' : Coloring G C} {a b : C} (ab : a ≠ b)
    (S : Finset (End f a b)) (closed : ∀ x ∈ S, reverse f a b x ∈ S)
    (values : ∀ e, f' e = switchedValue f a b S e) (lab : V → L) (l : L) (side : V → Bool) :
    partScore f a lab l side - partScore f' a lab l side = endSum S lab (.inr l) side ∧
    partScore f' b lab l side - partScore f b lab l side = endSum S lab (.inr l) side := by
  rw [endSum_eq_transfer]
  have eq := switch_transfer ab S closed values
    (fun v => if vertexLabel f a b lab v = .inr l then sideWeight side v else 0)
  rw [remove_doubles lab l side (fun v h => iff_of_true h.1 (double_covered_after ab S values v h).1)] at eq
  rw [remove_doubles lab l side (fun v h => iff_of_true (double_covered_after ab S values v h).2 h.2)] at eq
  exact eq

end Overfull.V64.Kempe
