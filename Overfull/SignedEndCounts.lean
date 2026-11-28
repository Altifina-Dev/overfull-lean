import Overfull.SignedSwitchCounts

/-! Correspondence between the incidence counts used to choose a switch
and the numbers of original vertices covered on the two sides of a part. -/

namespace Overfull.KempeSelection
open Finset SimpleGraph SignedTrail
open scoped Classical

variable {V C L : Type*} [DecidableEq C] [DecidableEq V] [DecidableEq L]
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

def sideWeight (side : V → Bool) (v : V) : ℤ := if side v then 1 else -1

noncomputable def partScore (f : G.lineGraph.Coloring C) (c : C) (lab : V → L) (l : L)
    (side : V → Bool) : ℤ :=
  weightedCoverage f c (fun v => if lab v=l then sideWeight side v else 0)

noncomputable def vertexLabel (f : G.lineGraph.Coloring C) (a b : C) (lab : V → L) (v : V) : V ⊕ L :=
  if hit f v a ∧ hit f v b then .inl v else .inr (lab v)

noncomputable def positiveEnds (f : G.lineGraph.Coloring C) (a b : C) (side : V → Bool) :
    Finset (End f a b) :=
  univ.filter (fun x => f (edgeOf x.val)=a ↔ side x.val.fst = true)

noncomputable def endSum {f : G.lineGraph.Coloring C} {a b : C} (S : Finset (End f a b))
    (lab : V → L) (j : V ⊕ L) (side : V → Bool) : ℤ :=
  ∑ x ∈ S, if label f a b lab x=j then (if x ∈ positiveEnds f a b side then 1 else -1) else 0

private theorem endSum_eq_transfer {f : G.lineGraph.Coloring C} {a b : C} (S : Finset (End f a b))
    (lab : V → L) (j : V ⊕ L) (side : V → Bool) :
    endSum S lab j side = ∑ x ∈ S,
      transfer (fun v => if vertexLabel f a b lab v=j then sideWeight side v else 0) x := by
  apply sum_congr rfl
  intro x _
  have labEq : label f a b lab x=vertexLabel f a b lab x.val.fst := rfl
  by_cases eq : vertexLabel f a b lab x.val.fst=j <;>
    by_cases col : f (edgeOf x.val)=a <;> cases ss : side x.val.fst <;>
    simp [transfer,sideWeight,positiveEnds,labEq,eq,col,ss]

private theorem all_transfer (f : G.lineGraph.Coloring C) {a b : C} (ab : a ≠ b) (w : V → ℤ) :
    (∑ x : End f a b, transfer w x) = weightedCoverage f a w - weightedCoverage f b w := by
  let act := univ.filter (fun r : G.Dart => active f a b (edgeOf r))
  have sub := sum_subtype (F := inferInstanceAs (Fintype (End f a b)))
    (p := fun r : G.Dart => active f a b (edgeOf r))
    act (fun r => by simp [act]) (fun r =>
    (if f (edgeOf r)=a then w r.fst else -w r.fst))
  change (∑ x : End f a b, if f (edgeOf x.val)=a then w x.val.fst else -w x.val.fst) = _
  rw [← sub,coverage_eq_dart_sum,coverage_eq_dart_sum,← sum_sub_distrib,Finset.sum_filter]
  apply sum_congr rfl
  intro r _
  by_cases ra : f (edgeOf r)=a <;> by_cases rb : f (edgeOf r)=b <;>
    simp_all [active]

theorem full_endSum (f : G.lineGraph.Coloring C) {a b : C} (ab : a ≠ b)
    (lab : V → L) (j : V ⊕ L) (side : V → Bool) :
    endSum (univ : Finset (End f a b)) lab j side =
      weightedCoverage f a (fun v => if vertexLabel f a b lab v=j then sideWeight side v else 0) -
      weightedCoverage f b (fun v => if vertexLabel f a b lab v=j then sideWeight side v else 0) := by
  rw [endSum_eq_transfer,all_transfer f ab]

omit [Fintype V] [DecidableRel G.Adj] in
/-- A vertex initially covered by both colours is still covered by both
after a proper switch. The two incident edges retain different colours. -/
theorem double_covered_after {f f' : G.lineGraph.Coloring C} {a b : C} (ab : a ≠ b)
    (S : Finset (End f a b)) (values : ∀ e, f' e=switchedValue f a b S e) (v : V)
    (both : hit f v a ∧ hit f v b) : hit f' v a ∧ hit f' v b := by
  obtain ⟨ea,ha,ca⟩ := both.1
  obtain ⟨eb,hb,cb⟩ := both.2
  have ne : ea ≠ eb := fun eq => ab (ca.symm.trans (eq ▸ cb))
  have diff := f'.valid (lineGraph_adj_iff_exists.mpr ⟨ne,v,ha,hb⟩)
  have ca' : f' ea=a ∨ f' ea=b := by
    rw [values,switchedValue]; split <;> simp [ca]
  have cb' : f' eb=a ∨ f' eb=b := by
    rw [values,switchedValue]; split <;> simp [cb]
  rcases ca' with left|left <;> rcases cb' with right|right
  · exact (diff (left.trans right.symm)).elim
  · exact ⟨⟨ea,ha,left⟩,⟨eb,hb,right⟩⟩
  · exact ⟨⟨eb,hb,right⟩,⟨ea,ha,left⟩⟩
  · exact (diff (left.trans right.symm)).elim

omit [DecidableEq C] [DecidableRel G.Adj] in
private theorem remove_doubles {f g h : G.lineGraph.Coloring C} {a b c d : C}
    (lab : V → L) (l : L) (side : V → Bool)
    (both : ∀ v, hit f v a ∧ hit f v b → (hit g v c ↔ hit h v d)) :
    weightedCoverage g c (fun v => if vertexLabel f a b lab v=.inr l then sideWeight side v else 0) -
      weightedCoverage h d (fun v => if vertexLabel f a b lab v=.inr l then sideWeight side v else 0) =
      partScore g c lab l side - partScore h d lab l side := by
  simp only [partScore,weightedCoverage,Finset.sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  by_cases dbl : hit f v a ∧ hit f v b
  · simp only [both v dbl,sub_self]
  · simp only [vertexLabel,dbl,ite_false,Sum.inr.injEq]

theorem full_real_endSum (f : G.lineGraph.Coloring C) {a b : C} (ab : a ≠ b)
    (lab : V → L) (l : L) (side : V → Bool) :
    endSum (univ : Finset (End f a b)) lab (.inr l) side =
      partScore f a lab l side - partScore f b lab l side := by
  rw [full_endSum f ab]
  exact remove_doubles lab l side (fun _ h => iff_of_true h.1 h.2)

theorem full_double_endSum (f : G.lineGraph.Coloring C) {a b : C} (ab : a ≠ b)
    (lab : V → L) (u : V) (side : V → Bool) :
    endSum (univ : Finset (End f a b)) lab (.inl u) side = 0 := by
  rw [full_endSum f ab,sub_eq_zero]
  simp only [weightedCoverage,Finset.sum_filter]
  apply sum_congr rfl
  intro v _
  by_cases both : hit f v a ∧ hit f v b
  · simp [both.1,both.2]
  · simp [vertexLabel,both]

theorem switched_real_endSum {f f' : G.lineGraph.Coloring C} {a b : C} (ab : a ≠ b)
    (S : Finset (End f a b)) (closed : ∀ x ∈ S, reverse f a b x ∈ S)
    (values : ∀ e, f' e = switchedValue f a b S e) (lab : V → L) (l : L) (side : V → Bool) :
    partScore f a lab l side - partScore f' a lab l side = endSum S lab (.inr l) side ∧
    partScore f' b lab l side - partScore f b lab l side = endSum S lab (.inr l) side := by
  rw [endSum_eq_transfer]
  have eq := switch_transfer ab S closed values
    (fun v => if vertexLabel f a b lab v=.inr l then sideWeight side v else 0)
  rw [remove_doubles lab l side (fun v h => iff_of_true h.1 (double_covered_after ab S values v h).1)] at eq
  rw [remove_doubles lab l side (fun v h => iff_of_true (double_covered_after ab S values v h).2 h.2)] at eq
  exact eq

end Overfull.KempeSelection
