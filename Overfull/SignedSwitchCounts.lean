import Overfull.KempeSelection

/-! Changes in the weighted coverage of the original vertices under a
simultaneous two-colour switch. Taking the weights to be the difference
of two side indicators gives the signed difference in Section 3.1. -/

namespace Overfull.KempeSelection

open Finset SimpleGraph

variable {V C : Type*} [DecidableEq C] {G : SimpleGraph V}

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

noncomputable def weightedCoverage (f : G.lineGraph.Coloring C) (c : C) (w : V → ℤ) : ℤ := by
  classical
  exact ∑ v ∈ univ.filter (fun v => hit f v c), w v

theorem coverage_eq_dart_sum (f : G.lineGraph.Coloring C) (c : C) (w : V → ℤ) :
    weightedCoverage f c w = ∑ r : G.Dart, if f (edgeOf r) = c then w r.fst else 0 := by
  classical
  rw [weightedCoverage, ← Finset.sum_filter]
  symm
  apply sum_bij (fun (r : G.Dart) _ => r.fst)
  · intro r hr
    exact mem_filter.mpr ⟨mem_univ _, edgeOf r, Sym2.mem_mk_left .., (mem_filter.mp hr).2⟩
  · intro r hr s hs same
    have col : f (edgeOf r) = f (edgeOf s) := (mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm
    have eq : edgeOf r = edgeOf s := by
      by_contra ne
      exact f.valid (lineGraph_adj_iff_exists.mpr
        ⟨ne,r.fst,Sym2.mem_mk_left ..,same ▸ Sym2.mem_mk_left ..⟩) col
    rcases (dart_edge_eq_iff r s).mp (congrArg Subtype.val eq) with eq|eq
    · exact eq
    · exact (s.fst_ne_snd (same.symm.trans (congrArg (fun z : G.Dart => z.fst) eq))).elim
  · intro v hv
    obtain ⟨e,mem,col⟩ := (mem_filter.mp hv).2
    obtain ⟨u,hu⟩ := Sym2.mem_iff_exists.mp mem
    have adj : G.Adj v u := G.mem_edgeSet.mp (hu ▸ e.property)
    let r : G.Dart := ⟨(v,u),adj⟩
    have eEq : edgeOf r = e := Subtype.ext hu.symm
    exact ⟨r,mem_filter.mpr ⟨mem_univ _,eEq ▸ col⟩,rfl⟩
  · intro _ _
    rfl

def transfer {f : G.lineGraph.Coloring C} {a b : C} (w : V → ℤ) (x : End f a b) : ℤ :=
  if f (edgeOf x.val) = a then w x.val.fst else -w x.val.fst

omit [DecidableEq C] [Fintype V] [DecidableRel G.Adj] in
theorem chosen_iff_dart_chosen {f : G.lineGraph.Coloring C} {a b : C}
    (S : Finset (End f a b)) (closed : ∀ x ∈ S, reverse f a b x ∈ S) (r : G.Dart) :
    edgeOf r ∈ chosenEdges S ↔ r ∈ S.image Subtype.val := by
  constructor
  · intro hr
    obtain ⟨z,hz,eq⟩ := mem_image.mp hr
    obtain h|h := (dart_edge_eq_iff r z.val).mp (congrArg Subtype.val eq.symm)
    · exact mem_image.mpr ⟨z,hz,h.symm⟩
    · exact mem_image.mpr ⟨reverse f a b z,closed z hz,h.symm⟩
  · rintro hr
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    exact mem_image_of_mem _ hz

/-- The sum is over selected incidences, even when both endpoints of an
edge belong to the same part. Each weight is attached to the original vertex. -/
theorem switch_coverage_change {f f' : G.lineGraph.Coloring C} {a b : C}
    (S : Finset (End f a b)) (closed : ∀ x ∈ S, reverse f a b x ∈ S)
    (values : ∀ e, f' e = switchedValue f a b S e) (c : C) (w : V → ℤ) :
    weightedCoverage f c w - weightedCoverage f' c w =
      ∑ x ∈ S, ((if f (edgeOf x.val) = c then w x.val.fst else 0) -
        (if Equiv.swap a b (f (edgeOf x.val)) = c then w x.val.fst else 0)) := by
  classical
  rw [coverage_eq_dart_sum,coverage_eq_dart_sum,← sum_sub_distrib]
  let delta (r : G.Dart) :=
    ((if f (edgeOf r) = c then w r.fst else 0) - (if f' (edgeOf r) = c then w r.fst else 0))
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
      have sel : edgeOf x.val ∈ chosenEdges S := mem_image_of_mem _ hx
      simp only [delta,values,switchedValue,sel,ite_true]

/-- The two switched colours have opposite changes for every vertex weight. -/
theorem switch_transfer {f f' : G.lineGraph.Coloring C} {a b : C} (ab : a ≠ b)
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

end Overfull.KempeSelection
