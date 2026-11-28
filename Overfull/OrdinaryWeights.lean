import Overfull.PaletteTransport
import Overfull.DoubleCover

/-! Averaging the two lifts of a fractional solution on the bipartite double
cover. The descended weights are defined on the actual unordered graph edges. -/

namespace Overfull.OrdinaryWeights

open Finset SimpleGraph

variable {V C : Type*} (G : SimpleGraph V)

/-- Actual edges going from the first shore to the second shore of the double cover. -/
abbrev Dart := {p : V × V // G.Adj p.1 p.2}

def reverse (e : Dart G) : Dart G := ⟨(e.val.2, e.val.1), e.property.symm⟩

@[simp] theorem reverse_reverse (e : Dart G) : reverse G (reverse G e) = e := rfl

def forget (e : Dart G) : G.edgeSet := ⟨s(e.val.1,e.val.2), G.mem_edgeSet.mpr e.property⟩

noncomputable def orient (e : G.edgeSet) : Dart G :=
  ⟨e.val.out, by
    apply G.mem_edgeSet.mp
    have he : s(e.val.out.1,e.val.out.2) = e.val := e.val.out_eq
    rw [he]
    exact e.property⟩

theorem forget_orient (e : G.edgeSet) : forget G (orient G e) = e := Subtype.ext e.val.out_eq

theorem forget_reverse (e : Dart G) : forget G (reverse G e) = forget G e :=
  Subtype.ext (Sym2.eq_swap ..)

private theorem orientations (e : Dart G) :
    orient G (forget G e) = e ∨ orient G (forget G e) = reverse G e := by
  let d := orient G (forget G e)
  have eq : s(d.val.1,d.val.2) = s(e.val.1,e.val.2) :=
    congrArg Subtype.val (forget_orient G (forget G e))
  rcases Sym2.eq_iff.mp eq with same | swapped
  · exact Or.inl (Subtype.ext (Prod.ext same.1 same.2))
  · exact Or.inr (Subtype.ext (Prod.ext swapped.1 swapped.2))

/-- Give each unordered edge the mean of its two lifted weights. -/
noncomputable def descend (w : Dart G → C → ℝ) (e : G.edgeSet) (c : C) : ℝ :=
  (w (orient G e) c + w (reverse G (orient G e)) c) / 2

theorem descend_forget (w : Dart G → C → ℝ) (d : Dart G) (c : C) :
    descend G w (forget G d) c = (w d c + w (reverse G d) c)/2 := by
  unfold descend
  rcases orientations G d with h | h
  · rw [h]
  · rw [h, reverse_reverse, add_comm]

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

def leftStar (v : V) : Finset (Dart G) := univ.filter (fun e => e.val.1 = v)
def rightStar (v : V) : Finset (Dart G) := univ.filter (fun e => e.val.2 = v)
def star (v : V) : Finset G.edgeSet := univ.filter (fun e => v ∈ e.val)

private theorem sum_forget (f : G.edgeSet → ℝ) (v : V) :
    (∑ e ∈ leftStar G v, f (forget G e)) = ∑ e ∈ star G v, f e := by
  classical
  apply sum_bij (fun e _ => forget G e)
  · intro e he
    have hf : e.val.1 = v := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _, hf ▸ Sym2.mem_mk_left _ _⟩
  · intro e he d hd eq
    have hfirst : e.val.1 = d.val.1 :=
      ((mem_filter.mp he).2 : e.val.1 = v).trans ((mem_filter.mp hd).2 : d.val.1 = v).symm
    have hes : s(e.val.1,e.val.2) = s(d.val.1,d.val.2) := congrArg Subtype.val eq
    rcases Sym2.eq_iff.mp hes with s | s
    · exact Subtype.ext (Prod.ext s.1 s.2)
    · exact Subtype.ext (Prod.ext hfirst (s.2.trans (hfirst.symm.trans s.1)))
  · intro e he
    let d := orient G e
    have hd : s(d.val.1,d.val.2) = e.val := congrArg Subtype.val (forget_orient G e)
    have mem : v ∈ s(d.val.1,d.val.2) := by rw [hd]; exact (mem_filter.mp he).2
    rcases Sym2.mem_iff.mp mem with h | h
    · exact ⟨d, mem_filter.mpr ⟨mem_univ _, h.symm⟩, forget_orient G e⟩
    · exact ⟨reverse G d, mem_filter.mpr ⟨mem_univ _, h.symm⟩,
        (forget_reverse G d).trans (forget_orient G e)⟩
  · intros
    rfl

private theorem sum_reverse (f : Dart G → ℝ) (v : V) :
    (∑ e ∈ leftStar G v, f (reverse G e)) = ∑ e ∈ rightStar G v, f e := by
  classical
  apply sum_bij (fun e _ => reverse G e)
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩
  · intro e he d hd eq
    simpa only [reverse_reverse] using congrArg (reverse G) eq
  · intro d hd
    exact ⟨reverse G d, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2⟩, reverse_reverse G d⟩
  · intros
    rfl

/-- The incident weight at an original vertex is the average of the two
incident weights at its copies. This includes unavailable colors. -/
theorem descend_incidence (w : Dart G → C → ℝ) (v : V) (c : C) :
    (∑ e ∈ star G v, descend G w e c) =
      ((∑ e ∈ leftStar G v, w e c) + ∑ e ∈ rightStar G v, w e c) / 2 := by
  rw [← sum_forget, ← sum_reverse]
  simp only [descend_forget, div_eq_mul_inv, ← sum_mul, sum_add_distrib]

variable [Fintype C] [DecidableEq C]

/-- The two endpoints of an unoriented edge have to allow the color. -/
noncomputable def allowed (P : V → Finset C) (e : G.edgeSet) : Finset C :=
  P (orient G e).val.1 ∩ P (orient G e).val.2

/-- From the two-shore fractional solution with duplicated palettes, obtain
the original fractional triangle weights, preserving the interval on every
allowed triangle and giving zero to forbidden triangles. -/
theorem fractional_weights (P : V → Finset C) (lo hi : ℝ) (w : Dart G → C → ℝ)
    (rows : ∀ e, ∑ c, w e c = 1)
    (legal : ∀ e c, c ∉ P e.val.1 ∩ P e.val.2 → w e c = 0)
    (left : ∀ v c, c ∈ P v → ∑ e ∈ leftStar G v, w e c = 1)
    (right : ∀ v c, c ∈ P v → ∑ e ∈ rightStar G v, w e c = 1)
    (bounded : ∀ e c, c ∈ P e.val.1 ∩ P e.val.2 → lo ≤ w e c ∧ w e c ≤ hi) :
    (∀ e, (∑ c, descend G w e c) = 1 ∧ ∀ c ∉ allowed G P e, descend G w e c = 0) ∧
      (∀ v c, c ∈ P v → ∑ e ∈ star G v, descend G w e c = 1) ∧
      (∀ e c, c ∈ allowed G P e → lo ≤ descend G w e c ∧ descend G w e c ≤ hi) := by
  constructor
  · intro e
    refine ⟨?_, ?_⟩
    · simp only [descend, div_eq_mul_inv, ← sum_mul, sum_add_distrib, rows]
      norm_num
    · intro c hc
      have h : c ∉ P (orient G e).val.1 ∩ P (orient G e).val.2 := hc
      have hr : c ∉ P (reverse G (orient G e)).val.1 ∩ P (reverse G (orient G e)).val.2 := by
        simpa only [reverse, inter_comm] using h
      simp [descend, legal _ _ h, legal _ _ hr]
  constructor
  · intro v c hc
    rw [descend_incidence, left v c hc, right v c hc]
    norm_num
  · intro e c hc
    have h : c ∈ P (orient G e).val.1 ∩ P (orient G e).val.2 := hc
    have hr : c ∈ P (reverse G (orient G e)).val.1 ∩ P (reverse G (orient G e)).val.2 := by
      simpa only [reverse, inter_comm] using h
    have h₁ := bounded _ _ h
    have h₂ := bounded _ _ hr
    unfold descend
    constructor <;> linarith

omit [Fintype C] [DecidableEq C] in
/-- The number required by the bipartite transport on the duplicated palettes
is exactly the native number of odd walks in the original graph. -/
theorem lifted_walk_count (k : ℕ) (u v : V) :
    (PaletteTransport.walks G.Adj k u v).card =
      (G.finsetWalkLength (2*k+1) u v).card := by
  classical
  let H := G.bipartiteDoubleCover
  have matchCount := PaletteTransport.native_walk_count H
    (fun _ _ => by simp [H, SimpleGraph.bipartiteDoubleCover])
    (fun _ _ => by simp [H, SimpleGraph.bipartiteDoubleCover]) k u v
  have native : (H.finsetWalkLength (2*k+1) (.inl u) (.inr v)).card =
      ((DoubleCover.cover G).finsetWalkLength (2*k+1) (u,false) (v,true)).card := by
    rw [← H.card_set_walk_length_eq, ← (DoubleCover.cover G).card_set_walk_length_eq]
    exact (Fintype.card_congr (DoubleCover.walksIso (DoubleCover.cover G) (DoubleCover.coverIso G)
      (u,false) (v,true) (2*k+1))).symm
  have sheet : DoubleCover.after (2*k+1) false = true := DoubleCover.after_odd k false
  have counts := congrArg (fun t =>
    ((DoubleCover.cover G).finsetWalkLength (2*k+1) (u,false) (v,t)).card) sheet
  exact matchCount.symm.trans (native.trans (counts.symm.trans
    (DoubleCover.walk_count G u v false (2*k+1))))

end Overfull.OrdinaryWeights
