import Overfull.GraphPacking
import Overfull.ReserveSizes
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Weighted packing of allowed triangles with the hypotheses of v69, Lemma 5.5.
Fractional edge coverage forces quadratic density as soon as the graph has an edge. -/

namespace Overfull.V69.Palette
open Finset SimpleGraph Overfull.TriangleRemoval
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem third_vertex {x y : V} (e : G.edgeSet) (xy : e.val = s(x,y))
    {t : Finset G.edgeSet} (tri : GraphTriangle G t) (inside : e ∈ t) :
    ∃ z, G.Adj x z ∧ t.image Subtype.val = {s(x,y),s(y,z),s(z,x)} := by
  obtain ⟨a,b,c,_,_,_,eq⟩ := tri
  change t.image Subtype.val = {s(a,b),s(b,c),s(c,a)} at eq
  have E := mem_image_of_mem Subtype.val inside
  rw [eq,xy] at E
  have adj {v w : V} (mem : s(v,w) ∈ t.image Subtype.val) : G.Adj v w := by
    obtain ⟨f,_,hf⟩ := mem_image.mp mem
    exact G.mem_edgeSet.mp (hf ▸ f.property)
  simp only [mem_insert,mem_singleton,Sym2.eq_iff] at E
  rcases E with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) |
    (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  all_goals
    first | refine ⟨c,?_,?_⟩ | refine ⟨a,?_,?_⟩ | refine ⟨b,?_,?_⟩
  all_goals first
    | apply adj; rw [eq]; simp [Sym2.eq_swap]
    | rw [eq] <;> ext f <;> simp only [mem_insert,mem_singleton] <;> grind [Sym2.eq_swap]

/-- Every nonisolated vertex has at least `m/λ` neighbors. Distinct allowed
triangles through an edge have distinct third vertices. -/
private theorem local_density (F : Finset (Finset G.edgeSet)) (w : Finset G.edgeSet → ℝ)
    {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (tri : ∀ t ∈ F, GraphTriangle G t) (weights : ∀ t ∈ F, w t ≤ lam/m)
    (one : ∀ e : G.edgeSet, ∑ t ∈ F, (if e ∈ t then w t else 0) = 1)
    {x y : V} (edge : G.Adj x y) : (m:ℝ)/lam ≤ G.degree x := by
  let e : G.edgeSet := ⟨s(x,y),G.mem_edgeSet.mpr edge⟩
  let A := F.filter (fun t => e ∈ t)
  have pick (t : A) := third_vertex G e rfl (tri t (mem_filter.mp t.property).1)
    (mem_filter.mp t.property).2
  let z (t : A) : G.neighborSet x := ⟨(pick t).choose,(pick t).choose_spec.1⟩
  have inj : Function.Injective z := by
    intro a b eq
    apply Subtype.ext
    apply image_injective Subtype.val_injective
    rw [(pick a).choose_spec.2,(pick b).choose_spec.2]
    rw [show (pick a).choose = (pick b).choose from congrArg Subtype.val eq]
  have count : (A.card : ℝ) ≤ G.degree x := by
    exact_mod_cast (show A.card ≤ G.degree x by
      simpa only [Fintype.card_coe,G.card_neighborSet_eq_degree] using Fintype.card_le_of_injective z inj)
  have upper : (1:ℝ) ≤ A.card * (lam/m) := by
    rw [← one e,← sum_filter]
    simpa [A] using sum_le_sum (s := A) (fun t ht => weights t (mem_filter.mp ht).1)
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have h := (le_div_iff₀ mp).mp (show (1:ℝ) ≤ A.card*lam/m by simpa [mul_div_assoc] using upper)
  exact (div_le_iff₀ hlam).mpr ((by linarith : (m:ℝ) ≤ A.card*lam).trans
    (mul_le_mul_of_nonneg_right count hlam.le))

/-- The order bound, allowed triangles, individual upper weights and exact edge
marginals are the only hypotheses. The number of uncovered edges at any vertex
is at most `ζ*m`. -/
theorem greedy (lam μ ζ : ℝ) (hlam : 0 < lam) (hμ : 0 < μ) (hζ : 0 < ζ) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (F : Finset (Finset G.edgeSet)) (w : Finset G.edgeSet → ℝ),
      (Fintype.card V : ℝ) ≤ μ*m →
      (∀ t ∈ F, GraphTriangle G t) → (∀ t ∈ F, 0 ≤ w t ∧ w t ≤ lam/m) →
      (∀ e : G.edgeSet, ∑ t ∈ F, (if e ∈ t then w t else 0) = 1) →
      ∃ P ⊆ F, (P : Set (Finset G.edgeSet)).PairwiseDisjoint id ∧
        ∀ v, ((starEdges G v \ P.biUnion id).card : ℝ) ≤ ζ*m := by
  let a := 1/(2*lam^2)
  obtain ⟨κ,hκ,m₁,hm₁,pack⟩ := weighted_graph_packing a lam μ (by dsimp [a]; positivity) hlam.le hμ
  obtain ⟨m₂,_,small⟩ := Reserve.eventually_small_power hκ (show 0 < ζ/(3*μ) by positivity)
  refine ⟨max m₁ m₂,hm₁.trans_le (le_max_left _ _),?_⟩
  intro m hm V _ _ G _ F w order tri weights one
  have m₁le := (le_max_left m₁ m₂).trans hm
  have mp : 0 < m := hm₁.trans_le m₁le
  have mr : (0:ℝ) < m := by exact_mod_cast mp
  by_cases empty : G.edgeFinset = ∅
  · refine ⟨∅,empty_subset _,by simp,fun v => ?_⟩
    have noedges (e : G.edgeSet) : False := by
      have h := G.mem_edgeFinset.mpr e.property
      rw [empty] at h
      exact notMem_empty _ h
    have star : starEdges G v = ∅ := eq_empty_iff_forall_notMem.mpr (fun e _ => noedges e)
    simp [star, mul_nonneg hζ.le mr.le]
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr empty
  induction e using Sym2.inductionOn with
  | _ x y =>
    have edge : G.Adj x y := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
    have localBound {u v : V} (edge' : G.Adj u v) :=
      local_density G F w mp hlam tri (fun t ht => (weights t ht).2) one edge'
    have dx := localBound edge
    have sumDeg : (G.degree x : ℝ) * (m/lam) ≤ 2*(G.edgeFinset.card:ℝ) := by
      calc
        _ = ∑ _v ∈ G.neighborFinset x, (m:ℝ)/lam := by simp
        _ ≤ ∑ v ∈ G.neighborFinset x, (G.degree v:ℝ) := sum_le_sum
          (fun v hv => localBound ((G.mem_neighborFinset x v).mp hv).symm)
        _ ≤ ∑ v, (G.degree v:ℝ) := sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
        _ = _ := by exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have density : a*(m:ℝ)^2 ≤ G.edgeFinset.card := by
      have H := (mul_le_mul_of_nonneg_right dx (by positivity : 0 ≤ (m:ℝ)/lam)).trans sumDeg
      dsimp [a]
      field_simp [hlam.ne'] at H ⊢
      nlinarith
    obtain ⟨P,avail,apart,leave⟩ := pack m m₁le V G F w order density tri weights one
    refine ⟨P,avail,apart,fun v => (leave v).trans ?_⟩
    have tiny := (le_div_iff₀ (by positivity : 0 < 3*μ)).mp (small m ((le_max_right _ _).trans hm))
    rw [sub_eq_add_neg,Real.rpow_add mr,Real.rpow_one]
    nlinarith only [mul_le_mul_of_nonneg_right tiny mr.le]

end Overfull.V69.Palette
