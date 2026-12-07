import Overfull.V64BoundaryRecordSlack

/-! The slack of the uncolored remainder for a forbidden part that comes
from `W` or from an auxiliary vertex (TeX lines 2477–2495):

`σ(H) = σ(Q) - ∑_T h_T σ_T ≥ σ(Q) - (1-θ)Δ ∑_T b_T σ_T ≥ θ σ(Q)`.

The records are those of the retained samples, `b_T` is the probability of
the record `T`, `h_T` is the number of colors taken for it, and `σ_T` is the
slack of the augmented record. -/

namespace Overfull.V64

open Finset ContractCircuit Forbidden
open scoped Classical

/-- The number of elements with a property does not depend on the way the
property is decided. -/
theorem card_filter_inst {α : Type*} (s : Finset α) (p : α → Prop) {d d' : DecidablePred p} :
    (@Finset.filter α p d s).card = (@Finset.filter α p d' s).card := by
  have same : d = d' := Subsingleton.elim _ _
  rw [same]

namespace BoundaryData

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {k : ℕ}
  {part : V → Option (Fin k)} {a : ℝ} {D : ℕ} {S : BoundaryData G part a D}
  {paths : List (Σ x y : G.CombinedLabel part a D, (Crossings.recordGraph S.T₀).Walk x y)}
  {r : ℕ}

theorem Valid.beta_le_one (h : S.Valid r) : S.β ≤ 1 := h.selection.beta_le_one h.sampled

theorem Valid.theta_pos (h : S.Valid r) : 0 < Crossings.thetaOf S.β :=
  Crossings.thetaMin_pos.trans_le h.selection.theta_ge

theorem Valid.theta_le (h : S.Valid r) : Crossings.thetaOf S.β ≤ 7 / 8 := by
  have le := h.beta_le_one
  unfold Crossings.thetaOf
  linarith

/-- The remainder keeps at least a `θ` fraction of the slack of every
special forbidden part. -/
theorem Valid.special_slack (h : S.Valid r) (hD : 0 < D)
    (distinct : ∀ P ∈ paths, P.1 ≠ P.2.1)
    (oddEnd : ∀ j, S.parity j = 1 → ∃! P, P ∈ paths ∧ (j = P.1 ∨ j = P.2.1))
    (ends : ∀ P ∈ paths, S.parity P.1 = 1 ∧ S.parity P.2.1 = 1)
    {p : Port (G.CombinedLabel part a D)
      (G.DetachedBoundaryVertex part a D ⊕ PairType paths × Bool)}
    (sp : S.SpecialPort paths p) (side : G.CombinedLabel part a D → Bool) :
    Crossings.thetaOf S.β *
        (slack (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) univ.val side
          (portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p) : ℝ) ≤
      (slack (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D)
        (S.remainder paths).val side
        (portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p) : ℝ) := by
  obtain ⟨n₀,_⟩ : ∃ n₀ : Fin D, n₀ = ⟨0,hD⟩ := ⟨_,rfl⟩
  obtain ⟨Rset,hR⟩ : ∃ Rset : Finset S.ι, Rset = Crossings.retained
      (G.detachedBoundary part a D) S.final S.W D r (Crossings.thetaOf S.β)
      (Crossings.deltaOf S.β) S.M := ⟨_,rfl⟩
  have kept : ∀ i ∈ Rset, Crossings.KeptOf (G.detachedBoundary part a D) S.final S.W
      (S.M i) (S.keep i) := by
    intro i hi
    rw [hR] at hi
    exact h.coloring.kept i hi
  have keptSlack : ∀ i ∈ Rset, ∀ n : Fin D,
      slack (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D)
        (S.augmented paths (S.keep i) n).val side
        (portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p) =
      S.recordSlack paths side p n₀
        (Crossings.recordOf (G.detachedBoundary part a D) S.final S.W (S.keep i)) :=
    fun i hi n => slack_of_record sp (S.keep i) (kept i hi).cat
      ((kept i hi).category_injOn (h.sampled.matching i)) n
  have matchingSlack : ∀ X : Finset ↥(G.boundaryCopies part),
      (G.detachedBoundary part a D).IsMatching X →
      (∀ j, Crossings.crossCount (G.detachedBoundary part a D) S.final X j % 2 = S.parity j) →
      ∀ n : Fin D, 0 ≤ slack (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D)
        (S.augmented paths X n).val side
        (portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p) :=
    fun X matching hX n => slack_nonneg_of_matching _ _
      (augmented_evenCuts distinct oddEnd ends X n hX) p (augmented_one matching n p) side
  obtain ⟨σT,hσ⟩ : ∃ σT : Finset (Crossings.Cat (G.DetachedBoundaryVertex part a D)
      (G.CombinedLabel part a D)) → ℝ, ∀ T, σT T =
      if (∃ i ∈ Rset, Crossings.recordOf (G.detachedBoundary part a D) S.final S.W
        (S.keep i) = T) then ((S.recordSlack paths side p n₀ T : ℤ) : ℝ) else 0 :=
    ⟨_,fun _ => rfl⟩
  have σocc : ∀ i ∈ Rset, ∀ n : Fin D,
      σT (Crossings.recordOf (G.detachedBoundary part a D) S.final S.W (S.keep i)) =
      ((slack (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D)
        (S.augmented paths (S.keep i) n).val side
        (portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p) : ℤ) : ℝ) := by
    intro i hi n
    rw [hσ,ite_eq_left ⟨i,hi,rfl⟩,keptSlack i hi n]
  have σnn : ∀ T, 0 ≤ σT T := by
    intro T
    by_cases occ : ∃ i ∈ Rset, Crossings.recordOf (G.detachedBoundary part a D) S.final S.W
        (S.keep i) = T
    · obtain ⟨i,hi,rfl⟩ := occ
      rw [σocc i hi n₀]
      exact_mod_cast matchingSlack (S.keep i)
        (fun _ _ _ he hf ie i2 =>
          h.sampled.matching i ((kept i hi).sub he) ((kept i hi).sub hf) ie i2)
        (fun j => ((kept i hi).parity j).trans (h.parities i j)) n₀
    · rw [hσ,ite_eq_right occ]
  have Dpos : (0 : ℝ) < D := by exact_mod_cast hD
  have θle : Crossings.thetaOf S.β ≤ 1 := h.theta_le.trans (by norm_num)
  apply remainder_slack_ge
    (fun T => Crossings.recordMass (G.detachedBoundary part a D) S.final S.W Rset S.keep S.p T)
    (fun T => ((univ.filter fun c : Fin D => S.recOf c = some T).card : ℝ)) σT θle Dpos σnn
  · intro T
    have cnt := h.coloring.count T
    rw [← hR] at cnt
    refine le_trans (le_of_eq ?_) (Crossings.colorCount_le h.theta_le D
      (fun T' => Crossings.recordMass_nonneg _ _ _ _ _ h.nonneg T') S.T₀ T)
    rw [← cnt]
    exact congrArg (fun n : ℕ => (n : ℝ)) (card_filter_inst _ _)
  · have split : slack (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) univ.val
        side (portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p) =
        slack (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D)
          (univ \ S.remainder paths).val side
          (portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p) +
        slack (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D)
          (S.remainder paths).val side
          (portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p) := by
      rw [slack_finset,slack_finset,slack_finset]
      exact (sum_sdiff (subset_univ _)).symm
    have classes : slack (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D)
        (univ \ S.remainder paths).val side
        (portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p) =
        ∑ c ∈ univ.filter (fun c : Fin D => S.recOf c ≠ none),
          slack (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D)
            (S.augmented paths (S.cls c) c).val side
            (portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p) := by
      rw [h.compl_remainder,slack_finset,
        sum_biUnion fun c _ c' _ ne => h.augmented_disjoint ne]
      rfl
    have each : ∀ c T, S.recOf c = some T →
        ((slack (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D)
          (S.augmented paths (S.cls c) c).val side
          (portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p) : ℤ) : ℝ) =
        σT T := by
      intro c T hT
      have real := h.coloring.system.realizes c T hT
      have occ := h.coloring.occurs c T hT
      rw [← hR] at occ
      rw [hσ,ite_eq_left occ,slack_of_record sp (S.cls c) real.cat real.inj c,real.image]
      rfl
    have group : (∑ c ∈ univ.filter (fun c : Fin D => S.recOf c ≠ none),
        ((slack (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D)
          (S.augmented paths (S.cls c) c).val side
          (portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p) : ℤ) : ℝ)) =
        ∑ T, ((univ.filter fun c : Fin D => S.recOf c = some T).card : ℝ) * σT T := by
      have cover : univ.filter (fun c : Fin D => S.recOf c ≠ none) =
          univ.biUnion fun T => univ.filter fun c : Fin D => S.recOf c = some T := by
        ext c
        rw [mem_filter,mem_biUnion]
        constructor
        · rintro ⟨_,ne⟩
          obtain ⟨T,hT⟩ := Option.ne_none_iff_exists'.mp ne
          exact ⟨T,mem_univ _,mem_filter.mpr ⟨mem_univ _,hT⟩⟩
        · rintro ⟨T,_,hc⟩
          refine ⟨mem_univ _,fun none => ?_⟩
          rw [(mem_filter.mp hc).2] at none
          exact Option.some_ne_none T none
      rw [cover,sum_biUnion]
      · refine sum_congr rfl fun T _ => ?_
        rw [sum_congr rfl fun c hc => each c T (mem_filter.mp hc).2,sum_const,nsmul_eq_mul]
      · intro T _ T' _ ne
        exact disjoint_left.mpr fun c h1 h2 =>
          ne (Option.some.inj (((mem_filter.mp h1).2).symm.trans (mem_filter.mp h2).2))
    have splitR := congrArg (fun z : ℤ => (z : ℝ)) split
    have classesR := congrArg (fun z : ℤ => (z : ℝ)) classes
    simp only [Int.cast_add,Int.cast_sum] at splitR classesR
    rw [classesR,group] at splitR
    linarith
  · have exp := expected_slack (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D)
      (fun i : S.ι × Fin D => S.augmented paths (S.M i.1) i.2) (fun i => S.p i.1 / (D : ℝ))
      (fun e => h.augmented_uniform hD e) side
      (portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p)
    rw [← exp]
    apply records_slack_le (fun i : S.ι × Fin D => S.p i.1 / (D : ℝ))
      (fun i => div_nonneg (h.nonneg i.1) Dpos.le)
      (fun i : S.ι × Fin D => if i.1 ∈ Rset then
        some (Crossings.recordOf (G.detachedBoundary part a D) S.final S.W (S.keep i.1))
        else none)
    · intro T
      unfold Crossings.recordMass Crossings.mass
      rw [← Fintype.sum_ite_mem,Fintype.sum_prod_type]
      refine sum_congr rfl fun s _ => ?_
      simp only [mem_filter]
      by_cases mem : s ∈ Rset ∧ Crossings.recordOf
          (G.detachedBoundary part a D) S.final S.W (S.keep s) = T
      · have inR := mem.1
        have eq := mem.2
        have all : ∀ n : Fin D, (if s ∈ Rset then
            some (Crossings.recordOf (G.detachedBoundary part a D) S.final S.W (S.keep s))
            else none) = some T := fun _ => by rw [ite_eq_left inR,eq]
        rw [ite_eq_left mem,sum_congr rfl fun n _ => ite_eq_left (all n)]
        have total : ∑ _y : Fin D, S.p s / (D : ℝ) = S.p s := by
          rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
          field_simp
        exact total.symm
      · have no : ∀ n : Fin D, ¬ (if s ∈ Rset then
            some (Crossings.recordOf (G.detachedBoundary part a D) S.final S.W (S.keep s))
            else none) = some T := by
          intro n eq
          by_cases inR : s ∈ Rset
          · rw [ite_eq_left inR] at eq
            exact mem ⟨inR,Option.some.inj eq⟩
          · rw [ite_eq_right inR] at eq
            exact Option.some_ne_none T eq.symm
        rw [ite_eq_right mem,sum_congr rfl fun n _ => ite_eq_right (no n),sum_const_zero]
    · intro i T eq
      by_cases inR : i.1 ∈ Rset
      · rw [ite_eq_left inR] at eq
        rw [← Option.some.inj eq,σocc i.1 inR i.2]
        exact Int.cast_le.mpr (slack_kept_le sp (kept i.1 inR) i.2)
      · rw [ite_eq_right inR] at eq
        exact (Option.some_ne_none T eq.symm).elim
    · intro i _
      exact_mod_cast matchingSlack (S.M i.1) (h.sampled.matching i.1) (h.parities i.1) i.2

end BoundaryData

end Overfull.V64
