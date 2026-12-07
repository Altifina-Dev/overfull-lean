import Overfull.V64BoundaryRemainder

/-! The slack of a record for a forbidden part that comes from `W` or from
an auxiliary vertex (TeX lines 2477–2485): "If `Z` comes from `W` or an
auxiliary vertex, a retained record specifies the numbers of its edges in
`B` and in `Z ∩ B` after augmentation." The contribution of a copy of `J*`
to the slack depends only on its category, so the slack of an augmented
matching is determined by its record. The kept submatching of a sample has
at most the slack of the sample, because the removed edges avoid `W` and
the auxiliary vertices. -/

namespace Overfull.V64

open Finset ContractCircuit Forbidden
open scoped Classical

theorem score_swap : ∀ s t m : Bool, score s t m = score t s m := by decide

theorem score_false_nonneg : ∀ s t : Bool, 0 ≤ score s t false := by decide

private theorem mem_image_of {α β : Type*} {d : DecidableEq β} {f : α → β} {s : Finset α}
    {b : β} : b ∈ s.image f ↔ ∃ a ∈ s, f a = b := mem_image

namespace BoundaryData

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {k : ℕ}
  {part : V → Option (Fin k)} {a : ℝ} {D : ℕ} (S : BoundaryData G part a D)
  (paths : List (Σ x y : G.CombinedLabel part a D, (Crossings.recordGraph S.T₀).Walk x y))

/-- The forbidden parts of the vertices of `W` and of the auxiliary
vertices. -/
def SpecialPort (p : Port (G.CombinedLabel part a D)
    (G.DetachedBoundaryVertex part a D ⊕ PairType paths × Bool)) : Prop :=
  (∃ w ∈ S.W, p.2 = Sum.inl w) ∨ ∃ tb : PairType paths × Bool, p.2 = Sum.inr tb

/-- The contribution of an edge of `Q` to the slack. -/
noncomputable def edgeScore (side : G.CombinedLabel part a D → Bool)
    (p : Port (G.CombinedLabel part a D)
      (G.DetachedBoundaryVertex part a D ⊕ PairType paths × Bool))
    (x : ↥S.crossing ⊕ PairType paths × Fin D) : ℤ :=
  score (side ((S.crossingGraph.augmentedQuotient S.final (pairOf paths) D).left x).1)
    (side ((S.crossingGraph.augmentedQuotient S.final (pairOf paths) D).right x).1)
    (portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p x)

/-- The contribution of an edge of a category to the slack, for a special
forbidden part. -/
noncomputable def catScore (side : G.CombinedLabel part a D → Bool)
    (p : Port (G.CombinedLabel part a D)
      (G.DetachedBoundaryVertex part a D ⊕ PairType paths × Bool)) :
    Crossings.Cat (G.DetachedBoundaryVertex part a D) (G.CombinedLabel part a D) → ℤ
  | .inl (w,j) => score (side (S.final w)) (side j) (decide ((S.final w,Sum.inl w) = p))
  | .inr s => Sym2.lift ⟨fun x y => score (side x) (side y) false,
      fun _ _ => score_swap _ _ _⟩ s

/-- The slack of an augmented record for a special forbidden part. -/
noncomputable def recordSlack (side : G.CombinedLabel part a D → Bool)
    (p : Port (G.CombinedLabel part a D)
      (G.DetachedBoundaryVertex part a D ⊕ PairType paths × Bool)) (n : Fin D)
    (T : Finset (Crossings.Cat (G.DetachedBoundaryVertex part a D)
      (G.CombinedLabel part a D))) : ℤ :=
  ∑ A ∈ T, S.catScore paths side p A +
    ∑ t : PairType paths, S.edgeScore paths side p (.inr (t,n))

variable {S} {paths} {side : G.CombinedLabel part a D → Bool}
  {p : Port (G.CombinedLabel part a D)
    (G.DetachedBoundaryVertex part a D ⊕ PairType paths × Bool)}

/-- A special part is not the part of a vertex of `J*` outside `W`. -/
theorem SpecialPort.ne (sp : S.SpecialPort paths p) {x : G.DetachedBoundaryVertex part a D}
    (hx : x ∉ S.W) (j : G.CombinedLabel part a D) : (j,Sum.inl x) ≠ p := by
  intro eq
  rcases sp with ⟨w,hw,pw⟩ | ⟨tb,pt⟩
  · rw [← eq] at pw
    have same : x = w := Sum.inl.inj pw
    rw [same] at hx
    exact hx hw
  · rw [← eq] at pt
    exact Sum.inl_ne_inr pt

/-- The auxiliary edges of one type contribute the same for every index. -/
theorem edgeScore_aux (t : PairType paths) (n n' : Fin D) :
    S.edgeScore paths side p (.inr (t,n)) = S.edgeScore paths side p (.inr (t,n')) := rfl

theorem recordSlack_index (n n' : Fin D)
    (T : Finset (Crossings.Cat (G.DetachedBoundaryVertex part a D)
      (G.CombinedLabel part a D))) :
    S.recordSlack paths side p n T = S.recordSlack paths side p n' T := rfl

/-- For a special forbidden part, the contribution of a copy of `J*` is that
of its category. -/
theorem edgeScore_real (sp : S.SpecialPort paths p) (f : ↥S.crossing)
    (cat : Crossings.Categorized (G.detachedBoundary part a D) S.final S.W f.val) :
    S.edgeScore paths side p (.inl f) =
      S.catScore paths side p
        (Crossings.category (G.detachedBoundary part a D) S.final S.W f.val) := by
  by_cases h1 : ((G.detachedBoundary part a D).ends f.val).1 ∈ S.W
  · have h2 : ((G.detachedBoundary part a D).ends f.val).2 ∉ S.W := fun h2 => cat.2 ⟨h1,h2⟩
    have m : portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p (.inl f) =
        decide ((S.final ((G.detachedBoundary part a D).ends f.val).1,
          (Sum.inl ((G.detachedBoundary part a D).ends f.val).1 :
            G.DetachedBoundaryVertex part a D ⊕ PairType paths × Bool)) = p) := by
      rw [Bool.eq_iff_iff,portMark_iff_through,decide_eq_true_iff]
      constructor
      · rintro (l | r)
        · exact l
        · exact (sp.ne h2 _ r).elim
      · exact Or.inl
    rw [Crossings.category_of_fst h1]
    change score _ _ (portMark _ p (Sum.inl f)) = score _ _ (decide _)
    rw [m]
    rfl
  · by_cases h2 : ((G.detachedBoundary part a D).ends f.val).2 ∈ S.W
    · have m : portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p
          (.inl f) =
          decide ((S.final ((G.detachedBoundary part a D).ends f.val).2,
            (Sum.inl ((G.detachedBoundary part a D).ends f.val).2 :
              G.DetachedBoundaryVertex part a D ⊕ PairType paths × Bool)) = p) := by
        rw [Bool.eq_iff_iff,portMark_iff_through,decide_eq_true_iff]
        constructor
        · rintro (l | r)
          · exact (sp.ne h1 _ l).elim
          · exact r
        · exact Or.inr
      rw [Crossings.category_of_snd h1 h2]
      change score _ _ (portMark _ p (Sum.inl f)) = score _ _ (decide _)
      rw [m]
      exact score_swap _ _ _
    · have m : portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p
          (.inl f) = false := by
        rw [Bool.eq_false_iff]
        intro t
        rcases (portMark_iff_through p (.inl f)).mp t with l | r
        · exact sp.ne h1 _ l
        · exact sp.ne h2 _ r
      rw [Crossings.category_of_avoid h1 h2]
      change score _ _ (portMark _ p (Sum.inl f)) = Sym2.lift _ s(_,_)
      rw [m,Sym2.lift_mk]
      rfl

/-- The slack of an augmented set: its crossing copies and one auxiliary
edge of each type. -/
theorem slack_augmented (X : Finset ↥(G.boundaryCopies part)) (n : Fin D) :
    slack (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D)
        (S.augmented paths X n).val side
        (portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p) =
      ∑ f ∈ univ.filter (fun f : ↥S.crossing => f.val ∈ X),
        S.edgeScore paths side p (.inl f) +
      ∑ t : PairType paths, S.edgeScore paths side p (.inr (t,n)) := by
  rw [slack_finset]
  change ∑ x ∈ S.augmented paths X n, S.edgeScore paths side p x = _
  have real : ∑ f : ↥S.crossing,
      (if (Sum.inl f : ↥S.crossing ⊕ PairType paths × Fin D) ∈ S.augmented paths X n
        then S.edgeScore paths side p (.inl f) else 0) =
      ∑ f ∈ univ.filter (fun f : ↥S.crossing => f.val ∈ X),
        S.edgeScore paths side p (.inl f) := by
    rw [sum_filter]
    refine sum_congr rfl fun f _ => ?_
    by_cases m : f.val ∈ X
    · rw [ite_eq_left m,ite_eq_left (inl_mem_augmented.mpr m)]
    · rw [ite_eq_right m,ite_eq_right fun x => m (inl_mem_augmented.mp x)]
  have aux : ∑ tn : PairType paths × Fin D,
      (if (Sum.inr tn : ↥S.crossing ⊕ PairType paths × Fin D) ∈ S.augmented paths X n
        then S.edgeScore paths side p (.inr tn) else 0) =
      ∑ t : PairType paths, S.edgeScore paths side p (.inr (t,n)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    have mem : (Sum.inr (t,n) : ↥S.crossing ⊕ PairType paths × Fin D) ∈
        S.augmented paths X n := inr_mem_augmented.mpr rfl
    rw [sum_eq_single n]
    · rw [ite_eq_left mem]
    · intro n' _ ne
      exact ite_eq_right fun x => ne (inr_mem_augmented.mp x)
    · intro no
      exact (no (mem_univ _)).elim
  rw [← Fintype.sum_ite_mem,Fintype.sum_sum_type,real,aux]

/-- For a special forbidden part, the copies of a set with distinct
categories contribute the slack of their categories. -/
theorem sum_real_eq_record (sp : S.SpecialPort paths p) (X : Finset ↥(G.boundaryCopies part))
    (cat : ∀ e ∈ X, Crossings.Categorized (G.detachedBoundary part a D) S.final S.W e)
    (inj : Set.InjOn (Crossings.category (G.detachedBoundary part a D) S.final S.W)
      (X : Set ↥(G.boundaryCopies part))) :
    ∑ f ∈ univ.filter (fun f : ↥S.crossing => f.val ∈ X), S.edgeScore paths side p (.inl f) =
      ∑ A ∈ Crossings.recordOf (G.detachedBoundary part a D) S.final S.W X,
        S.catScore paths side p A := by
  have image : Crossings.recordOf (G.detachedBoundary part a D) S.final S.W X =
      (univ.filter fun f : ↥S.crossing => f.val ∈ X).image
        (fun f => Crossings.category (G.detachedBoundary part a D) S.final S.W f.val) := by
    unfold Crossings.recordOf
    ext A
    rw [mem_image_of,mem_image_of]
    constructor
    · rintro ⟨e,he,eq⟩
      exact ⟨⟨e,mem_filter.mpr ⟨mem_univ _,(cat e he).1⟩⟩,mem_filter.mpr ⟨mem_univ _,he⟩,eq⟩
    · rintro ⟨f,hf,eq⟩
      exact ⟨f.val,(mem_filter.mp hf).2,eq⟩
  rw [image,sum_image]
  · exact sum_congr rfl fun f hf => edgeScore_real sp f (cat f.val (mem_filter.mp hf).2)
  · intro f hf f' hf' eq
    exact Subtype.ext (inj (mem_coe.mpr (mem_filter.mp (mem_coe.mp hf)).2)
      (mem_coe.mpr (mem_filter.mp (mem_coe.mp hf')).2) eq)

/-- The slack of an augmented set with distinct categories is the slack of
its record. -/
theorem slack_of_record (sp : S.SpecialPort paths p) (X : Finset ↥(G.boundaryCopies part))
    (cat : ∀ e ∈ X, Crossings.Categorized (G.detachedBoundary part a D) S.final S.W e)
    (inj : Set.InjOn (Crossings.category (G.detachedBoundary part a D) S.final S.W)
      (X : Set ↥(G.boundaryCopies part))) (n : Fin D) :
    slack (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D)
        (S.augmented paths X n).val side
        (portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p) =
      S.recordSlack paths side p n
        (Crossings.recordOf (G.detachedBoundary part a D) S.final S.W X) := by
  rw [slack_augmented,sum_real_eq_record sp X cat inj]
  rfl

/-- "`σ_T ≤ σ(M)` in the corresponding sampled matching because the edges of
every removed quotient circuit avoid `W` and the auxiliary vertices": the
kept submatching has at most the slack of the sample. -/
theorem slack_kept_le (sp : S.SpecialPort paths p) {N K : Finset ↥(G.boundaryCopies part)}
    (kept : Crossings.KeptOf (G.detachedBoundary part a D) S.final S.W N K) (n : Fin D) :
    slack (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D)
        (S.augmented paths K n).val side
        (portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p) ≤
      slack (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D)
        (S.augmented paths N n).val side
        (portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p) := by
  rw [slack_augmented,slack_augmented]
  apply Int.add_le_add_right
  apply sum_le_sum_of_subset_of_nonneg
  · intro f hf
    exact mem_filter.mpr ⟨mem_univ _,kept.sub (mem_filter.mp hf).2⟩
  · intro f hfN hfK
    have inN : f.val ∈ N := (mem_filter.mp hfN).2
    have notK : f.val ∉ K := fun x => hfK (mem_filter.mpr ⟨mem_univ _,x⟩)
    have cross : Crossings.Crossing (G.detachedBoundary part a D) S.final f.val :=
      (mem_filter.mp f.property).2
    have h1 : ((G.detachedBoundary part a D).ends f.val).1 ∉ S.W :=
      fun x => notK (kept.atW f.val inN cross (Or.inl x))
    have h2 : ((G.detachedBoundary part a D).ends f.val).2 ∉ S.W :=
      fun x => notK (kept.atW f.val inN cross (Or.inr x))
    have m : portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p
        (.inl f) = false := by
      rw [Bool.eq_false_iff]
      intro t
      rcases (portMark_iff_through p (.inl f)).mp t with l | r
      · exact sp.ne h1 _ l
      · exact sp.ne h2 _ r
    change 0 ≤ score _ _ (portMark _ p (Sum.inl f))
    rw [m]
    exact score_false_nonneg _ _

end BoundaryData

end Overfull.V64
