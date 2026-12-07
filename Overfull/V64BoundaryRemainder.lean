import Overfull.V64BoundaryAugmented
import Mathlib.Tactic.FieldSimp

/-! The uncolored remainder `H` of the augmented quotient `Q` in the proof
of Theorem 4.1 (TeX lines 2443–2475). A realized color has its crossing
copies and one auxiliary edge of each type; the remaining edges form `H`.
Every sampled matching is augmented by one auxiliary edge of each type; the
auxiliary edges of a sample have a common index, which is uniform, so every
edge of `Q` has inclusion probability `1/Δ`. The augmented matchings have
nonnegative slack, hence `Q` is admissible; and `H` is Eulerian, because `Q`
and the augmented realized classes are. -/

namespace Overfull.V64

open Finset ContractCircuit Forbidden
open scoped Classical

namespace BoundaryData

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {k : ℕ}
  {part : V → Option (Fin k)} {a : ℝ} {D : ℕ} (S : BoundaryData G part a D)
  (paths : List (Σ x y : G.CombinedLabel part a D, (Crossings.recordGraph S.T₀).Walk x y))

/-- The uncolored remainder `H`: the crossing copies in no color class, and
the auxiliary edges whose index is a blank color. -/
noncomputable def remainder : Finset (↥S.crossing ⊕ PairType paths × Fin D) :=
  univ.filter fun x => Sum.elim (fun f : ↥S.crossing => ∀ c, f.val ∉ S.cls c)
    (fun tn : PairType paths × Fin D => S.recOf tn.2 = none) x

variable {S} {paths} {r : ℕ}

theorem inl_mem_remainder {f : ↥S.crossing} :
    (Sum.inl f) ∈ S.remainder paths ↔ ∀ c, f.val ∉ S.cls c := by
  unfold remainder
  rw [mem_filter]
  exact and_iff_right (mem_univ _)

theorem inr_mem_remainder {tn : PairType paths × Fin D} :
    (Sum.inr tn) ∈ S.remainder paths ↔ S.recOf tn.2 = none := by
  unfold remainder
  rw [mem_filter]
  exact and_iff_right (mem_univ _)

/-- The edges outside `H` are the augmented classes of the realized colors. -/
theorem Valid.compl_remainder (h : S.Valid r) :
    univ \ S.remainder paths =
      (univ.filter fun c : Fin D => S.recOf c ≠ none).biUnion
        fun c => S.augmented paths (S.cls c) c := by
  ext x
  rw [mem_sdiff,mem_biUnion]
  rcases x with f | tn
  · rw [inl_mem_remainder]
    constructor
    · rintro ⟨_,not⟩
      obtain ⟨c,hc⟩ := not_forall.mp not
      have mem : f.val ∈ S.cls c := not_not.mp hc
      refine ⟨c,mem_filter.mpr ⟨mem_univ _,fun blank => ?_⟩,inl_mem_augmented.mpr mem⟩
      rw [h.coloring.system.blank c blank] at mem
      exact notMem_empty _ mem
    · rintro ⟨c,_,mem⟩
      exact ⟨mem_univ _,fun all => all c (inl_mem_augmented.mp mem)⟩
  · rw [inr_mem_remainder]
    constructor
    · rintro ⟨_,not⟩
      exact ⟨tn.2,mem_filter.mpr ⟨mem_univ _,not⟩,inr_mem_augmented.mpr rfl⟩
    · rintro ⟨c,hc,mem⟩
      have same : tn.2 = c := inr_mem_augmented.mp mem
      rw [same]
      exact ⟨mem_univ _,(mem_filter.mp hc).2⟩

/-- The augmented classes of different colors are disjoint. -/
theorem Valid.augmented_disjoint (h : S.Valid r) {c c' : Fin D} (ne : c ≠ c') :
    Disjoint (S.augmented paths (S.cls c) c) (S.augmented paths (S.cls c') c') := by
  rw [disjoint_left]
  rintro (f | tn) h1 h2
  · exact disjoint_left.mp (h.coloring.system.disjoint c c' ne) (inl_mem_augmented.mp h1)
      (inl_mem_augmented.mp h2)
  · exact ne ((inr_mem_augmented.mp h1).symm.trans (inr_mem_augmented.mp h2))

/-- `H` is Eulerian (TeX lines 2473–2475): "`Q` is Eulerian, and so is `H`
after removing the augmented realized classes." -/
theorem Valid.remainder_evenCuts (h : S.Valid r) (reg : G.Regular D)
    (distinct : ∀ P ∈ paths, P.1 ≠ P.2.1)
    (oddEnd : ∀ j, S.parity j = 1 → ∃! P, P ∈ paths ∧ (j = P.1 ∨ j = P.2.1))
    (ends : ∀ P ∈ paths, S.parity P.1 = 1 ∧ S.parity P.2.1 = 1) :
    EvenCuts (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D)
      (S.remainder paths).val := by
  apply evenCuts_remainder _ _ (h.quotient_evenCuts reg distinct oddEnd ends)
  intro side
  rw [h.compl_remainder,slack_finset,
    sum_biUnion fun c _ c' _ ne => h.augmented_disjoint ne]
  apply Finset.sum_induction _ (fun x : ℤ => Even x) (fun _ _ ha hb => ha.add hb) Even.zero
  intro c hc
  obtain ⟨T,hT⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp hc).2
  have even := augmented_evenCuts distinct oddEnd ends (S.cls c) c
    (fun j => h.coloring.parity c T hT j) side
  rw [slack_finset] at even
  exact even

/-- Every edge of `Q` lies in an augmented sampled matching with probability
`1/Δ` (TeX lines 2463–2464). -/
theorem Valid.augmented_uniform (h : S.Valid r) (hD : 0 < D)
    (e : ↥S.crossing ⊕ PairType paths × Fin D) :
    ∑ i : S.ι × Fin D,
      (if e ∈ S.augmented paths (S.M i.1) i.2 then S.p i.1 / (D : ℝ) else 0) =
        1 / (D : ℝ) := by
  have Dne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [Fintype.sum_prod_type]
  rcases e with f | ⟨t,n₀⟩
  · refine (sum_congr rfl fun s _ => ?_).trans (h.sampled.edge f.val)
    by_cases mem : f.val ∈ S.M s
    · rw [ite_eq_left mem,
        sum_congr rfl fun n _ => ite_eq_left (inl_mem_augmented.mpr mem)]
      have total : ∑ _y : Fin D, S.p s / (D : ℝ) = S.p s := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        field_simp
      exact total
    · rw [ite_eq_right mem,
        sum_congr rfl fun n _ => ite_eq_right (fun x => mem (inl_mem_augmented.mp x)),
        sum_const_zero]
  · have inner (s : S.ι) : ∑ n : Fin D,
        (if Sum.inr (t,n₀) ∈ S.augmented paths (S.M s) n then S.p s / (D : ℝ) else 0) =
        S.p s / D := by
      have mem : Sum.inr (t,n₀) ∈ S.augmented paths (S.M s) n₀ := inr_mem_augmented.mpr rfl
      rw [sum_eq_single n₀]
      · rw [ite_eq_left mem]
      · intro n _ ne
        exact ite_eq_right fun x => ne (inr_mem_augmented.mp x).symm
      · intro no
        exact (no (mem_univ _)).elim
    rw [sum_congr rfl fun s _ => inner s]
    simp only [div_eq_mul_inv]
    rw [← sum_mul,h.total]

/-- A real edge through a port: the port is a vertex of `J*` at which the
copy ends. -/
theorem through_real {p : Port (G.CombinedLabel part a D)
    (G.DetachedBoundaryVertex part a D ⊕ PairType paths × Bool)} {f : ↥S.crossing}
    (m : Through (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p (.inl f)) :
    ∃ x, p.2 = Sum.inl x ∧ (G.detachedBoundary part a D).Incident x f.val := by
  rcases m with h | h
  · exact ⟨(S.crossingGraph.ends f).1,(congrArg Prod.snd h).symm,Or.inl rfl⟩
  · exact ⟨(S.crossingGraph.ends f).2,(congrArg Prod.snd h).symm,Or.inr rfl⟩

/-- An auxiliary edge through a port: the port is one of its two auxiliary
vertices. -/
theorem through_aux {p : Port (G.CombinedLabel part a D)
    (G.DetachedBoundaryVertex part a D ⊕ PairType paths × Bool)} {t : PairType paths}
    {n : Fin D}
    (m : Through (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p
      (.inr (t,n))) :
    ∃ b, p.2 = Sum.inr (t,b) := by
  rcases m with h | h
  · exact ⟨false,(congrArg Prod.snd h).symm⟩
  · exact ⟨true,(congrArg Prod.snd h).symm⟩

theorem portMark_iff_through (p : Port (G.CombinedLabel part a D)
    (G.DetachedBoundaryVertex part a D ⊕ PairType paths × Bool))
    (e : ↥S.crossing ⊕ PairType paths × Fin D) :
    portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p e = true ↔
      Through (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p e := by
  simp [portMark,Through]

/-- An augmented matching has at most one edge in each forbidden part. -/
theorem augmented_one {X : Finset ↥(G.boundaryCopies part)}
    (matching : (G.detachedBoundary part a D).IsMatching X) (n : Fin D)
    (p : Port (G.CombinedLabel part a D)
      (G.DetachedBoundaryVertex part a D ⊕ PairType paths × Bool)) :
    ∀ e ∈ S.augmented paths X n, ∀ e' ∈ S.augmented paths X n,
      portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p e = true →
      portMark (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) p e' = true →
      e = e' := by
  intro e he e' he' m m'
  rw [portMark_iff_through] at m m'
  rcases e with f | ⟨t,i⟩ <;> rcases e' with f' | ⟨t',i'⟩
  · obtain ⟨x,px,inc⟩ := through_real m
    obtain ⟨x',px',inc'⟩ := through_real m'
    have same : x = x' := Sum.inl.inj (px.symm.trans px')
    rw [← same] at inc'
    exact congrArg Sum.inl (Subtype.ext (matching (inl_mem_augmented.mp he)
      (inl_mem_augmented.mp he') inc inc'))
  · obtain ⟨x,px,_⟩ := through_real m
    obtain ⟨b,pb⟩ := through_aux m'
    exact (Sum.inl_ne_inr (px.symm.trans pb)).elim
  · obtain ⟨b,pb⟩ := through_aux m
    obtain ⟨x,px,_⟩ := through_real m'
    exact (Sum.inr_ne_inl (pb.symm.trans px)).elim
  · obtain ⟨b,pb⟩ := through_aux m
    obtain ⟨b',pb'⟩ := through_aux m'
    have tt : t = t' := (Prod.mk.inj (Sum.inr.inj (pb.symm.trans pb'))).1
    have ii : i = i' :=
      (inr_mem_augmented.mp he).trans (inr_mem_augmented.mp he').symm
    rw [tt,ii]

/-- The augmented quotient `Q` is admissible: every augmented sampled
matching has nonnegative slack, and the expected slack is `σ(Q)/Δ`. -/
theorem Valid.quotient_admissible (h : S.Valid r) (hD : 0 < D)
    (distinct : ∀ P ∈ paths, P.1 ≠ P.2.1)
    (oddEnd : ∀ j, S.parity j = 1 → ∃! P, P ∈ paths ∧ (j = P.1 ∨ j = P.2.1))
    (ends : ∀ P ∈ paths, S.parity P.1 = 1 ∧ S.parity P.2.1 = 1) :
    Admissible (S.crossingGraph.augmentedQuotient S.final (pairOf paths) D) univ.val :=
  admissible_of_matchings _ (fun i : S.ι × Fin D => S.augmented paths (S.M i.1) i.2)
    (fun i => S.p i.1 / (D : ℝ)) (by exact_mod_cast hD)
    (fun i => div_nonneg (h.nonneg i.1) (Nat.cast_nonneg D))
    (fun e => h.augmented_uniform hD e)
    (fun i side p => slack_nonneg_of_matching _ _
      (augmented_evenCuts distinct oddEnd ends (S.M i.1) i.2 (h.parities i.1)) p
      (augmented_one (h.sampled.matching i.1) i.2 p) side)

end BoundaryData

end Overfull.V64
