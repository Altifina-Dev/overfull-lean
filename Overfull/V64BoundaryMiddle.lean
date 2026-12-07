import Overfull.V64SwitchCombinedLabelsDetached
import Overfull.V64CrossingsMiddle
import Overfull.V64CrossingsPairing

/-! The proof of Theorem 4.1 from its hypotheses to the partial coloring of
the crossing edges (TeX lines 2037–2429). Edmonds' theorem gives the
distribution on perfect matchings of `G`. Their restrictions to the boundary
graph are matchings of the detached graph `J*` in which every copy has
probability `1/Δ`. The components of `Q₀` are the combined labels, every
vertex of `J*` is assigned to one of them, and the estimates (4.3) hold.
The choice of the exceptional vertices and the coloring of the crossings
then apply to `J*`. The file records the choices made and their properties
for the completion of the boundary coloring. -/

namespace Overfull.V64

open Finset
open scoped Classical

private theorem mem_sdiff_of' {α : Type*} {d : DecidableEq α} {s t : Finset α} {x : α} :
    x ∈ s \ t ↔ x ∈ s ∧ x ∉ t := mem_sdiff

namespace Multigraph

variable {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E) {k : ℕ}
  (part : V → Option (Fin k)) (a : ℝ) (D : ℕ)

/-- The vertices of the detached graph `J*`. -/
abbrev DetachedBoundaryVertex : Type := V ⊕ ↥((G.boundaryGraph part).largeCopies part a D)

/-- The combined labels: the connected components of `Q₀`. -/
abbrev CombinedLabel : Type :=
  ((G.detachedBoundary part a D).switchGraph
    (G.detachedBoundaryLabel part a D) a D).ConnectedComponent

noncomputable instance : Fintype (G.CombinedLabel part a D) :=
  Fintype.ofSurjective
    ((G.detachedBoundary part a D).switchGraph
      (G.detachedBoundaryLabel part a D) a D).connectedComponentMk
    (fun c => Quot.exists_rep c)

/-- There are at most `k` combined labels. -/
theorem card_combinedLabel_le : Fintype.card (G.CombinedLabel part a D) ≤ k := by
  have h := Fintype.card_le_of_surjective
    ((G.detachedBoundary part a D).switchGraph
      (G.detachedBoundaryLabel part a D) a D).connectedComponentMk
    (fun c => Quot.exists_rep c)
  rw [Fintype.card_fin] at h
  exact h

omit [Fintype V] in
/-- At most `r` copies of `J*` join two of its vertices: copies with the
same ends in `J*` have the same ends in `G`. -/
theorem detachedBoundary_multiplicityLE {r : ℕ} (mult : G.MultiplicityLE r) :
    (G.detachedBoundary part a D).MultiplicityLE r := by
  intro x y
  refine le_trans ?_ (mult (G.boundaryRecipient part a D x) (G.boundaryRecipient part a D y))
  unfold Multigraph.multiplicity Multigraph.parallelEdges
  apply card_le_card_of_injOn (fun e : ↥(G.boundaryCopies part) => e.val)
  · intro e he
    have joins := (mem_filter.mp (mem_coe.mp he)).2
    have ends := G.detachedBoundary_recipient_ends part a D e
    apply mem_coe.mpr
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases joins with h | h
    · left
      rw [h] at ends
      exact Prod.ext ends.1.symm ends.2.symm
    · right
      rw [h] at ends
      exact Prod.ext ends.1.symm ends.2.symm
  · intro e _ f _ eq
    exact Subtype.ext eq

omit [Fintype V] in
/-- Every vertex of `J*` has degree at most `Δ`. -/
theorem detachedBoundary_degree_le_regular {D : ℕ} (hD : 0 < D) (reg : G.Regular D)
    (w : G.DetachedBoundaryVertex part a D) : (G.detachedBoundary part a D).degree w ≤ D := by
  rcases w with v | q
  · exact ((G.detachedBoundary_degree_old_le part a D v).trans
      (G.boundaryGraph_degree_le part v)).trans (reg v).le
  · rw [G.detachedBoundary_degree_private part a D q]
    exact hD

section Assigned

variable (main : G.DetachedBoundaryVertex part a D → Fin k)

/-- A vertex of `J*` outside `U` is assigned to the combined label of its
original recipient. -/
theorem assigned_recipient {w : G.DetachedBoundaryVertex part a D}
    (hw : G.detachedBoundaryLabel part a D w ≠ none) :
    (G.detachedBoundary part a D).assigned (G.detachedBoundaryLabel part a D) a D main w =
      (G.detachedBoundary part a D).assigned (G.detachedBoundaryLabel part a D) a D main
        (Sum.inl (G.boundaryRecipient part a D w)) := by
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp hw
  have h2 : G.detachedBoundaryLabel part a D
      (Sum.inl (G.boundaryRecipient part a D w)) = some i := hi
  rw [(G.detachedBoundary part a D).assigned_of_label (G.detachedBoundaryLabel part a D) a D
      main hi,
    (G.detachedBoundary part a D).assigned_of_label (G.detachedBoundaryLabel part a D) a D
      main h2]

/-- After a move of vertices of `U`, every vertex of `J*` has the label of
its original recipient: "its other end stayed in place". -/
theorem moved_recipient (ℬ : Finset (G.DetachedBoundaryVertex part a D × G.CombinedLabel part a D))
    (named : ∀ z ∈ ℬ, G.detachedBoundaryLabel part a D z.1 = none)
    (w : G.DetachedBoundaryVertex part a D) :
    Crossings.moved ((G.detachedBoundary part a D).assigned
        (G.detachedBoundaryLabel part a D) a D main) ℬ w =
      Crossings.moved ((G.detachedBoundary part a D).assigned
        (G.detachedBoundaryLabel part a D) a D main) ℬ
          (Sum.inl (G.boundaryRecipient part a D w)) := by
  by_cases hw : G.detachedBoundaryLabel part a D w = none
  · obtain ⟨u,rfl,_⟩ := ((G.boundaryGraph part).detachedLabel_eq_none part a D).mp hw
    rfl
  · have free (x : G.DetachedBoundaryVertex part a D)
        (hx : G.detachedBoundaryLabel part a D x ≠ none) :
        ∀ j, (x,j) ∉ ℬ := fun j mem => hx (named _ mem)
    rw [Crossings.moved_of_not (free w hw),
      Crossings.moved_of_not (free (Sum.inl (G.boundaryRecipient part a D w)) hw),
      G.assigned_recipient part a D main hw]

/-- "Detachment preserves the label incidences, and each removed internal
edge takes away two. Thus the crossing restriction of every sampled matching
has parity `p_j` at `j`" (TeX lines 2279–2282), for the assignment obtained
by moving vertices of `U`. -/
theorem boundary_crossCount
    (ℬ : Finset (G.DetachedBoundaryVertex part a D × G.CombinedLabel part a D))
    (named : ∀ z ∈ ℬ, G.detachedBoundaryLabel part a D z.1 = none)
    {N : Finset E} (hN : G.IsPerfectMatching N) (j : G.CombinedLabel part a D) :
    Crossings.crossCount (G.detachedBoundary part a D)
        (Crossings.moved ((G.detachedBoundary part a D).assigned
          (G.detachedBoundaryLabel part a D) a D main) ℬ)
        (G.restrictToBoundary part N) j % 2 =
      Crossings.labelParity (fun v : V =>
        Crossings.moved ((G.detachedBoundary part a D).assigned
          (G.detachedBoundaryLabel part a D) a D main) ℬ (Sum.inl v)) j := by
  apply Crossings.crossCount_sample (G.detachedBoundary part a D) _ G
    (fun v : V => Crossings.moved ((G.detachedBoundary part a D).assigned
      (G.detachedBoundaryLabel part a D) a D main) ℬ (Sum.inl v))
    (fun e : ↥(G.boundaryCopies part) => e.val) Subtype.val_injective ?_ ?_ hN
    (fun e => G.mem_restrictToBoundary part)
  · intro e
    left
    have ends := G.detachedBoundary_recipient_ends part a D e
    constructor
    · rw [G.moved_recipient part a D main ℬ named ((G.detachedBoundary part a D).ends e).1,
        ends.1]
    · rw [G.moved_recipient part a D main ℬ named ((G.detachedBoundary part a D).ends e).2,
        ends.2]
  · intro e₀ ne
    by_contra no
    have internal : ∃ i, part (G.ends e₀).1 = some i ∧ part (G.ends e₀).2 = some i := by
      by_contra not
      exact no ⟨⟨e₀,(G.mem_boundaryCopies part).mpr not⟩,rfl⟩
    obtain ⟨i,h1,h2⟩ := internal
    have free (v : V) (hv : part v = some i) : ∀ c, ((Sum.inl v : G.DetachedBoundaryVertex part a D),c) ∉ ℬ :=
      fun c mem => by
        have none := named _ mem
        have some : G.detachedBoundaryLabel part a D (Sum.inl v) = some i := hv
        rw [some] at none
        exact Option.some_ne_none _ none
    have label (v : V) (hv : part v = some i) :
        Crossings.moved ((G.detachedBoundary part a D).assigned
          (G.detachedBoundaryLabel part a D) a D main) ℬ (Sum.inl v) =
        (G.detachedBoundary part a D).combinedLabel (G.detachedBoundaryLabel part a D) a D i := by
      rw [Crossings.moved_of_not (free v hv)]
      exact (G.detachedBoundary part a D).assigned_of_label (G.detachedBoundaryLabel part a D)
        a D main (v := Sum.inl v) hv
    exact ne ((label _ h1).trans (label _ h2).symm)

end Assigned

end Multigraph

/-- The choices made in the proof of Theorem 4.1 up to the partial coloring
of the crossing edges: the sampled perfect matchings `N` of `G` with their
probabilities, a label `i(u)` of largest link at each vertex, the list `ℬ`
of required pairs, the kept submatchings, the record `T₀`, and the partial
coloring with its records. -/
structure BoundaryData {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E) {k : ℕ}
    (part : V → Option (Fin k)) (a : ℝ) (D : ℕ) where
  ι : Type
  finite : Fintype ι
  N : ι → Finset E
  p : ι → ℝ
  main : G.DetachedBoundaryVertex part a D → Fin k
  ℬ : Finset (G.DetachedBoundaryVertex part a D × G.CombinedLabel part a D)
  keep : ι → Finset ↥(G.boundaryCopies part)
  T₀ : Finset (Crossings.Cat (G.DetachedBoundaryVertex part a D) (G.CombinedLabel part a D))
  recOf : Fin D →
    Option (Finset (Crossings.Cat (G.DetachedBoundaryVertex part a D) (G.CombinedLabel part a D)))
  cls : Fin D → Finset ↥(G.boundaryCopies part)

attribute [instance] BoundaryData.finite

namespace BoundaryData

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {k : ℕ}
  {part : V → Option (Fin k)} {a : ℝ} {D : ℕ} (S : BoundaryData G part a D)

/-- The sampled matchings of `J*`: the restrictions of the perfect matchings
of `G` to the boundary graph. -/
noncomputable def M (s : S.ι) : Finset ↥(G.boundaryCopies part) :=
  G.restrictToBoundary part (S.N s)

/-- The initial assignment of the vertices of `J*` to combined labels. -/
noncomputable def assign : G.DetachedBoundaryVertex part a D → G.CombinedLabel part a D :=
  (G.detachedBoundary part a D).assigned (G.detachedBoundaryLabel part a D) a D S.main

/-- The set `U₁`. -/
noncomputable def heavy : Finset (G.DetachedBoundaryVertex part a D) :=
  (G.detachedBoundary part a D).heavyVertices (G.detachedBoundaryLabel part a D) a D S.main

/-- The probability `β` of the samples containing the required pairs. -/
noncomputable def β : ℝ :=
  Crossings.stageBeta (G.detachedBoundary part a D) S.assign S.heavy S.M S.p S.ℬ

/-- The set `W` of exceptional vertices. -/
noncomputable def W : Finset (G.DetachedBoundaryVertex part a D) :=
  Crossings.stageW (G.detachedBoundary part a D) S.assign S.heavy D S.M S.p S.ℬ

/-- The final assignment, after the move of the named vertices. -/
noncomputable def final : G.DetachedBoundaryVertex part a D → G.CombinedLabel part a D :=
  Crossings.moved S.assign S.ℬ

/-- The parity `p_j` of the number of vertices of `G` assigned to `j`. -/
noncomputable def parity (j : G.CombinedLabel part a D) : ℕ :=
  Crossings.labelParity (fun v : V => S.final (Sum.inl v)) j

/-- The properties of the choices. -/
structure Valid (r : ℕ) : Prop where
  perfect : ∀ s, G.IsPerfectMatching (S.N s)
  nonneg : ∀ s, 0 ≤ S.p s
  total : ∑ s, S.p s = 1
  prob : ∀ e, ∑ s, (if e ∈ S.N s then S.p s else 0) = 1 / (D : ℝ)
  maximal : ∀ u j,
    (G.detachedBoundary part a D).linkWeight (G.detachedBoundaryLabel part a D) D u j ≤
      (G.detachedBoundary part a D).linkWeight (G.detachedBoundaryLabel part a D) D u
        (S.main u)
  sampled : Crossings.Sampled (G.detachedBoundary part a D) D S.M S.p
  selection : Crossings.Selection (G.detachedBoundary part a D) S.assign S.heavy D S.M S.p S.ℬ
  clear : 49 / 100 * S.β ≤
    Crossings.mass S.p (Crossings.clearSamples (G.detachedBoundary part a D) S.final S.W S.M)
  finalDegree : ∀ v ∉ S.W,
    (Crossings.crossingDegree (G.detachedBoundary part a D) S.final v : ℝ) ≤
      Crossings.deltaOf S.β * D
  parities : ∀ s j,
    Crossings.crossCount (G.detachedBoundary part a D) S.final (S.M s) j % 2 = S.parity j
  coloring : Crossings.CrossingColoring (G.detachedBoundary part a D) S.final S.W D S.β a S.M
    S.p S.parity
    (Crossings.retained (G.detachedBoundary part a D) S.final S.W D r
      (Crossings.thetaOf S.β) (Crossings.deltaOf S.β) S.M)
    S.keep S.T₀ S.recOf S.cls

end BoundaryData

/-- The proof of Theorem 4.1 up to the partial coloring of the crossing
edges (TeX lines 2037–2429). -/
theorem exists_boundaryData (edmonds : EdmondsMatchingPolytopeTheorem) {V E : Type}
    [Fintype V] [Fintype E] (G : Multigraph V E) {k : ℕ} (part : V → Option (Fin k))
    {a : ℝ} {D r : ℕ} (rpos : 0 < r) (ratio : Crossings.ratioMin * r ≤ D)
    (reg : G.Regular D) (mult : G.MultiplicityLE r)
    (cuts : ∀ S : Finset V, Odd S.card → D ≤ (G.boundaryEdges S).card)
    (k1 : 1 ≤ k) (k5 : k ≤ 5) (apos : 0 < a) (amax : a ≤ Crossings.aMax) (half : a ≤ 1/2)
    (one : 1 ≤ a * D)
    (smallU : (r : ℝ) * (univ.filter fun v => part v = none).card ≤ a * D)
    (lowJ : ∀ v, part v ≠ none → ((G.boundaryGraph part).degree v : ℝ) ≤ a * D) :
    ∃ S : BoundaryData G part a D, S.Valid r := by
  have Dpos : 0 < D := (Nat.mul_pos Crossings.ratioMin_pos rpos).trans_le ratio
  obtain ⟨ι,inst,N,p,perfect,nonneg,total,prob⟩ :=
    matching_distribution edmonds G Dpos reg cuts
  obtain ⟨main,maximal⟩ := (G.detachedBoundary part a D).exists_main
    (G.detachedBoundaryLabel part a D) D k1
  have hS : Crossings.Sampled (G.detachedBoundary part a D) D
      (fun s => G.restrictToBoundary part (N s)) p :=
    ⟨Dpos,fun s => (G.detachedBoundary_matching part a (perfect s)).1,nonneg,total,fun e => by
      rw [← prob e.val]
      apply sum_congr rfl
      intro s _
      by_cases mem : e.val ∈ N s
      · rw [ite_eq_left mem,ite_eq_left ((G.mem_restrictToBoundary part).mpr mem)]
      · rw [ite_eq_right mem,
          ite_eq_right (fun h => mem ((G.mem_restrictToBoundary part).mp h))]⟩
  have est := G.detachedBoundary_crossing_estimates part reg mult apos half k1 k5 Dpos smallU
    main (fun w _ j => maximal w j)
  have named : ∀ ℬ : Finset (G.DetachedBoundaryVertex part a D × G.CombinedLabel part a D),
      (∀ z ∈ ℬ, z.1 ∈ (G.detachedBoundary part a D).heavyVertices
        (G.detachedBoundaryLabel part a D) a D main) →
      ∀ z ∈ ℬ, G.detachedBoundaryLabel part a D z.1 = none :=
    fun ℬ h z hz => (((G.detachedBoundary part a D).mem_heavyVertices
      (G.detachedBoundaryLabel part a D) a D main).mp (h z hz)).1
  have hpar : ∀ ℬ : Finset (G.DetachedBoundaryVertex part a D × G.CombinedLabel part a D),
      (∀ z ∈ ℬ, z.1 ∈ (G.detachedBoundary part a D).heavyVertices
        (G.detachedBoundaryLabel part a D) a D main) →
      ∀ s j, Crossings.crossCount (G.detachedBoundary part a D)
          (Crossings.moved ((G.detachedBoundary part a D).assigned
            (G.detachedBoundaryLabel part a D) a D main) ℬ)
          (G.restrictToBoundary part (N s)) j % 2 =
        Crossings.labelParity (fun v : V =>
          Crossings.moved ((G.detachedBoundary part a D).assigned
            (G.detachedBoundaryLabel part a D) a D main) ℬ (Sum.inl v)) j :=
    fun ℬ h s j => G.boundary_crossCount part a D main ℬ (named ℬ h) (perfect s) j
  obtain ⟨ℬ,sel,clear,final,keep,T₀,recOf,cls,col⟩ := Crossings.middle_part hS
    (G.detachedBoundary_multiplicityLE part a D mult) rpos ratio
    ((G.detachedBoundary part a D).assigned (G.detachedBoundaryLabel part a D) a D main)
    ((G.card_combinedLabel_le part a D).trans k5)
    (univ.filter fun w => G.detachedBoundaryLabel part a D w = none)
    ((G.detachedBoundary part a D).heavyVertices (G.detachedBoundaryLabel part a D) a D main)
    apos.le amax est.2.1
    (fun u hu => est.2.2 u (mem_filter.mp (mem_sdiff_of'.mp hu).1).2 (mem_sdiff_of'.mp hu).2)
    (fun v hv => (Nat.cast_le.mpr (Crossings.crossingDegree_le_degree _ _ v)).trans
      (G.detachedBoundary_degree_le part a one lowJ
        (fun none => hv (mem_filter.mpr ⟨mem_univ _,none⟩))))
    (fun v => G.detachedBoundary_degree_le_regular part a Dpos reg v)
    (fun ℬ j => Crossings.labelParity (fun v : V =>
      Crossings.moved ((G.detachedBoundary part a D).assigned
        (G.detachedBoundaryLabel part a D) a D main) ℬ (Sum.inl v)) j)
    hpar
  have sel' := sel
  exact ⟨⟨ι,inst,N,p,main,ℬ,keep,T₀,recOf,cls⟩,
    ⟨perfect,nonneg,total,prob,maximal,hS,sel,clear,final,
      fun s j => hpar ℬ (fun z hz => (sel'.named hz).1) s j,col⟩⟩

end Overfull.V64
