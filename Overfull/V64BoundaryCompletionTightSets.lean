import Overfull.V64BoundaryCompletionQuotient
import Overfull.V64BoundaryCompletionMatchingCuts

/-! The tight-set alternative in the completion of the proof of Theorem 4.1
(TeX lines 2522–2574). If the uncolored remainder `H` of the augmented
quotient `Q` has no compatible circuit decomposition, Lemma 4.3 gives five
labels, each with a half-degree forbidden part. The text shows that this part
persists in `Q`, that it is not an auxiliary vertex, that no label is odd and
no labels were merged, and it reads off the even sets `T_i` and the vertices
`v_i`. The final computation is `Multigraph.fiveShore_of_half_cuts`. -/

namespace Overfull.V64

open Finset ContractCircuit Forbidden
open scoped Classical

section Augmented

variable {W F L Ty : Type*} (K : Multigraph W F) (lab : W → L) (pair : Ty → L × L) (D : ℕ)

/-- The full augmented quotient `Q` (TeX lines 2449–2452): the quotient of
`J⁺` on the labels, with the vertices of `J⁺` as forbidden parts. -/
abbrev Multigraph.augmentedQuotient : System L (W ⊕ Ty × Bool) (F ⊕ Ty × Fin D) :=
  (K.augment Ty D).quotientSystem (augmentLabel lab pair)

theorem meets_inl (j : L) (f : F) : Meets (K.augmentedQuotient lab pair D) j (.inl f) ↔
    lab (K.ends f).1 = j ∨ lab (K.ends f).2 = j := Iff.rfl

theorem meets_inr (j : L) (t : Ty) (n : Fin D) :
    Meets (K.augmentedQuotient lab pair D) j (.inr (t,n)) ↔
      (pair t).1 = j ∨ (pair t).2 = j := Iff.rfl

theorem through_inl (j : L) (x : W) (f : F) :
    Through (K.augmentedQuotient lab pair D) (j,.inl x) (.inl f) ↔
      lab x = j ∧ K.Incident x f := by
  constructor
  · rintro (h | h)
    · have hx : (K.ends f).1 = x := Sum.inl.inj (congrArg Prod.snd h)
      have hj : lab (K.ends f).1 = j := congrArg Prod.fst h
      rw [hx] at hj
      exact ⟨hj,Or.inl hx.symm⟩
    · have hx : (K.ends f).2 = x := Sum.inl.inj (congrArg Prod.snd h)
      have hj : lab (K.ends f).2 = j := congrArg Prod.fst h
      rw [hx] at hj
      exact ⟨hj,Or.inr hx.symm⟩
  · rintro ⟨hj,hx | hx⟩
    · left
      show (lab (K.ends f).1,(Sum.inl (K.ends f).1 : W ⊕ Ty × Bool)) = (j,Sum.inl x)
      rw [← hx,hj]
    · right
      show (lab (K.ends f).2,(Sum.inl (K.ends f).2 : W ⊕ Ty × Bool)) = (j,Sum.inl x)
      rw [← hx,hj]

theorem not_through_inl_inr (j : L) (x : W) (a : Ty × Fin D) :
    ¬ Through (K.augmentedQuotient lab pair D) (j,.inl x) (.inr a) := by
  rintro (h | h)
  · exact Sum.inr_ne_inl (congrArg Prod.snd h)
  · exact Sum.inr_ne_inl (congrArg Prod.snd h)

end Augmented

section Cuts

variable {V E W F L : Type*} [Fintype E] (G : Multigraph V E) (assign : V → L)
  (K : Multigraph W F) (lab : W → L) (ρ : W → V) (edge : F → E)

/-- The edge cut of the set of a label in `G` has the same edges as the
singleton edge cut of the label in the quotient (TeX lines 2551–2554): "Their
edge cuts in `G` have the same edges as the corresponding singleton edge cuts
in `Q`, since the set-aside edges were internal and detachment preserved the
recipient labels." -/
theorem crossing_card (labEq : ∀ w, lab w = assign (ρ w)) (edgeInj : Function.Injective edge)
    (joins : ∀ f, G.Joins (ρ (K.ends f).1) (ρ (K.ends f).2) (edge f))
    (crossing : ∀ f, lab (K.ends f).1 ≠ lab (K.ends f).2)
    (allCrossing : ∀ e, assign (G.ends e).1 ≠ assign (G.ends e).2 → ∃ f, edge f = e)
    (j : L) (T : Finset V) (hT : ∀ v, v ∈ T ↔ assign v = j) (A : Finset F)
    (hA : ∀ f, f ∈ A ↔ (lab (K.ends f).1 = j ∨ lab (K.ends f).2 = j)) :
    A.card = (G.boundaryEdges T).card := by
  apply card_bij (fun f _ => edge f)
  · intro f hf
    refine mem_filter.mpr ⟨mem_univ _,(G.crosses_of_joins (joins f) T).mpr ?_⟩
    rw [hT,hT,← labEq,← labEq]
    exact ⟨(hA f).mp hf,fun both => crossing f (both.1.trans both.2.symm)⟩
  · intro f _ f' _ h
    exact edgeInj h
  · intro e he
    have cross := (G.crosses_iff_ends T e).mp (mem_filter.mp he).2
    rw [hT,hT] at cross
    have differ : assign (G.ends e).1 ≠ assign (G.ends e).2 := fun same =>
      cross.2 (cross.1.elim (fun h => ⟨h,same.symm.trans h⟩) (fun h => ⟨same.trans h,h⟩))
    obtain ⟨f,rfl⟩ := allCrossing e differ
    refine ⟨f,(hA f).mpr ?_,rfl⟩
    have ends := (G.crosses_of_joins (joins f) T).mp (mem_filter.mp he).2
    rw [hT,hT,← labEq,← labEq] at ends
    exact ends.1

/-- The edges at a vertex `x` of the crossing subgraph of `J*` are edges of
the cut of its label set at the original vertex `ρ x`: "The half-degree
forbidden part traces back to an original vertex `v_i ∈ T_i`, which therefore
meets at least half the edges of `B_i`" (TeX lines 2554–2556). -/
theorem port_card_le (labEq : ∀ w, lab w = assign (ρ w)) (edgeInj : Function.Injective edge)
    (joins : ∀ f, G.Joins (ρ (K.ends f).1) (ρ (K.ends f).2) (edge f))
    (crossing : ∀ f, lab (K.ends f).1 ≠ lab (K.ends f).2)
    (j : L) (T : Finset V) (hT : ∀ v, v ∈ T ↔ assign v = j) (x : W) (labx : lab x = j)
    (B : Finset F) (hB : ∀ f ∈ B, K.Incident x f) :
    B.card ≤ ((G.boundaryEdges T).filter (G.Incident (ρ x))).card := by
  apply card_le_card_of_injOn (fun f => edge f)
  · intro f hf
    have inc := hB f hf
    have ends := G.incident_of_joins (joins f)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      (G.crosses_of_joins (joins f) T).mpr ?_⟩,?_⟩
    · rw [hT,hT,← labEq,← labEq]
      refine ⟨?_,fun both => crossing f (both.1.trans both.2.symm)⟩
      rcases inc with h | h
      · left
        rw [← h]
        exact labx
      · right
        rw [← h]
        exact labx
    · rcases inc with h | h
      · rw [h]
        exact ends.1
      · rw [h]
        exact ends.2.1
  · intro f _ f' _ h
    exact edgeInj h

end Cuts

section Alternative

variable {V E W F L Ty : Type*} [Fintype V] [Fintype E] [Fintype F] [Fintype L] [Fintype Ty]

/-- **The tight-set alternative** (TeX lines 2522–2574).

The data describe what the earlier parts of the proof provide. `G` is
`Δ`-regular with the partition `part`, and `M`, `pr` is the distribution on
perfect matchings in which every edge has probability `1/Δ`. The combined
labels form the type `L`, with `comb i` the combined label of the original
label `i`, and `assign` is the final assignment of the vertices of `G`. The
multigraph `K` is the crossing subgraph of `J*`: its edges are, through
`edge`, the edges of `G` whose ends have different assigned labels, and `ρ`
sends a vertex of `J*` to its original recipient, so that its label is
`assign (ρ w)`. The pairs of `ℳ` are indexed by `Ty`; their ends are the
labels to which an odd number of vertices of `G` is assigned, each once. `R`
is the edge set of the uncolored remainder `H` of the augmented quotient `Q`.

The hypotheses `even`, `adm` and `tight` are the results of TeX lines
2473–2520 (`H` is Eulerian and admissible, and zero slack in `H` implies zero
slack in `Q`), and `five` is the consequence of Lemma 4.3 for `H`.

If `H` has no compatible circuit decomposition, then `k = 5`, and there are
sets `T i` and vertices `w i` with the properties required by
`Multigraph.fiveShore_of_half_cuts`: the sets `T i` partition the vertices,
they are even, `T i \ U = V_i`, and `w i ∈ T i` meets at least half of the
edge cut of `T i`. -/
theorem tight_alternative (G : Multigraph V E) {D k : ℕ} (hD : 0 < D) (reg : G.Regular D)
    (part : V → Option (Fin k)) (hk : k ≤ 5)
    {ι : Type*} [Fintype ι] (M : ι → Finset E) (pr : ι → ℝ)
    (perfect : ∀ i, G.IsPerfectMatching (M i)) (nonneg : ∀ i, 0 ≤ pr i) (total : ∑ i, pr i = 1)
    (uniform : ∀ e, ∑ i, (if e ∈ M i then pr i else 0) = 1 / (D : ℝ))
    (comb : Fin k → L) (surj : Function.Surjective comb) (assign : V → L)
    (cores : ∀ v i, part v = some i → assign v = comb i)
    (K : Multigraph W F) (ρ : W → V) (lab : W → L) (labEq : ∀ w, lab w = assign (ρ w))
    (edge : F → E) (edgeInj : Function.Injective edge)
    (joins : ∀ f, G.Joins (ρ (K.ends f).1) (ρ (K.ends f).2) (edge f))
    (crossing : ∀ f, lab (K.ends f).1 ≠ lab (K.ends f).2)
    (allCrossing : ∀ e, assign (G.ends e).1 ≠ assign (G.ends e).2 → ∃ f, edge f = e)
    (pair : Ty → L × L)
    (auxInj : Function.Injective fun a : Ty × Bool => augmentLabel lab pair (.inr a))
    (auxOdd : ∀ j, (∃ a : Ty × Bool, augmentLabel lab pair (.inr a) = j) ↔
      Odd (univ.filter fun v => assign v = j).card)
    (R : Finset (F ⊕ Ty × Fin D))
    (even : EvenCuts (K.augmentedQuotient lab pair D) R.val)
    (adm : Admissible (K.augmentedQuotient lab pair D) R.val)
    (tight : ∀ (side : L → Bool) (p : Port L (W ⊕ Ty × Bool)),
      slack (K.augmentedQuotient lab pair D) R.val side
        (portMark (K.augmentedQuotient lab pair D) p) = 0 →
      slack (K.augmentedQuotient lab pair D) univ.val side
        (portMark (K.augmentedQuotient lab pair D) p) = 0)
    (noDec : ¬ HasDecomposition (K.augmentedQuotient lab pair D) R.val)
    (five : FiveLabelAlternative (K.augmentedQuotient lab pair D) R.val univ) :
    k = 5 ∧ ∃ (T : Fin k → Finset V) (w : Fin k → V),
      (∀ v, ∃! i, v ∈ T i) ∧ (∀ i, Even (T i).card) ∧
      (∀ i v, (v ∈ T i ∧ part v ≠ none) ↔ part v = some i) ∧ (∀ i, w i ∈ T i) ∧
      ∀ i, (G.boundaryEdges (T i)).card ≤
        2 * ((G.boundaryEdges (T i)).filter (G.Incident (w i))).card := by
  have cardL : Fintype.card L ≤ 5 := by
    have le := Fintype.card_le_of_surjective comb surj
    rw [Fintype.card_fin] at le
    exact le.trans hk
  have loopQ : ∀ e : F ⊕ Ty × Fin D, ((K.augmentedQuotient lab pair D).left e).1 ≠
      ((K.augmentedQuotient lab pair D).right e).1 := by
    rintro (f | ⟨t,n⟩)
    · exact crossing f
    · intro h
      have eq : ((t,false) : Ty × Bool) = (t,true) := auxInj h
      exact Bool.false_ne_true (congrArg Prod.snd eq)
  obtain ⟨cardFive,parts⟩ := five (by rw [card_univ]; exact cardL)
    (fun e _ => ⟨mem_univ _,mem_univ _⟩) (fun e _ => loopQ e) even adm noDec
  rw [card_univ] at cardFive
  -- the half-degree part of every label persists in `Q`
  have inQ (v : L) : ∃ p : W ⊕ Ty × Bool,
      2 * (univ.filter (Through (K.augmentedQuotient lab pair D) (v,p))).card =
        (univ.filter (Meets (K.augmentedQuotient lab pair D) v)).card ∧
      (∃ a b, a ≠ b ∧
        Reaches (K.augmentedQuotient lab pair D) univ.val v (fun q => q = p) a ∧
        Reaches (K.augmentedQuotient lab pair D) univ.val v (fun q => q = p) b) ∧
      ∃ a b, a ≠ b ∧
        Reaches (K.augmentedQuotient lab pair D) univ.val v (fun q => q ≠ p) a ∧
        Reaches (K.augmentedQuotient lab pair D) univ.val v (fun q => q ≠ p) b := by
    obtain ⟨p,half,through,around⟩ := parts v (mem_univ v)
    refine ⟨p,?_,?_,?_⟩
    · have slackH := singleton_slack (K.augmentedQuotient lab pair D) R.val
        (fun e _ => loopQ e) v p
      have zeroH : slack (K.augmentedQuotient lab pair D) R.val (atLabel v)
          (portMark (K.augmentedQuotient lab pair D) (v,p)) = 0 := by
        rw [slackH]
        omega
      have zeroQ := tight (atLabel v) (v,p) zeroH
      rw [singleton_slack (K.augmentedQuotient lab pair D) univ.val (fun e _ => loopQ e) v p]
        at zeroQ
      have nat : 2 * (univ.val.filter (Through (K.augmentedQuotient lab pair D) (v,p))).card =
          (univ.val.filter (Meets (K.augmentedQuotient lab pair D) v)).card := by omega
      exact nat
    · obtain ⟨a,b,ab,ha,hb⟩ := through
      exact ⟨a,b,ab,ha.mono fun e _ => mem_univ_val e,hb.mono fun e _ => mem_univ_val e⟩
    · obtain ⟨a,b,ab,ha,hb⟩ := around
      exact ⟨a,b,ab,ha.mono fun e _ => mem_univ_val e,hb.mono fun e _ => mem_univ_val e⟩
  -- an auxiliary vertex has neighbors assigned to only one label
  have notAux (v : L) (t₀ : Ty) (b₀ : Bool) : ¬ ∃ y z, y ≠ z ∧
      Reaches (K.augmentedQuotient lab pair D) univ.val v (fun q => q = .inr (t₀,b₀)) y ∧
      Reaches (K.augmentedQuotient lab pair D) univ.val v (fun q => q = .inr (t₀,b₀)) z := by
    have only (y : L) (h : Reaches (K.augmentedQuotient lab pair D) univ.val v
        (fun q => q = .inr (t₀,b₀)) y) : y = augmentLabel lab pair (.inr (t₀,!b₀)) := by
      obtain ⟨e,_,ends⟩ := h
      rcases e with f | ⟨t,n⟩
      · rcases ends with ⟨_,sel,_⟩ | ⟨_,sel,_⟩
        · exact absurd sel Sum.inl_ne_inr
        · exact absurd sel Sum.inl_ne_inr
      · rcases ends with ⟨_,sel,other⟩ | ⟨_,sel,other⟩
        · have eq : ((t,false) : Ty × Bool) = (t₀,b₀) := Sum.inr.inj sel
          have ht : t = t₀ := (Prod.mk.inj eq).1
          have hb : false = b₀ := (Prod.mk.inj eq).2
          subst ht
          subst hb
          exact other.symm
        · have eq : ((t,true) : Ty × Bool) = (t₀,b₀) := Sum.inr.inj sel
          have ht : t = t₀ := (Prod.mk.inj eq).1
          have hb : true = b₀ := (Prod.mk.inj eq).2
          subst ht
          subst hb
          exact other.symm
    rintro ⟨y,z,yz,hy,hz⟩
    exact yz ((only y hy).trans (only z hz).symm)
  -- so the half-degree part is a vertex of `J*`, with the label in question
  have vertexPart (v : L) : ∃ x : W, lab x = v ∧
      2 * (univ.filter fun f : F => K.Incident x f).card =
        (univ.filter (Meets (K.augmentedQuotient lab pair D) v)).card ∧
      ∃ a b, a ≠ b ∧
        Reaches (K.augmentedQuotient lab pair D) univ.val v (fun q => q ≠ .inl x) a ∧
        Reaches (K.augmentedQuotient lab pair D) univ.val v (fun q => q ≠ .inl x) b := by
    obtain ⟨p,half,through,around⟩ := inQ v
    rcases p with x | ⟨t₀,b₀⟩
    · have labx : lab x = v := by
        obtain ⟨a,_,_,ha,_⟩ := through
        obtain ⟨e,_,ends⟩ := ha
        rcases e with f | ⟨t,n⟩
        · rcases ends with ⟨atV,sel,_⟩ | ⟨atV,sel,_⟩
          · have hx : (K.ends f).1 = x := Sum.inl.inj sel
            rw [← hx]
            exact atV
          · have hx : (K.ends f).2 = x := Sum.inl.inj sel
            rw [← hx]
            exact atV
        · rcases ends with ⟨_,sel,_⟩ | ⟨_,sel,_⟩
          · exact absurd sel Sum.inr_ne_inl
          · exact absurd sel Sum.inr_ne_inl
      refine ⟨x,labx,?_,around⟩
      have noAux : (univ.filter fun a : Ty × Fin D =>
          Through (K.augmentedQuotient lab pair D) (v,.inl x) (.inr a)).card = 0 := by
        rw [card_eq_zero,filter_eq_empty_iff]
        intro a _
        exact not_through_inl_inr K lab pair D v x a
      have same : (univ.filter fun f : F =>
          Through (K.augmentedQuotient lab pair D) (v,.inl x) (.inl f)) =
          univ.filter fun f : F => K.Incident x f := by
        ext f
        simp only [mem_filter,mem_univ,true_and]
        rw [through_inl]
        exact ⟨fun h => h.2,fun h => ⟨labx,h⟩⟩
      rw [← half,card_filter_sumType,noAux,same,Nat.add_zero]
    · exact absurd through (notAux v t₀ b₀)
  -- no label is odd
  have noOdd (j : L) : ¬ Odd (univ.filter fun v => assign v = j).card := by
    intro odd
    obtain ⟨⟨t₀,b₀⟩,ha₀⟩ := (auxOdd j).mpr odd
    obtain ⟨x,labx,half,c₁,c₂,ne,r₁,r₂⟩ := vertexPart j
    have cutCard := crossing_card G assign K lab ρ edge labEq edgeInj joins crossing allCrossing j
      (univ.filter fun v => assign v = j) (fun v => by simp)
      (univ.filter fun f : F => Meets (K.augmentedQuotient lab pair D) j (.inl f))
      (fun f => by simp [meets_inl])
    have large := G.cut_ge_of_matching_distribution hD M pr perfect nonneg total uniform
      (univ.filter fun v => assign v = j) odd
    have port := port_card_le G assign K lab ρ edge labEq edgeInj joins crossing j
      (univ.filter fun v => assign v = j) (fun v => by simp) x labx
      (univ.filter fun f : F => K.Incident x f) (fun f hf => (mem_filter.mp hf).2)
    have deg : (univ.filter fun f : F => K.Incident x f).card ≤ D := by
      refine port.trans ((card_le_card ?_).trans_eq (reg (ρ x)))
      intro e he
      exact G.mem_incidentEdges.mpr (mem_filter.mp he).2
    have auxCard : (univ.filter fun a : Ty × Fin D =>
        Meets (K.augmentedQuotient lab pair D) j (.inr a)).card = D := by
      have eq : (univ.filter fun a : Ty × Fin D =>
          Meets (K.augmentedQuotient lab pair D) j (.inr a)) =
          (univ : Finset (Fin D)).map ⟨fun n => (t₀,n),fun n n' h => (Prod.mk.inj h).2⟩ := by
        ext ⟨t,n⟩
        simp only [mem_filter,mem_univ,true_and,mem_map]
        rw [meets_inr]
        constructor
        · rintro (h | h)
          · have e : ((t,false) : Ty × Bool) = (t₀,b₀) := auxInj (h.trans ha₀.symm)
            exact ⟨n,by rw [(Prod.mk.inj e).1]; rfl⟩
          · have e : ((t,true) : Ty × Bool) = (t₀,b₀) := auxInj (h.trans ha₀.symm)
            exact ⟨n,by rw [(Prod.mk.inj e).1]; rfl⟩
        · rintro ⟨n',h⟩
          have tn : t₀ = t := (Prod.mk.inj h).1
          rw [← tn]
          cases b₀
          · exact Or.inl ha₀
          · exact Or.inr ha₀
      rw [eq,card_map,card_univ,Fintype.card_fin]
    have split := card_filter_sumType (Meets (K.augmentedQuotient lab pair D) j)
    rw [split,auxCard,cutCard] at half
    have portEq : (univ.filter fun f : F => K.Incident x f).card =
        (univ.filter fun f : F => Meets (K.augmentedQuotient lab pair D) j (.inl f)).card := by
      rw [cutCard]
      omega
    have subset : (univ.filter fun f : F => K.Incident x f) ⊆
        univ.filter fun f : F => Meets (K.augmentedQuotient lab pair D) j (.inl f) := by
      intro f hf
      refine mem_filter.mpr ⟨mem_univ f,(meets_inl K lab pair D j f).mpr ?_⟩
      rcases (mem_filter.mp hf).2 with h | h
      · left
        rw [← h]
        exact labx
      · right
        rw [← h]
        exact labx
    have allThrough := eq_of_subset_of_card_le subset (le_of_eq portEq.symm)
    -- the complement of the part consists of the auxiliary type
    have only (y : L) (h : Reaches (K.augmentedQuotient lab pair D) univ.val j
        (fun q => q ≠ .inl x) y) : y = augmentLabel lab pair (.inr (t₀,!b₀)) := by
      obtain ⟨e,_,ends⟩ := h
      rcases e with f | ⟨t,n⟩
      · exfalso
        have fA : f ∈ univ.filter fun f : F =>
            Meets (K.augmentedQuotient lab pair D) j (.inl f) :=
          mem_filter.mpr ⟨mem_univ f,ends.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩
        rw [← allThrough] at fA
        have inc : K.Incident x f := (mem_filter.mp fA).2
        rcases ends with ⟨atV,sel,_⟩ | ⟨atV,sel,_⟩
        · rcases inc with h | h
          · exact sel (congrArg Sum.inl h.symm)
          · have other : lab (K.ends f).2 = j := by
              rw [← h]
              exact labx
            exact crossing f (atV.trans other.symm)
        · rcases inc with h | h
          · have other : lab (K.ends f).1 = j := by
              rw [← h]
              exact labx
            exact crossing f (other.trans atV.symm)
          · exact sel (congrArg Sum.inl h.symm)
      · rcases ends with ⟨atV,_,other⟩ | ⟨atV,_,other⟩
        · have eq : ((t,false) : Ty × Bool) = (t₀,b₀) := auxInj (atV.trans ha₀.symm)
          have ht : t = t₀ := (Prod.mk.inj eq).1
          have hb : false = b₀ := (Prod.mk.inj eq).2
          subst ht
          subst hb
          exact other.symm
        · have eq : ((t,true) : Ty × Bool) = (t₀,b₀) := auxInj (atV.trans ha₀.symm)
          have ht : t = t₀ := (Prod.mk.inj eq).1
          have hb : true = b₀ := (Prod.mk.inj eq).2
          subst ht
          subst hb
          exact other.symm
    exact ne ((only c₁ r₁).trans (only c₂ r₂).symm)
  -- hence there is no auxiliary vertex
  have auxZero (j : L) : (univ.filter fun a : Ty × Fin D =>
      Meets (K.augmentedQuotient lab pair D) j (.inr a)).card = 0 := by
    rw [card_eq_zero,filter_eq_empty_iff]
    rintro ⟨t,n⟩ _ h
    rcases (meets_inr K lab pair D j t n).mp h with h | h
    · exact noOdd j ((auxOdd j).mp ⟨(t,false),h⟩)
    · exact noOdd j ((auxOdd j).mp ⟨(t,true),h⟩)
  -- no labels were merged
  have kFive : k = 5 := by
    have le := Fintype.card_le_of_surjective comb surj
    rw [Fintype.card_fin] at le
    omega
  have combInj : Function.Injective comb :=
    ((Fintype.bijective_iff_surjective_and_card comb).mpr
      ⟨surj,by rw [Fintype.card_fin,cardFive,kFive]⟩).1
  -- the sets `T_i` and the vertices `v_i`
  choose x labx half _ using vertexPart
  obtain ⟨T,hT⟩ : ∃ T : Fin k → Finset V, ∀ i v, v ∈ T i ↔ assign v = comb i :=
    ⟨fun i => univ.filter fun v => assign v = comb i,fun i v => by simp⟩
  refine ⟨kFive,T,fun i => ρ (x (comb i)),?_,?_,?_,?_,?_⟩
  · intro v
    obtain ⟨i,hi⟩ := surj (assign v)
    refine ⟨i,(hT i v).mpr hi.symm,fun i' hi' => ?_⟩
    exact combInj (((hT i' v).mp hi').symm.trans hi.symm)
  · intro i
    have same : (T i).card = (univ.filter fun v => assign v = comb i).card := by
      congr 1
      ext v
      rw [hT]
      simp
    rw [same]
    exact Nat.not_odd_iff_even.mp (noOdd (comb i))
  · intro i v
    constructor
    · rintro ⟨hv,pv⟩
      have av := (hT i v).mp hv
      cases hp : part v with
      | none => exact absurd hp pv
      | some i' =>
        have eq : i' = i := combInj ((cores v i' hp).symm.trans av)
        rw [eq]
    · intro pv
      refine ⟨(hT i v).mpr (cores v i pv),?_⟩
      rw [pv]
      exact Option.some_ne_none i
  · intro i
    rw [hT,← labEq]
    exact labx (comb i)
  · intro i
    have cutCard := crossing_card G assign K lab ρ edge labEq edgeInj joins crossing allCrossing
      (comb i) (T i) (hT i)
      (univ.filter fun f : F => Meets (K.augmentedQuotient lab pair D) (comb i) (.inl f))
      (fun f => by simp [meets_inl])
    have port := port_card_le G assign K lab ρ edge labEq edgeInj joins crossing (comb i) (T i)
      (hT i) (x (comb i)) (labx (comb i))
      (univ.filter fun f : F => K.Incident (x (comb i)) f) (fun f hf => (mem_filter.mp hf).2)
    have h := half (comb i)
    rw [card_filter_sumType,auxZero (comb i),Nat.add_zero,cutCard] at h
    show (G.boundaryEdges (T i)).card ≤
      2 * ((G.boundaryEdges (T i)).filter (G.Incident (ρ (x (comb i))))).card
    omega

/-- The second alternative of Theorem 4.1 from the data of `tight_alternative`
and the hypothesis of Theorem 4.1 on the odd edge cuts. -/
theorem fiveShore_of_no_decomposition (G : Multigraph V E) {D k : ℕ} (hD : 0 < D)
    (reg : G.Regular D)
    (cuts : ∀ S : Finset V, Odd S.card → D ≤ (G.boundaryEdges S).card)
    (part : V → Option (Fin k)) (hk : k ≤ 5)
    {ι : Type*} [Fintype ι] (M : ι → Finset E) (pr : ι → ℝ)
    (perfect : ∀ i, G.IsPerfectMatching (M i)) (nonneg : ∀ i, 0 ≤ pr i) (total : ∑ i, pr i = 1)
    (uniform : ∀ e, ∑ i, (if e ∈ M i then pr i else 0) = 1 / (D : ℝ))
    (comb : Fin k → L) (surj : Function.Surjective comb) (assign : V → L)
    (cores : ∀ v i, part v = some i → assign v = comb i)
    (K : Multigraph W F) (ρ : W → V) (lab : W → L) (labEq : ∀ w, lab w = assign (ρ w))
    (edge : F → E) (edgeInj : Function.Injective edge)
    (joins : ∀ f, G.Joins (ρ (K.ends f).1) (ρ (K.ends f).2) (edge f))
    (crossing : ∀ f, lab (K.ends f).1 ≠ lab (K.ends f).2)
    (allCrossing : ∀ e, assign (G.ends e).1 ≠ assign (G.ends e).2 → ∃ f, edge f = e)
    (pair : Ty → L × L)
    (auxInj : Function.Injective fun a : Ty × Bool => augmentLabel lab pair (.inr a))
    (auxOdd : ∀ j, (∃ a : Ty × Bool, augmentLabel lab pair (.inr a) = j) ↔
      Odd (univ.filter fun v => assign v = j).card)
    (R : Finset (F ⊕ Ty × Fin D))
    (even : EvenCuts (K.augmentedQuotient lab pair D) R.val)
    (adm : Admissible (K.augmentedQuotient lab pair D) R.val)
    (tight : ∀ (side : L → Bool) (p : Port L (W ⊕ Ty × Bool)),
      slack (K.augmentedQuotient lab pair D) R.val side
        (portMark (K.augmentedQuotient lab pair D) p) = 0 →
      slack (K.augmentedQuotient lab pair D) univ.val side
        (portMark (K.augmentedQuotient lab pair D) p) = 0)
    (noDec : ¬ HasDecomposition (K.augmentedQuotient lab pair D) R.val)
    (five : FiveLabelAlternative (K.augmentedQuotient lab pair D) R.val univ) :
    G.FiveShoreStructure D part := by
  obtain ⟨kFive,T,w,unique,evenT,coresT,mem,half⟩ := tight_alternative G hD reg part hk M pr
    perfect nonneg total uniform comb surj assign cores K ρ lab labEq edge edgeInj joins crossing
    allCrossing pair auxInj auxOdd R even adm tight noDec five
  subst kFive
  exact G.fiveShore_of_half_cuts reg cuts T w unique evenT coresT mem half

end Alternative

end Overfull.V64
