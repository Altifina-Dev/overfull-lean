import Overfull.FivePeeling
import Overfull.V64FiveLabelsShortPeeling

/-! The remainder `Q` in the proof of Lemma 4.3 (lines 1764–1954 of the TeX),
on the five labels `Fin 5`. A remainder without a compatible circuit
decomposition has support `K_5` by the planar theorem for a missing
adjacency. After the half-degree coarsening `Q'` its only nontrivial tight
edge cuts are the singleton cuts, and it has no compatible digon or triangle.
The existing classification of the forbidden parts at each label and of the
two pentagons then applies and gives a chart of `Q'`. -/

namespace Overfull.V64.FiveLabels

open Finset ContractCircuit FiveCorners FiveActual
open RepairFive (Edge tail head red touches)
open scoped Classical
open private mem_bank Digon Triangle short_native actual_local_bound actual_foreign from
  Overfull.FiveActual
open private merge_some from Overfull.FiveExceptional
open private canon_exists from Overfull.FiveWeights

variable {P E : Type}

/-- Line 1765: "The planar theorem therefore gives support `K_5`." The
instance of the planar theorem used is the one for five labels with a
missing adjacency, `FiveActual.missing_pair_decomposes`. -/
theorem complete_of_no_decomposition (A : System L P E) (Q : Finset E)
    (loopless : ∀ e ∈ Q, (A.left e).1 ≠ (A.right e).1) (even : EvenCuts A Q.val)
    (adm : Admissible A Q.val) (none : ¬HasDecomposition A Q.val) :
    ∀ v u : L, v ≠ u → ∃ e ∈ Q, joins A e v u := by
  intro v u vu
  by_contra hole
  exact none (missing_pair_decomposes A Q loopless even adm
    ⟨v, u, vu, fun f hf j => hole ⟨f, hf, j⟩⟩)

/-- Lines 1810–1869. In a five-label system without a compatible circuit
decomposition, every nontrivial tight edge cut is the singleton cut at the
label of the tested part. Any other tight cut would give two quotients with
at most four labels, whose decompositions combine. -/
theorem tightStars_of_no_decomposition (H : System L P E) (Q : Finset E)
    (loopless : ∀ e ∈ Q, (H.left e).1 ≠ (H.right e).1) (even : EvenCuts H Q.val)
    (adm : Admissible H Q.val) (none : ¬HasDecomposition H Q.val) :
    FourLabel.TightStarsOn H Q.val univ := by
  have good : FourContract.Instance H Q univ :=
    ⟨fun _ _ => ⟨mem_univ _, mem_univ _⟩, loopless, even, adm⟩
  intro s p active zero
  by_contra bad
  obtain ⟨shore⟩ := FourContract.shore_of_nonstar H Q univ good s p active zero bad
  exact none (FourContract.five_label_tight_cut H Q univ (by simp) good shore)

/-- Lines 1871–1884 and the hypotheses of the classification that follows.
In a complemented system with complete support whose only nontrivial tight
cuts are singleton cuts, any compatible digon or triangle could be removed.
Under the stopping rule there is none. -/
theorem terminal_of_short_stop (H : System L P E) (Q : Finset E)
    (loopless : ∀ e ∈ Q, (H.left e).1 ≠ (H.right e).1)
    (complete : ∀ v u : L, v ≠ u → ∃ e ∈ Q, joins H e v u)
    (adm : Admissible H Q.val) (even : EvenCuts H Q.val)
    (parts : FourLabel.Complemented H Q.val)
    (tight : FourLabel.TightStarsOn H Q.val univ)
    (stop : ¬ShortReducible H Q) : Terminal (actual H Q) := by
  have support (v u : L) (vu : v ≠ u) : ((actual H Q).bank v u).Nonempty := by
    obtain ⟨e, he, hj⟩ := complete v u vu
    exact ⟨e, (mem_bank H Q _ _ _).mpr ⟨he, vu, hj⟩⟩
  have strict : ∀ v u p, ((actual H Q).bank v u).Nonempty →
      0 < slack H Q.val (atLabel v) (portMark H (u,p)) := by
    intro v u p busy
    obtain ⟨e, he⟩ := busy
    have vu := ((mem_bank H Q _ _ _).mp he).2.1
    have arr := adm (atLabel v) (u,p)
    by_contra! hn
    obtain ⟨t, form, agree⟩ := tight (atLabel v) (u,p) (mem_univ _) (le_antisymm hn arr)
    have third : ∀ v u : L, ∃ w : L, w ≠ v ∧ w ≠ u := by decide
    obtain ⟨w, wv, wu⟩ := third v u
    rcases form with (rfl | rfl) | (rfl | rfl)
    · simpa [atLabel] using agree v (mem_univ _)
    · simpa [atLabel, wv] using agree w (mem_univ _)
    · simpa [atLabel, vu] using agree v (mem_univ _)
    · simpa [atLabel, wu, wv] using agree w (mem_univ _)
  have noShort : ¬(Digon (actual H Q) ∨ Triangle (actual H Q)) := by
    intro bad
    obtain ⟨c, positive, small, inside⟩ := short_native H Q bad
    have sub : c.edges ≤ Q.val := (Multiset.le_iff_subset c.distinctEdges).mpr inside
    let rest := Q.val - c.edges
    have eq : rest + c.edges = Q.val := tsub_add_cancel_of_le sub
    rw [← eq] at adm even parts tight
    exact stop ⟨c, rest, eq, positive, small,
      FourLabel.admissible_removal_on H rest c univ (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
        small adm even parts tight⟩
  refine ⟨support, actual_local_bound H Q loopless adm,
    fun v u ne => actual_foreign H Q loopless strict v u (support v u ne), ?_, ?_⟩
  · intro v u e f he hf
    by_contra! ne
    exact noShort (Or.inl ⟨v, u, e, f, he, hf, ne⟩)
  · intro v u w vu uw wv e he f hf g hg incompatible
    exact noShort (Or.inr ⟨v, u, w, vu, uw, wv, e, he, f, hf, g, hg, incompatible⟩)

/-- Lines 1805–1808 and 1881–1884. A compatible digon or triangle that can be
removed from the coarsened system `Q'` can be removed from `Q`: it respects
the original parts, and admissibility passes to the refinement. -/
theorem stop_normalized (A : System L P E) (Q : Finset E) (stop : ¬ShortReducible A Q) :
    ¬ShortReducible (FourLabel.normalized A Q.val) Q := by
  rintro ⟨c, rest, eq, positive, small, ha⟩
  obtain ⟨d, hedges⟩ := FourLabel.lift_changed_circuit A _ c
  exact stop ⟨d, rest, hedges.symm ▸ eq, hedges.symm ▸ positive, hedges.symm ▸ small,
    split_admissible A _ rest ha⟩

/-- The coarsened remainder `Q'` satisfies the hypotheses of the
classification of forbidden parts (lines 1770–1884). -/
theorem terminal_of_stop (A : System L P E) (Q : Finset E)
    (loopless : ∀ e ∈ Q, (A.left e).1 ≠ (A.right e).1) (even : EvenCuts A Q.val)
    (adm : Admissible A Q.val) (none : ¬HasDecomposition A Q.val)
    (stop : ¬ShortReducible A Q) :
    Terminal (actual (FourLabel.normalized A Q.val) Q) := by
  have hadm := FourLabel.normalized_admissible A Q.val loopless adm
  have hnone : ¬HasDecomposition (FourLabel.normalized A Q.val) Q.val :=
    fun h => none (FourLabel.lift_changed_decomposition A _ Q.val h)
  exact terminal_of_short_stop (FourLabel.normalized A Q.val) Q loopless
    (complete_of_no_decomposition A Q loopless even adm none) hadm even
    (FourLabel.normalized_complemented A Q.val loopless)
    (tightStars_of_no_decomposition _ Q loopless even hadm hnone)
    (stop_normalized A Q stop)

/-- Lines 1886–1954. The forbidden parts of `Q'` at each label are the two
pairs of classes of a red and a blue pentagon: a pentagon order and a part of
`Q'` for each color at each label. -/
theorem chart_of_stop (A : System L P E) (Q : Finset E)
    (loopless : ∀ e ∈ Q, (A.left e).1 ≠ (A.right e).1) (even : EvenCuts A Q.val)
    (adm : Admissible A Q.val) (none : ¬HasDecomposition A Q.val)
    (stop : ¬ShortReducible A Q) :
    Nonempty (Chart (FourLabel.normalized A Q.val) Q) := by
  obtain ⟨σ, p, separate, physical⟩ :=
    pentagon_banks _ (terminal_of_stop A Q loopless even adm none stop)
  exact ⟨⟨σ, p, separate, physical⟩⟩

/-- In a chart of the coarsened system, the coarsened part of an incidence of
a class is the part of the color of the class. -/
theorem merged_port (A : System L P E) (Q : Finset E)
    (C : Chart (FourLabel.normalized A Q.val) Q) (v : L) (i : Edge) (f : E)
    (inClass : f ∈ C.bank i) (touch : touches v i = true) :
    FourLabel.mergeParts (FourLabel.halfChoice A Q.val) (C.perm v) (partAt A (C.perm v) f) =
      C.port v (red i) := by
  have commutes (w : L) (hit : incident A w f) :
      partAt (FourLabel.normalized A Q.val) w f =
        FourLabel.mergeParts (FourLabel.halfChoice A Q.val) w (partAt A w f) := by
    by_cases hl : (A.left f).1 = w
    · simp [partAt, FourLabel.normalized, FourLabel.changeParts, FourLabel.partMap, hl]
    · have hr := hit.resolve_left hl
      simp [partAt, FourLabel.normalized, FourLabel.changeParts, FourLabel.partMap, hl, hr]
  have joined : joins A f (C.perm (tail i)) (C.perm (head i)) :=
    ((mem_bank _ _ _ _ _).mp inClass).2.2
  have j : tail i = v ∨ head i = v := by simpa [touches] using touch
  rcases j with rfl | rfl
  · have nhit : incident A (C.perm (tail i)) f :=
      joined.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    exact (commutes _ nhit).symm.trans ((C.physical i).1 f inClass)
  · have nhit : incident A (C.perm (head i)) f :=
      joined.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
    exact (commutes _ nhit).symm.trans
      ((C.physical i).2 f ((actual (FourLabel.normalized A Q.val) Q).symm _ _ ▸ inClass))

/-- Lines 1938–1941: "the two pairs of classes at each label are whole
forbidden parts of `Q'` … At least one half is a single original part of
`Q`, by the coarsening rule." At each label the incidences of one color are
exactly the incidences of one original part. -/
theorem designated_part (A : System L P E) (Q : Finset E)
    (C : Chart (FourLabel.normalized A Q.val) Q)
    (complete : ∀ v u : L, v ≠ u → ∃ e ∈ Q, joins A e v u) (v : L) :
    ∃ (b : Bool) (p : P), ∀ (i : Edge) (f : E), f ∈ C.bank i → touches v i = true →
      (partAt A (C.perm v) f = p ↔ red i = b) := by
  have present : ∃ (b : Bool) (p : P), C.port v b = some p := by
    cases hp : C.port v true with
    | some p => exact ⟨true, p, hp⟩
    | none =>
      cases hq : C.port v false with
      | some q => exact ⟨false, q, hq⟩
      | none => exact ((C.separate v) (hp.trans hq.symm)).elim
  obtain ⟨b, p, eq⟩ := present
  have witness : ∀ (v : L) (b : Bool), ∃ j : Edge, touches v j = true ∧ red j = b := by decide
  obtain ⟨j, tj, rj⟩ := witness v b
  obtain ⟨g, hg⟩ := card_pos.mp (C.positive_weight complete j)
  have gPort := merged_port A Q C v j g hg tj
  rw [rj, eq] at gPort
  have gPart := merge_some _ _ _ p gPort
  rw [gPart] at gPort
  refine ⟨b, p, ?_⟩
  intro i f inf touch
  have agree := merged_port A Q C v i f inf touch
  constructor
  · intro hp
    rw [hp, gPort] at agree
    by_contra ne
    have sep := C.separate v
    cases hb : b <;> cases hr : red i <;> simp_all
  · intro col
    rw [col, eq] at agree
    exact merge_some _ _ _ p agree

/-- Lines 1997–2000. A subsystem of `Q` that is a simple `K_5` is
exceptional: its inherited forbidden parts refine the red and blue neighbor
pairs, and at least one pair at every label is a whole original part. -/
theorem exceptional_of_chart (A : System L P E) (Q R : Finset E)
    (C : Chart (FourLabel.normalized A Q.val) Q) (sub : R ⊆ Q)
    (complete : ∀ v u : L, v ≠ u → ∃ e ∈ Q, joins A e v u)
    (single : ∀ i : Edge, ((actual A R).bank (C.perm (tail i)) (C.perm (head i))).card = 1) :
    Nonempty (Exceptional A R) := by
  have inQ (i : Edge) (f : E)
      (hf : f ∈ (actual A R).bank (C.perm (tail i)) (C.perm (head i))) : f ∈ C.bank i := by
    obtain ⟨inside, ne, joined⟩ := (mem_bank A R _ _ f).mp hf
    exact (mem_bank _ Q _ _ f).mpr ⟨sub inside, ne, joined⟩
  refine ⟨⟨C.perm, ?_, fun v p => decide (FourLabel.mergeParts (FourLabel.halfChoice A Q.val)
    (C.perm v) p = C.port v true), ?_, ?_⟩⟩
  · intro v u vu
    obtain ⟨i, forward | backward⟩ :=
      canon_exists (C.perm.symm v) (C.perm.symm u) (C.perm.symm.injective.ne vu)
    · obtain ⟨t, h⟩ := forward
      have eq := single i
      simpa [t, h] using eq
    · obtain ⟨t, h⟩ := backward
      have eq := single i
      rw [(actual A R).symm] at eq
      simpa [t, h] using eq
  · intro v i f inf touch
    have agree := merged_port A Q C v i f (inQ i f inf) touch
    cases col : red i <;> simp [agree, col, Ne.symm (C.separate v)]
  · intro v
    obtain ⟨b, p, h⟩ := designated_part A Q C complete v
    exact ⟨b, p, fun i f inf touch col => (h i f (inQ i f inf) touch).mpr col⟩

end Overfull.V64.FiveLabels
