import Overfull.V64SplitBundles

/-! The matching-count system in Lemma 13.3. Rows of a certificate consist
of distinct unordered pairs and carry natural repetition counts. Every
occurrence of such a row is a color class on the original edge labels. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E)

def SupportMatching (S : Finset (Sym2 V)) : Prop :=
  (∀ p ∈ S, (G.bundle p).Nonempty) ∧
  ∀ ⦃p⦄, p ∈ S → ∀ ⦃q⦄, q ∈ S → ∀ v : V, v ∈ p → v ∈ q → p = q

abbrev Pattern := {S : Finset (Sym2 V) // G.SupportMatching S}

noncomputable def patternOfColor {D : ℕ} (c : E → Fin D) (hc : G.Proper c) (i : Fin D) :
    G.Pattern := by
  let S := (univ.filter (fun e => c e = i)).image G.unorderedEnds
  refine ⟨S,?_,?_⟩
  · intro p hp
    obtain ⟨e,_,rfl⟩ := mem_image.mp hp
    exact ⟨e,G.mem_bundle_iff.mpr rfl⟩
  · intro p hp q hq v vp vq
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hq
    exact congrArg _ (hc (G.incident_iff_mem_unorderedEnds.mpr vp)
      (G.incident_iff_mem_unorderedEnds.mpr vq) ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm))

omit [Fintype V] in
theorem mem_patternOfColor {D : ℕ} {c : E → Fin D} (hc : G.Proper c) (i : Fin D) (p : Sym2 V) :
    p ∈ (G.patternOfColor c hc i).val ↔ ∃ e, c e = i ∧ G.unorderedEnds e = p := by
  simp [patternOfColor]

/-- Each column is a matching of the simple support, including the empty
matching. The first equation counts colors and the remaining equations
count every parallel bundle. -/
def MatchingCounts (D : ℕ) (m : G.Pattern → ℕ) : Prop :=
  (∑ M, m M) = D ∧ ∀ p : Sym2 V, (∑ M, if p ∈ M.val then m M else 0) = (G.bundle p).card

omit [Fintype V] in
private theorem color_injective_on_bundle {D : ℕ} (c : E → Fin D) (hc : G.Proper c)
    (p : Sym2 V) : Set.InjOn c ↑(G.bundle p) := by
  induction p using Sym2.inductionOn with
  | _ x y =>
    intro e he f hf eq
    apply hc (v := x) _ _ eq
    · exact G.incident_iff_mem_unorderedEnds.mpr (by rw [G.mem_bundle_iff.mp he]; simp)
    · exact G.incident_iff_mem_unorderedEnds.mpr (by rw [G.mem_bundle_iff.mp hf]; simp)

theorem matchingCounts_of_colorable {D : ℕ} (h : G.Colorable D) :
    ∃ m, G.MatchingCounts D m := by
  classical
  obtain ⟨c,hc⟩ := h
  let pat := G.patternOfColor c hc
  let m (M : G.Pattern) := (univ.filter fun i => pat i = M).card
  refine ⟨m,?_,?_⟩
  · have eq := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin D))) (t := (univ : Finset G.Pattern))
      (f := pat) (fun _ _ => mem_univ _)
    simpa [m] using eq.symm
  · intro p
    have split (M : G.Pattern) :
        (if p ∈ M.val then m M else 0) =
          ∑ i : Fin D, if pat i = M ∧ p ∈ (pat i).val then 1 else 0 := by
      by_cases hp : p ∈ M.val
      · simp only [hp,ite_true,m,sum_boole]
        congr 1
        ext i
        simp only [mem_filter,mem_univ,true_and]
        grind
      · have no (i : Fin D) : ¬ (pat i = M ∧ p ∈ (pat i).val) :=
          fun hi => hp (hi.1 ▸ hi.2)
        simp [hp,no]
    have image : univ.filter (fun i => p ∈ (pat i).val) = (G.bundle p).image c := by
      ext i
      simp only [mem_filter,mem_univ,true_and,pat,mem_patternOfColor,mem_image,mem_bundle_iff]
      exact exists_congr fun e => and_comm
    calc
      _ = ∑ i : Fin D, ∑ M : G.Pattern, if pat i = M ∧ p ∈ (pat i).val then 1 else 0 := by
        simp_rw [split]
        rw [sum_comm]
      _ = ∑ i : Fin D, if p ∈ (pat i).val then 1 else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases hp : p ∈ (pat i).val <;> simp [hp]
      _ = (univ.filter (fun i => p ∈ (pat i).val)).card := by simp
      _ = _ := by rw [image,card_image_of_injOn (G.color_injective_on_bundle c hc p)]

theorem colorable_of_matchingCounts {D : ℕ} (m : G.Pattern → ℕ) (h : G.MatchingCounts D m) :
    G.Colorable D := by
  classical
  let Occ := (M : G.Pattern) × Fin (m M)
  let slots (p : Sym2 V) : Finset Occ := univ.filter (fun o => p ∈ o.1.val)
  have size (p : Sym2 V) : (slots p).card = (G.bundle p).card := by
    rw [← h.2 p]
    change (univ.filter (fun o : Occ => p ∈ o.1.val)).card = _
    calc
      _ = ∑ o : Occ, if p ∈ o.1.val then 1 else 0 := by simp
      _ = _ := by
        rw [Fintype.sum_sigma]
        apply sum_congr rfl
        intro M _
        by_cases hp : p ∈ M.val <;> simp [hp]
  let number : Occ ≃ Fin D := Fintype.equivFinOfCardEq (by simpa [Occ,Fintype.card_sigma] using h.1)
  let assign (p : Sym2 V) : G.bundle p ≃ slots p := Fintype.equivOfCardEq (by simpa using (size p).symm)
  let pos (e : E) := (assign (G.unorderedEnds e) ⟨e,G.mem_bundle_iff.mpr rfl⟩).val
  have covers (e : E) : G.unorderedEnds e ∈ (pos e).1.val := (mem_filter.mp
    (assign (G.unorderedEnds e) ⟨e,G.mem_bundle_iff.mpr rfl⟩).property).2
  refine ⟨fun e => number (pos e),?_⟩
  intro v e f he hf same
  have equal := number.injective same
  have key : G.unorderedEnds e = G.unorderedEnds f := (pos e).1.property.2
    (covers e) (equal ▸ covers f) v (G.incident_iff_mem_unorderedEnds.mp he)
    (G.incident_iff_mem_unorderedEnds.mp hf)
  have inject (p q : Sym2 V) (eq : p=q) (a : G.bundle p) (b : G.bundle q)
      (samePos : (assign p a).val = (assign q b).val) : a.val = b.val := by
    subst q
    exact congrArg Subtype.val ((assign p).injective (Subtype.ext samePos))
  exact inject _ _ key ⟨e,G.mem_bundle_iff.mpr rfl⟩ ⟨f,G.mem_bundle_iff.mpr rfl⟩ equal

theorem colorable_iff_matchingCounts (D : ℕ) :
    G.Colorable D ↔ ∃ m, G.MatchingCounts D m :=
  ⟨G.matchingCounts_of_colorable,fun ⟨m,h⟩ => G.colorable_of_matchingCounts m h⟩

end Overfull.V64.Multigraph
