import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fintype

/-! Factorization of the bipartite multigraph of requests in Lemma 5.2.
The endpoints are functions on request objects, so parallel requests retain
their separate identities. -/

namespace Overfull.Requests

open Finset

variable {E L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

/-- A positive-regular bipartite multigraph on equal shores has a perfect
matching made of actual request objects. -/
private theorem perfect_request_matching [DecidableEq E] (left : E → L) (right : E → R)
    (s : Finset E) (B : ℕ) (size : Fintype.card L = Fintype.card R)
    (hl : ∀ x, (s.filter (fun e => left e = x)).card = B + 1)
    (hr : ∀ y, (s.filter (fun e => right e = y)).card = B + 1) :
    ∃ M ⊆ s, (∀ x, (M.filter (fun e => left e = x)).card = 1) ∧
      ∀ y, (M.filter (fun e => right e = y)).card = 1 := by
  classical
  let nbr (x : L) := (s.filter (fun e => left e = x)).image right
  have hall (A : Finset L) : A.card ≤ (A.biUnion nbr).card := by
    have hsub : s.filter (fun e => left e ∈ A) ⊆
        s.filter (fun e => right e ∈ A.biUnion nbr) := by
      intro e he
      obtain ⟨hs, hA⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hs, mem_biUnion.mpr ⟨left e, hA,
        mem_image.mpr ⟨e, mem_filter.mpr ⟨hs, rfl⟩, rfl⟩⟩⟩
    have hcount := card_le_card hsub
    rw [← sum_card_fiberwise_eq_card_filter s A left,
      ← sum_card_fiberwise_eq_card_filter s (A.biUnion nbr) right] at hcount
    exact Nat.le_of_mul_le_mul_right
      (show A.card * (B + 1) ≤ (A.biUnion nbr).card * (B + 1) by simpa [hl, hr] using hcount)
      (Nat.succ_pos B)
  obtain ⟨f, hf, hn⟩ := (all_card_le_biUnion_card_iff_existsInjective' nbr).mp hall
  let perm := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, size⟩)
  have existsEdge (x : L) : ∃ e ∈ s, left e = x ∧ right e = perm x := by
    obtain ⟨e, he, hr⟩ := mem_image.mp (hn x)
    exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2, hr⟩
  choose g gs gl gr using existsEdge
  let M := univ.image g
  refine ⟨M, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, _, rfl⟩ := mem_image.mp he
    exact gs x
  · intro x
    have hset : M.filter (fun e => left e = x) = {g x} := by
      ext e
      constructor
      · rintro he
        obtain ⟨hm, hx⟩ := mem_filter.mp he
        obtain ⟨y, _, rfl⟩ := mem_image.mp hm
        rw [gl] at hx
        simp [hx]
      · intro he
        obtain rfl := mem_singleton.mp he
        exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), gl x⟩
    simp [hset]
  · intro y
    have hset : M.filter (fun e => right e = y) = {g (perm.symm y)} := by
      ext e
      constructor
      · intro he
        obtain ⟨hm, hy⟩ := mem_filter.mp he
        obtain ⟨x, _, rfl⟩ := mem_image.mp hm
        rw [gr] at hy
        exact mem_singleton.mpr (congrArg g (perm.eq_symm_apply.mpr hy))
      · intro he
        obtain rfl := mem_singleton.mp he
        exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), (gr _).trans (perm.apply_symm_apply _)⟩
    simp [hset]

private theorem remove_matching_degree {X : Type*} [DecidableEq E] [DecidableEq X]
    (s M : Finset E) (hs : M ⊆ s) (q : E → X) (x : X) (B : ℕ)
    (h : (s.filter (fun e => q e = x)).card = B + 1)
    (hm : (M.filter (fun e => q e = x)).card = 1) :
    ((s \ M).filter (fun e => q e = x)).card = B := by
  let P := fun e => q e = x
  have heq : (s \ M).filter P = s.filter P \ M.filter P := by
    ext e
    simp only [mem_sdiff, mem_filter]
    tauto
  have hcount := card_sdiff_add_card_eq_card (filter_subset_filter P hs)
  change ((s \ M).filter P).card = B
  change (s.filter P).card = B + 1 at h
  change (M.filter P).card = 1 at hm
  rw [heq]
  omega

/-- A regular request multigraph splits into perfect matchings by repeatedly
removing one Hall matching. Here the color numbers range from zero to B−1. -/
theorem regular_request_coloring [DecidableEq E] (left : E → L) (right : E → R)
    (size : Fintype.card L = Fintype.card R) (B : ℕ) (s : Finset E)
    (hl : ∀ x, (s.filter (fun e => left e = x)).card = B)
    (hr : ∀ y, (s.filter (fun e => right e = y)).card = B) :
    ∃ c : E → ℕ, (∀ e ∈ s, c e < B) ∧
      ∀ e ∈ s, ∀ e' ∈ s, c e = c e' → (left e = left e' ∨ right e = right e') → e = e' := by
  classical
  induction B generalizing s with
  | zero =>
    have empty (e : E) (he : e ∈ s) : False := by
      have hn : 0 < (s.filter (fun a => left a = left e)).card :=
        card_pos.mpr ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩
      have hz := hl (left e)
      omega
    exact ⟨fun _ => 0, fun e he => (empty e he).elim, fun e he => (empty e he).elim⟩
  | succ B ih =>
    obtain ⟨M, hs, hml, hmr⟩ := perfect_request_matching left right s B size hl hr
    obtain ⟨c, hb, hp⟩ := ih (s \ M)
      (fun x => remove_matching_degree s M hs left x B (hl x) (hml x))
      (fun y => remove_matching_degree s M hs right y B (hr y) (hmr y))
    refine ⟨fun e => if e ∈ M then B else c e, ?_, ?_⟩
    · intro e he
      by_cases hm : e ∈ M
      · simp [hm]
      · simpa [hm] using (hb e (mem_sdiff.mpr ⟨he, hm⟩)).trans (Nat.lt_succ_self B)
    · intro e h e' h' heq same
      by_cases he : e ∈ M <;> by_cases he' : e' ∈ M
      · rcases same with l | r
        · exact card_le_one_iff.mp (hml (left e)).le
            (mem_filter.mpr ⟨he, rfl⟩) (mem_filter.mpr ⟨he', l.symm⟩)
        · exact card_le_one_iff.mp (hmr (right e)).le
            (mem_filter.mpr ⟨he, rfl⟩) (mem_filter.mpr ⟨he', r.symm⟩)
      · simp [he, he'] at heq
        have := hb e' (mem_sdiff.mpr ⟨h', he'⟩)
        omega
      · simp [he, he'] at heq
        have := hb e (mem_sdiff.mpr ⟨h, he⟩)
        omega
      · exact hp e (mem_sdiff.mpr ⟨h, he⟩) e' (mem_sdiff.mpr ⟨h', he'⟩)
          (by simpa [he, he'] using heq) same

/-- Give the requests at each endpoint distinct slots out of `B`. -/
private theorem request_slots {X : Type*} [Fintype E] [DecidableEq X]
    (q : E → X) (B : ℕ) (h : ∀ x, Fintype.card {e // q e = x} ≤ B) :
    ∃ f : E ↪ X × Fin B, ∀ e, (f e).1 = q e := by
  let localSlot (x : X) : {e // q e = x} ↪ Fin B :=
    (Fintype.equivFin _).toEmbedding.trans ⟨fun i => i.castLE (h x), fun _ _ h => Fin.ext
      (congrArg (@Fin.val B) h)⟩
  let allSlots : (Σ x, {e // q e = x}) ↪ Σ _ : X, Fin B :=
    Function.Embedding.sigmaMap (Function.Embedding.refl X) localSlot
  exact ⟨(Equiv.sigmaFiberEquiv q).symm.toEmbedding.trans
    (allSlots.trans (Equiv.sigmaEquivProd X (Fin B)).toEmbedding), fun _ => rfl⟩

private theorem slot_degree {X : Type*} [Fintype X] [DecidableEq X] (B : ℕ)
    (p : Equiv.Perm (X × Fin B)) (x : X) :
    ((univ : Finset (X × Fin B)).filter (fun a => (p a).1 = x)).card = B := by
  classical
  let makeSlot (i : Fin B) := p.symm (x, i)
  have hinj : Function.Injective makeSlot := by
    intro i j h
    exact congrArg Prod.snd (p.symm.injective h)
  have hset : univ.filter (fun a => (p a).1 = x) = univ.image makeSlot := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      refine ⟨(p a).2, p.injective ?_⟩
      simp [makeSlot, ← h]
    · rintro ⟨i, rfl⟩
      simp [makeSlot]
  rw [hset, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

/-- Lemma 5.2, page 25. A finite family of requests between equally large
shores has a proper `B`-coloring when every source and every destination is
used at most `B` times. This includes parallel requests and `B = 0`. -/
theorem bipartite_request_coloring [Fintype E] (left : E → L) (right : E → R) (B : ℕ)
    (size : Fintype.card L = Fintype.card R)
    (hl : ∀ x, Fintype.card {e // left e = x} ≤ B)
    (hr : ∀ y, Fintype.card {e // right e = y} ≤ B) :
    ∃ c : E → Fin B, ∀ e e', c e = c e' →
      (left e = left e' ∨ right e = right e') → e = e' := by
  classical
  obtain ⟨source, hsource⟩ := request_slots left B hl
  obtain ⟨destination, hdestination⟩ := request_slots right B hr
  let shore : R ≃ L := Fintype.equivOfCardEq size.symm
  let permSlots := shore.prodCongr (Equiv.refl (Fin B))
  let dest : E ↪ L × Fin B := destination.trans permSlots.toEmbedding
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair source dest source.injective dest.injective
  obtain ⟨c, hb, hc⟩ := regular_request_coloring
    (Prod.fst : L × Fin B → L) (fun a => (p a).1) rfl B univ
      (slot_degree B (Equiv.refl _) ) (slot_degree B p)
  refine ⟨fun e => ⟨c (source e), hb _ (mem_univ _)⟩, ?_⟩
  intro e e' heq same
  apply source.injective
  apply hc (source e) (mem_univ _) (source e') (mem_univ _) (congrArg Fin.val heq)
  rcases same with h | h
  · exact Or.inl ((hsource e).trans (h.trans (hsource e').symm))
  · apply Or.inr
    rw [hp, hp]
    change shore (destination e).1 = shore (destination e').1
    rw [hdestination, hdestination, h]

end Overfull.Requests
