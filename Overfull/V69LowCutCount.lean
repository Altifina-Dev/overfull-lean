import Overfull.V69LowCutSurvival

/-! The partition count of Lemma 13.2. Shores are oriented by a fixed
vertex, including the trivial shore containing every vertex. -/

namespace Overfull.V69.LowCut

open Finset Overfull.V64 Overfull.V64.Multigraph
open scoped Classical

variable {V E W : Type*} [Fintype V] [Fintype E] [Fintype W]

omit [Fintype V] in
private theorem at_seven (π : V → W) (v₀ : V) (seven : Fintype.card W = 7)
    (C : Finset (Finset V)) (anchor : ∀ X ∈ C, v₀ ∈ X)
    (respects : ∀ X ∈ C, Coherent π X) : C.card ≤ 64 := by
  let encode (X : Finset V) := (X.image π).erase (π v₀)
  let A : Finset W := univ.erase (π v₀)
  have bound : C.card ≤ A.powerset.card := by
    apply card_le_card_of_injOn encode
    · intro X _
      exact mem_powerset.mpr (erase_subset_erase _ (subset_univ _))
    · intro X hx Y hy same
      have imageEq : X.image π = Y.image π := by
        have h := congrArg (insert (π v₀)) same
        simpa [encode, insert_erase (mem_image_of_mem π (anchor X hx)),
          insert_erase (mem_image_of_mem π (anchor Y hy))] using h
      ext v
      have recover (S : Finset V) (hs : S ∈ C) : π v ∈ S.image π ↔ v ∈ S := by
        constructor
        · intro h
          obtain ⟨u,hu,eq⟩ := mem_image.mp h
          exact (respects S hs u v eq).mp hu
        · exact mem_image_of_mem π
      rw [←recover X hx, imageEq,recover Y hy]
  simpa [A,card_erase_of_mem,seven] using bound

private noncomputable def merge (a b : W) (diff : a ≠ b) (w : W) : {w : W // w ≠ a} :=
  if eq : w = a then ⟨b,diff.symm⟩ else ⟨w,eq⟩

omit [Fintype W] in
private theorem merge_surjective (a b : W) (diff : a ≠ b) :
    Function.Surjective (merge a b diff) := by
  intro w
  exact ⟨w.val,Subtype.ext (by simp [merge,w.property])⟩

private theorem merge_card (a : W) : Fintype.card {w : W // w ≠ a} = Fintype.card W - 1 := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

omit [Fintype V] [Fintype W] in
private theorem merge_coherent (G : Multigraph V E) (π : V → W)
    (e : G.SurvivingEdge π) (X : Finset V) (respects : Coherent π X)
    (keep : ¬G.Crosses X e.val) :
    Coherent (merge (π (G.ends e.val).1) (π (G.ends e.val).2) e.property ∘ π) X := by
  let a := (G.ends e.val).1
  let b := (G.ends e.val).2
  have ends : a ∈ X ↔ b ∈ X := by
    rw [G.crosses_iff_ends] at keep
    change (G.ends e.val).1 ∈ X ↔ (G.ends e.val).2 ∈ X
    tauto
  intro u v eq
  have labels := congrArg Subtype.val eq
  change (merge (π a) (π b) _ (π u)).val = (merge (π a) (π b) _ (π v)).val at labels
  by_cases hu : π u = π a <;> by_cases hv : π v = π a
  · exact respects u v (hu.trans hv.symm)
  · simp [merge,hu,hv] at labels
    exact (respects u a hu).trans (ends.trans (respects b v labels))
  · simp [merge,hu,hv] at labels
    exact (respects u b labels).trans (ends.symm.trans (respects a v hv.symm))
  · simp [merge,hu,hv] at labels
    exact respects u v labels

variable (G : Multigraph V E)

private theorem surviving_count {D r : ℕ} (hyp : Hypotheses G D r) (pos : 0 < D) (v₀ : V)
    (n : ℕ) : ∀ (W : Type*) [Fintype W] (π : V → W), Function.Surjective π →
      Fintype.card W = n+7 → ∀ C : Finset (Finset V), (∀ X ∈ C, v₀ ∈ X) →
      (∀ X ∈ C, Coherent π X) → (∀ X ∈ C, (G.boundaryEdges X).card ≤ D) →
      C.card ≤ 32*(n+2)*(n+1) := by
  induction n with
  | zero =>
    intro W _ π _ order C anchor respects _
    exact at_seven π v₀ order C anchor respects
  | succ n ih =>
    intro W _ π surj order C anchor respects small
    obtain ⟨e,step⟩ := surviving_contraction G π hyp pos surj (by omega) C small
    let a := π (G.ends e.val).1
    let b := π (G.ends e.val).2
    let S := survivors G C e.val
    have sub : S ⊆ C := filter_subset ..
    have bound := ih {w : W // w ≠ a} (merge a b e.property ∘ π)
      ((merge_surjective a b e.property).comp surj) (by rw [merge_card,order]; omega)
      S (fun X h => anchor X (sub h)) (fun X h =>
        merge_coherent G π e X (respects X (sub h)) (mem_filter.mp h).2)
      (fun X h => small X (sub h))
    have step' : (n+1)*C.card ≤ (n+3)*S.card := by
      convert step using 2 <;> omega
    have upper : (n+1)*C.card ≤ (n+1)*(32*(n.succ+2)*(n.succ+1)) := calc
      _ ≤ (n+3)*(32*(n+2)*(n+1)) := step'.trans (Nat.mul_le_mul_left _ bound)
      _ = _ := by simp only [Nat.succ_eq_add_one]; ac_rfl
    exact Nat.le_of_mul_le_mul_left upper (by omega)

/-- The number of edge cuts of size at most D, counted as partitions up to
complementation, as in Lemma 13.2. Each partition has exactly one shore
containing v₀. -/
theorem low_cut_count {D r : ℕ} (hyp : Hypotheses G D r) (pos : 0 < D)
    (v₀ : V) (order : 8 ≤ Fintype.card V) :
    (univ.filter (fun X : Finset V => v₀ ∈ X ∧ (G.boundaryEdges X).card ≤ D)).card ≤
      32*(Fintype.card V-5)*(Fintype.card V-6) := by
  apply le_trans (surviving_count G hyp pos v₀ (Fintype.card V-7) V id Function.surjective_id
    (by omega) _ (fun _ hx => (mem_filter.mp hx).2.1) (fun _ _ u v h => by
      change u = v at h
      subst v
      rfl)
    (fun _ hx => (mem_filter.mp hx).2.2))
  rw [show Fintype.card V-7+2 = Fintype.card V-5 by omega,
    show Fintype.card V-7+1 = Fintype.card V-6 by omega]

end Overfull.V69.LowCut
