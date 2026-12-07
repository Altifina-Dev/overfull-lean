import Overfull.HostTrails

/-! Charges at the free internal vertices of a replacement trail are
weighted by the number of listed members that use the arc. -/

namespace Overfull.V69.Palette.Absorber
open Finset HostTrails
open scoped Classical

variable {V E J : Type*}

noncomputable def loadAt [DecidableEq V] (w : E → ℕ) (xs : E → List V) (s : Finset E) (v : V) :=
  ∑ e ∈ s.filter (fun e => v ∈ xs e), w e

theorem plain_load [DecidableEq V] (w : E → ℕ) (xs : E → List V) (s : Finset E) (v : V)
    (pos : ∀ i ∈ s, 0<w i) : (s.filter (fun i => v ∈ xs i)).card ≤ loadAt w xs s v := by
  calc _ = ∑ _i ∈ s.filter (fun i => v ∈ xs i), 1 := by simp
       _ ≤ _ := sum_le_sum (fun i hi => pos i (mem_filter.mp hi).1)

theorem weighted_busy [Fintype V] [DecidableEq V] (w : E → ℕ) (xs : E → List V) (s : Finset E) (q : ℕ) (positive : 0<q)
    (short : ∀ i ∈ s, (xs i).length ≤ 4) :
    (univ.filter (fun v => q ≤ loadAt w xs s v)).card ≤ 4*(∑ i ∈ s,w i)/q := by
  classical
  let full := univ.filter (fun v => q ≤ loadAt w xs s v)
  apply (Nat.le_div_iff_mul_le positive).mpr
  calc
    full.card*q = ∑ _v ∈ full,q := by simp
    _ ≤ ∑ v ∈ full,loadAt w xs s v := sum_le_sum (fun v hv => (mem_filter.mp hv).2)
    _ ≤ ∑ v, loadAt w xs s v := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ i ∈ s, (xs i).toFinset.card * w i := by
      simp only [loadAt,sum_filter]
      rw [sum_comm]
      apply sum_congr rfl; intro i _
      simp [←List.mem_toFinset]
    _ ≤ ∑ i ∈ s, 4*w i := sum_le_sum (fun i hi =>
      Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (short i hi)))
    _ = _ := (Finset.mul_sum ..).symm

theorem coarcs_limit [Fintype J] [DecidableEq E] (piece : J → Finset E) (n : ℕ)
    (size : ∀ j, (piece j).card ≤ 3) (freq : ∀ e, (univ.filter (fun j => e ∈ piece j)).card ≤ n)
    (e : E) : (coarcs piece e).card ≤ 3*n := by
  apply (card_biUnion_le_card_mul _ _ 3 (fun f _ => size f)).trans
  simpa [Nat.mul_comm] using Nat.mul_le_mul_right 3 (freq e)

theorem coarc_symm [Fintype J] [DecidableEq E] (piece : J → Finset E) {i j : E} :
    j ∈ coarcs piece i → i ∈ coarcs piece j := by
  rintro h
  obtain ⟨f,hf,hj⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,hj⟩,(mem_filter.mp hf).2⟩

theorem trail_vertices_card [DecidableEq V] (r : Kind V) (xs : List V) (len : xs.length ≤ 4) :
    (vertices r xs).card ≤ 6 := (card_union_le _ _).trans
      ((Nat.add_le_add (card_le_two : (ends r).card ≤ 2) ((List.toFinset_card_le xs).trans len)).trans (by decide))

end Overfull.V69.Palette.Absorber
