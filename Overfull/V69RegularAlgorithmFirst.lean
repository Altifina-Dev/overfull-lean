import Overfull.V69RegularAlgorithmLabelings

/-! Stop the five-shore search at the first tuple admitting a Petersen
labeling. The returned certificates all refer to this same tuple. -/

namespace Overfull.V69.RegularAlgorithm
open Finset
variable {n : ℕ}

private def tupleKey (X : Five n) := List.ofFn (fun i => List.ofFn (fun v : Fin n => decide (v ∈ X i)))

@[instance_reducible] private def tupleOrder (n : ℕ) : LinearOrder (Five n) :=
  LinearOrder.lift' tupleKey (by
    intro X Y eq
    have rows := List.ofFn_injective eq
    funext i
    ext v
    exact decide_eq_decide.mp (congrFun (List.ofFn_injective (congrFun rows i)) v))

private def before (a b : Five n) := tupleKey a ≤ tupleKey b
private instance : DecidableRel (@before n) := fun _ _ => inferInstanceAs (Decidable (_ ≤ _))
private instance : IsTrans (Five n) before := ⟨fun _ _ _ a b => le_trans a b⟩
private instance : Std.Total (@before n) := ⟨fun a b => le_total (tupleKey a) (tupleKey b)⟩
private instance : Std.Antisymm (@before n) := ⟨fun _ _ => (tupleOrder n).le_antisymm _ _⟩

def candidates (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (S : Finset (Shore n)) : List (Five n) :=

  let T := tuples (S.filter (fun X => tightShore μ D X))
  (T.filter (fun X => (outside X).card=5 ∧ tFamily μ D X)).sort before

private theorem mem_candidates (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (S : Finset (Shore n)) (X : Five n) :
    X ∈ candidates μ D S ↔ X ∈ tuples (S.filter (fun Y => tightShore μ D Y)) ∧
      (outside X).card=5 ∧ tFamily μ D X := by

  simp [candidates]

def firstObstructions (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (S : Finset (Shore n)) : Finset (Certificate n) :=
  match (candidates μ D S).find? (fun X => decide (fastLabelings μ D X).Nonempty) with
  | none => ∅
  | some X => (fastLabelings μ D X).image (fun B => (X,B))

theorem first_spec (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (S : Finset (Shore n)) :
    firstObstructions μ D S ⊆ obstructions μ D S ∧
    ((firstObstructions μ D S).Nonempty ↔ (obstructions μ D S).Nonempty) := by
  rw [← fastObstructions_eq]
  let P (X : Five n) : Bool := decide (fastLabelings μ D X).Nonempty
  have membership (X : Five n) := mem_candidates μ D S X
  unfold firstObstructions
  change (match (candidates μ D S).find? P with
    | none => ∅ | some X => (fastLabelings μ D X).image (fun B => (X,B))) ⊆ _ ∧ _
  cases found : (candidates μ D S).find? P with
  | none =>
    have absent := List.find?_eq_none.mp found
    have empty : ¬ (fastObstructions μ D S).Nonempty := by
      rintro ⟨z,hz⟩
      obtain ⟨X,hX,rest⟩ := mem_biUnion.mp hz
      obtain ⟨B,hB,_⟩ := mem_image.mp rest
      have present : (fastLabelings μ D X).Nonempty := ⟨B,hB⟩
      have good : (outside X).card=5 ∧ tFamily μ D X := by
        unfold fastLabelings at hB
        split at hB
        · assumption
        · simp at hB
      exact absent X ((membership X).mpr ⟨hX,good⟩) (by simpa [P] using present)
    simp_all [P]
  | some X =>
    have hx := ((membership X).mp (List.mem_of_find?_eq_some found)).1
    have present : (fastLabelings μ D X).Nonempty := by simpa [P] using List.find?_some found
    have sub : (fastLabelings μ D X).image (fun B => (X,B)) ⊆ fastObstructions μ D S :=
      fun z hz => mem_biUnion.mpr ⟨X,hx,hz⟩
    have yes := present.image (fun B => (X,B))
    exact ⟨sub,fun _ => yes.mono sub,fun _ => yes⟩

end Overfull.V69.RegularAlgorithm
