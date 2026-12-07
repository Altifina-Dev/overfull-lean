import Overfull.V64Obstructions

/-! A finite check on the Petersen graph used in the proof of Claim 11.2. -/

namespace Overfull.V64

private instance (u v : PetersenVertex) : Decidable (PetersenAdjacent u v) := by
  unfold PetersenAdjacent
  split <;> infer_instance

/-- The two neighbors on the vertex's own pentagon and the spoke. -/
private def neighbor (u : PetersenVertex) (direction : Fin 3) : PetersenVertex :=
  let k : Fin 5 := if u.1 then 2 else 1
  if direction = 0 then (u.1, u.2 + k)
  else if direction = 1 then (u.1, u.2 - k) else (!u.1, u.2)

private theorem two_directions : ∀ (s : Bool) (i : Fin 5) (s' : Bool) (i' : Fin 5),
    (s,i) ≠ (s',i') → ∃ d₁ d₂ : Fin 3,
      neighbor (s,i) d₁ ≠ neighbor (s,i) d₂ ∧ neighbor (s,i) d₁ ≠ (s',i') ∧
      neighbor (s,i) d₂ ≠ (s',i') ∧ neighbor (s,i) d₁ ≠ (s,i) ∧ neighbor (s,i) d₂ ≠ (s,i) ∧
      PetersenAdjacent (s,i) (neighbor (s,i) d₁) ∧
      PetersenAdjacent (s,i) (neighbor (s,i) d₂) := by
  decide +kernel

/-- Every vertex of the Petersen graph, other than a deleted vertex `z`,
retains at least two distinct neighbors after `z` is deleted. -/
theorem petersen_two_neighbors (t z : PetersenVertex) (ne : t ≠ z) :
    ∃ n₁ n₂ : PetersenVertex, n₁ ≠ n₂ ∧ n₁ ≠ z ∧ n₂ ≠ z ∧ n₁ ≠ t ∧ n₂ ≠ t ∧
      PetersenAdjacent t n₁ ∧ PetersenAdjacent t n₂ := by
  obtain ⟨s,i⟩ := t
  obtain ⟨s',i'⟩ := z
  obtain ⟨d₁,d₂,h⟩ := two_directions s i s' i' ne
  exact ⟨_,_,h⟩

end Overfull.V64
