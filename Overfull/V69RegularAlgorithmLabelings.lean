import Overfull.V69RegularAlgorithmPentagons

/-! Prune impossible Petersen names as each position is filled. A
partial assignment considers only unused parts whose adjacency to every
already named part agrees with the Petersen graph. -/

namespace Overfull.V69.RegularAlgorithm

open Finset Overfull.V64 Overfull.V64.Multigraph Algorithm

variable {n : ℕ}

private instance (u v : PetersenVertex) : Decidable (PetersenAdjacent u v) := by
  unfold PetersenAdjacent
  split <;> infer_instance

def positions : List PetersenVertex :=
  ((List.finRange 5).map (fun i => (false,i))) ++ ((List.finRange 5).map (fun i => (true,i)))

private theorem positions_full : ∀ a : PetersenVertex, a ∈ positions := by decide
private theorem positions_nodup : positions.Nodup := by decide

def partialNames (μ : Sym2 (Fin n) → ℕ) (pool : Finset (Shore n)) : List PetersenVertex → Finset (Parts n)
  | [] => {fun _ => ∅}
  | a::rest => (partialNames μ pool rest).biUnion fun B =>
      (pool.filter (fun T => ∀ b ∈ rest, T ≠ B b ∧ (0 < weightBetween μ T (B b) ↔ PetersenAdjacent a b))).image
        (fun T => Function.update B a T)

private theorem partial_values (μ : Sym2 (Fin n) → ℕ) (pool : Finset (Shore n)) (ws : List PetersenVertex)
    {B : Parts n} (hit : B ∈ partialNames μ pool ws) : ∀ w ∈ ws, B w ∈ pool := by
  induction ws generalizing B with
  | nil => simp
  | cons a t ih =>
    obtain ⟨C,hC,h⟩ := mem_biUnion.mp hit
    obtain ⟨T,ht,rfl⟩ := mem_image.mp h
    intro w hw
    rcases List.mem_cons.mp hw with rfl|live
    · simpa using (mem_filter.mp ht).1
    · by_cases eq : w=a
      · simpa [eq] using (mem_filter.mp ht).1
      · simpa [Function.update_of_ne eq] using ih hC w live

private theorem partial_complete (μ : Sym2 (Fin n) → ℕ) (pool : Finset (Shore n))
    (B : Parts n) (inPool : ∀ w, B w ∈ pool) (inj : Function.Injective B)
    (pairs : ∀ a b, a ≠ b → (0 < weightBetween μ (B a) (B b) ↔ PetersenAdjacent a b))
    (ws : List PetersenVertex) (distinct : ws.Nodup) :
    ∃ C ∈ partialNames μ pool ws, ∀ w ∈ ws, C w=B w := by
  induction ws with
  | nil => exact ⟨_,mem_singleton_self _,by simp⟩
  | cons a t ih =>
    obtain ⟨C,hC,agree⟩ := ih (List.nodup_cons.mp distinct).2
    have ok : ∀ b ∈ t, B a ≠ C b ∧ (0 < weightBetween μ (B a) (C b) ↔ PetersenAdjacent a b) := by
      intro b hb
      have diff : a ≠ b := fun eq => (List.nodup_cons.mp distinct).1 (eq ▸ hb)
      rw [agree b hb]
      exact ⟨inj.ne diff,pairs _ _ diff⟩
    refine ⟨Function.update C a (B a),mem_biUnion.mpr ⟨C,hC,mem_image.mpr
      ⟨B a,mem_filter.mpr ⟨inPool a,ok⟩,rfl⟩⟩,?_⟩
    intro w hw
    by_cases eq : w=a
    · simp [eq]
    · rw [Function.update_of_ne eq]
      exact agree w ((List.mem_cons.mp hw).resolve_left eq)

def fastLabelings (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (X : Five n) : Finset (Parts n) :=
  if (outside X).card=5 ∧ tFamily μ D X=true then
    (partialNames μ (cells X) positions).filter (fun B => layout X B && listedTest μ B)
  else ∅

theorem fastLabelings_eq (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (X : Five n) : fastLabelings μ D X = labelings μ D X := by
  simp only [fastLabelings,labelings,listedTest_eq]
  split
  next admissible =>
    ext B
    simp only [mem_filter,Fintype.mem_piFinset]
    constructor
    · exact fun h => ⟨fun w => partial_values μ _ _ h.1 w (positions_full w),h.2⟩
    · rintro ⟨inPool,pass⟩
      obtain ⟨_,unique⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp pass).1
      obtain ⟨paired,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp pass).2
      have non (w) : (B w).Nonempty := by
        rcases mem_union.mp (inPool w) with big|small
        · obtain ⟨i,_,eq⟩ := mem_image.mp big
          have size := ((of_decide_eq_true admissible.2).1 i).1
          exact card_pos.mp (eq ▸ (show 0<(X i).card by omega))
        · obtain ⟨v,_,eq⟩ := mem_image.mp small
          exact eq ▸ singleton_nonempty v
      have inject : Function.Injective B := by
        intro a b eq
        obtain ⟨v,hv⟩ := non a
        obtain ⟨z,_,uniqueZ⟩ := unique v
        exact (uniqueZ a hv).trans (uniqueZ b (eq ▸ hv)).symm
      have p (a b) (ne : a ≠ b) : 0 < weightBetween μ (B a) (B b) ↔ PetersenAdjacent a b := by
        simpa [pairWeight,ne] using paired a b
      obtain ⟨C,listed,agree⟩ := partial_complete μ _ B inPool inject p positions positions_nodup
      exact ⟨(funext (fun w => agree w (positions_full w))) ▸ listed,pass⟩
  · rfl

def tightShore (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (X : Shore n) : Bool :=
  decide (3 ≤ X.card ∧ X.card % 2 = 1 ∧ weightBetween μ X X = D*(X.card-1))

def fastObstructions (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (S : Finset (Shore n)) : Finset (Certificate n) :=
  (tuples (S.filter (fun X => tightShore μ D X))).biUnion fun X =>
    (fastLabelings μ D X).image (fun B => (X,B))

theorem fastObstructions_eq (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (S : Finset (Shore n)) :
    fastObstructions μ D S = obstructions μ D S := by
  simp only [fastObstructions,fastLabelings_eq]
  change obstructions μ D _ = obstructions μ D S
  ext ⟨X,B⟩
  rw [mem_obstructions,mem_obstructions]
  constructor
  · intro h
    exact ⟨fun i => (mem_filter.mp (h.1 i)).1,h.2⟩
  · intro h
    exact ⟨fun i => mem_filter.mpr ⟨h.1 i,decide_eq_true ((of_decide_eq_true h.2.2.1).1 i)⟩,h.2⟩

end Overfull.V69.RegularAlgorithm
