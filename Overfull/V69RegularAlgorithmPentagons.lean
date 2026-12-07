import Overfull.V69RegularAlgorithmSearch

/-! List the closed, simple walks of length five in the Petersen support
once. Each of the first four steps chooses one of the current neighbors. -/

namespace Overfull.V69.RegularAlgorithm
open Finset Overfull.V64

private instance (u v : PetersenVertex) : Decidable (PetersenAdjacent u v) := by
  unfold PetersenAdjacent
  split <;> infer_instance

private def nbr (a : PetersenVertex) := univ.filter (PetersenAdjacent a)

private def path (a b c d e : PetersenVertex) : Fin 5 → PetersenVertex
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

def pentagons : Finset (Fin 5 → PetersenVertex) :=
  univ.biUnion fun a => (nbr a).biUnion fun b => (nbr b).biUnion fun c =>
    (nbr c).biUnion fun d => ((nbr d).filter fun e => PetersenAdjacent e a ∧
      Function.Injective (path a b c d e)).image (path a b c d)

theorem mem_pentagons (C : Fin 5 → PetersenVertex) :
    C ∈ pentagons ↔ Function.Injective C ∧ ∀ i, PetersenAdjacent (C i) (C (i+1)) := by
  simp only [pentagons,nbr,mem_biUnion,mem_univ,true_and,mem_filter,mem_image]
  constructor
  · rintro ⟨a,b,ab,c,bc,d,cd,e,⟨de,ea,inj⟩,rfl⟩
    exact ⟨inj,fun i => by fin_cases i <;> assumption⟩
  · rintro ⟨inj,adj⟩
    have eq : path (C 0) (C 1) (C 2) (C 3) (C 4) = C := by funext i; fin_cases i <;> rfl
    exact ⟨C 0,C 1,adj 0,C 2,adj 1,C 3,adj 2,C 4,⟨adj 3,adj 4,eq ▸ inj⟩,eq⟩

def listedTest {n : ℕ} (μ : Sym2 (Fin n) → ℕ) (B : Parts n) : Bool :=
  decide (∀ u v, 0 < pairWeight μ B u v ↔ PetersenAdjacent u v) &&
    decide (∃ C ∈ pentagons, (∑ i, pairWeight μ B (C i) (C (i+1))) % 2 = 1)

theorem listedTest_eq {n : ℕ} (μ : Sym2 (Fin n) → ℕ) (B : Parts n) :
    listedTest μ B = petersenTest μ B := by
  apply Bool.eq_iff_iff.mpr
  simp only [listedTest,petersenTest,Bool.and_eq_true,decide_eq_true_eq,
    mem_pentagons,and_assoc]


end Overfull.V69.RegularAlgorithm
