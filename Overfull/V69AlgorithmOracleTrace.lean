import Overfull.V69AlgorithmPrimitives

/-! The exact multiset of nontrivial separation calls made by the prefix
enumeration. The parameter decision makes one odd-cut query on the dense
branch, and only enumerates rooted cuts after feasibility succeeds. -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64

def separationTrace {V : Type} [DecidableEq V] (f : Finset V → Finset V → ℕ) (D : ℕ) (v₀ : V) :
    List V → Multiset (Finset V × Finset V)
  | [] => 0
  | v :: tail =>
    let rows := (LowCut.enumerate f D v₀ tail).1
    let A := LowCut.visited v₀ (v :: tail)
    let tests := (LowCut.children rows v).filter (fun S => (A \ S).Nonempty)
    separationTrace f D v₀ tail + tests.val.map (fun S => (S,A \ S))

theorem separationTrace_card {V : Type} [DecidableEq V] (f : Finset V → Finset V → ℕ) (D : ℕ) (v₀ : V) (vs : List V) :
    (separationTrace f D v₀ vs).card = (LowCut.enumerate f D v₀ vs).2 := by
  induction vs with
  | nil => rfl
  | cons v tail ih => simp only [separationTrace,LowCut.enumerate,Multiset.card_add,Multiset.card_map,ih]; rfl

variable {n : ℕ}

def rootTrace (P : CutPrograms) (μ : Sym2 (Fin n) → ℕ) (D : ℕ) :=
  (separationTrace (P.rooted μ D) D (root n) ((List.finRange n).map Sum.inl)).map
    (fun s => CutRequest.rooted μ D s.1 s.2)

def parameterTrace (P : CutPrograms) (N : ℕ) (μ : Sym2 (Fin n) → ℕ) (D r : ℕ) : Multiset CutRequest :=
  if 2*r*n ≤ 9*D then
    CutRequest.odd μ D ::ₘ (if feasibleTest μ (P.odd μ) D && decide (N ≤ n) then rootTrace P μ D else 0)
  else 0

theorem parameterTrace_card (P : CutPrograms) (N : ℕ) (μ : Sym2 (Fin n) → ℕ) (D r : ℕ) :
    (parameterTrace P N μ D r).card ≤ parameterTests N μ D r (P.rooted μ D) := by
  by_cases dense : 2*r*n ≤ 9*D
  · simp only [parameterTrace,parameterTests,dense,ite_true,Multiset.card_cons]
    split
    next yes =>
      obtain ⟨_,large⟩ := Bool.and_eq_true_iff.mp yes
      have nN := of_decide_eq_true large
      simp only [denseTests,ite_eq_right (not_lt.mpr nN),rootTrace,Multiset.card_map,separationTrace_card]
      change (rootEnumeration (P.rooted μ D) D).2+1 ≤ 1+((rootEnumeration (P.rooted μ D) D).2+_+_)
      omega
    next => simp
  · simp [parameterTrace,parameterTests,dense]

theorem parameterTrace_length (P : CutPrograms) (N : ℕ) (μ : Sym2 (Fin n) → ℕ) (r : ℕ) :
    ∀ q ∈ parameterTrace P N μ (maximumDegree μ) r, q.encode.length ≤ 5*inputLength μ r+6 := by
  let D := maximumDegree μ
  have dS := (input_sizes μ r).2.2.2
  have odd := (request_sizes μ r D).2.2
  intro q hq
  unfold parameterTrace at hq
  split at hq
  next =>
    rcases Multiset.mem_cons.mp hq with rfl | inRoots
    · change (CutRequest.odd μ D).encode.length ≤ _
      exact odd.trans (by dsimp [D]; omega)
    · split at inRoots
      next =>
        obtain ⟨p,_,rfl⟩ := Multiset.mem_map.mp inRoots
        exact (query_sizes μ r).2.1 _ _
      next => contradiction
  next => contradiction

end Overfull.V69.Algorithm
