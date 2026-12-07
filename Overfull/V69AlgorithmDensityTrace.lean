import Overfull.V69AlgorithmOracleTime

/-! The minimum odd-cut requests of the binary search and the minimum
separations of the fixed-density decisions. -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64

variable {n : ℕ}

def oddBitLog (P : CutPrograms) (μ : Sym2 (Fin n) → ℕ) (m : ℕ) : ℕ → ℕ → ℕ × Multiset CutRequest
  | 0, lo => (lo,0)
  | j+1, lo =>
    let t := lo+2^j
    let d := m-t
    let next := if decide (t ≤ m) && feasibleTest μ (P.odd μ) d then t else lo
    let out := oddBitLog P μ m j next
    (out.1, if t≤m ∧ maximumDegree μ≤d then CutRequest.odd μ d ::ₘ out.2 else out.2)

theorem oddBitLog_spec (P : CutPrograms) (μ : Sym2 (Fin n) → ℕ) (m k lo : ℕ) :
    let out := oddBitLog P μ m k lo
    out.1 = Cover.searchBits (fun j => decide (j≤m) && feasibleTest μ (P.odd μ) (m-j)) k lo ∧
      out.2.card ≤ k ∧ ∀ q ∈ out.2, ∃ t, q = CutRequest.odd μ (m-t) := by
  induction k generalizing lo with
  | zero => simp [oddBitLog,Cover.searchBits]
  | succ k ih =>
    let t := lo+2^k
    let next := if decide (t ≤ m) && feasibleTest μ (P.odd μ) (m-t) then t else lo
    obtain ⟨eq,small,words⟩ := ih next
    simp only [oddBitLog,Cover.searchBits]
    refine ⟨eq,?_⟩
    split
    next =>
      refine ⟨Multiset.card_cons .. ▸ Nat.succ_le_succ small,?_⟩
      intro q hq
      exact (Multiset.mem_cons.mp hq).elim (fun eq => ⟨t,eq⟩) (words q)
    next => exact ⟨small.trans (Nat.le_succ _),words⟩

def generalTrace (P : CutPrograms) (N : ℕ) (μ : Sym2 (Fin n) → ℕ) :=
  let m := totalEdges μ
  let out := oddBitLog P μ m m.size 0
  out.2 + if m-out.1 ≤ maximumDegree μ ∧ N ≤ n then rootTrace P μ (maximumDegree μ) else 0

def regularTrace (P : CutPrograms) (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (v : Fin n) :=
  (separationTrace (P.ordinary μ) D v (List.finRange n)).map (fun s => CutRequest.ordinary μ s.1 s.2)

theorem generalTrace_card (P : CutPrograms) (N : ℕ) (μ : Sym2 (Fin n) → ℕ) :
    (generalTrace P N μ).card ≤ (totalEdges μ).size+(rootEnumeration (P.rooted μ (maximumDegree μ)) (maximumDegree μ)).2 := by
  unfold generalTrace
  let m := totalEdges μ
  have B := (oddBitLog_spec P μ m m.size 0).2.1
  simp only [Multiset.card_add]
  split
  next => exact Nat.add_le_add B (by simp [rootTrace,rootEnumeration,separationTrace_card])
  next => simpa only [Multiset.card_zero,Nat.add_zero] using B.trans (Nat.le_add_right ..)

theorem regularTrace_card (P : CutPrograms) (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (v : Fin n) :
    (regularTrace P μ D v).card = (LowCut.enumerate (P.ordinary μ) D v (List.finRange n)).2 := by
  simp [regularTrace,separationTrace_card]

theorem generalTrace_length (P : CutPrograms) (N : ℕ) (μ : Sym2 (Fin n) → ℕ) (r : ℕ) :
    ∀ q ∈ generalTrace P N μ, q.encode.length ≤ 5*inputLength μ r+6 := by
  intro q hq
  obtain ⟨_,rooted,odd⟩ := query_sizes μ r
  rcases Multiset.mem_add.mp hq with pre | post
  · obtain ⟨j,rfl⟩ := (oddBitLog_spec P μ _ _ _).2.2 q pre
    exact odd j
  · split at post
    next =>
      obtain ⟨p,_,rfl⟩ := Multiset.mem_map.mp post
      exact rooted p.1 p.2
    next => contradiction

theorem regularTrace_length (P : CutPrograms) (μ : Sym2 (Fin n) → ℕ) (D r : ℕ) (v : Fin n) :
    ∀ q ∈ regularTrace P μ D v, q.encode.length ≤ 5*inputLength μ r+6 := by
  intro q hq
  obtain ⟨p,_,rfl⟩ := Multiset.mem_map.mp hq
  exact (query_sizes μ r).1 p.1 p.2

end Overfull.V69.Algorithm
