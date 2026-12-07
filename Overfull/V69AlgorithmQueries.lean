import Overfull.V69AlgorithmInput
import Overfull.V69AlgorithmRoot

/-! Binary encodings shared by the minimum-cut calls. The three symbols
record a zero bit, a one bit, and an integer separator. The vertex header
lists the n vertices, and the terminal sets use characteristic vectors. -/

namespace Overfull.V69.Algorithm

open Finset

abbrev Symbol := Fin 3

def bitSymbol (b : Bool) : Symbol := if b then 1 else 0

def encodedNat (x : ℕ) : List Symbol := x.bits.map bitSymbol ++ [2]

def encodedWeights {n : ℕ} (μ : Sym2 (Fin n) → ℕ) : List Symbol :=
  (List.ofFn fun u : Fin n => (List.ofFn fun v : Fin n => encodedNat (μ s(u,v))).flatten).flatten

def tableHeader {n : ℕ} (tag : Symbol) (μ : Sym2 (Fin n) → ℕ) :=
  tag :: (List.replicate n 1 ++ [2] ++ encodedWeights μ)

def shoreBits {n : ℕ} (S : Finset (Fin n)) := List.ofFn fun i : Fin n => decide (i ∈ S)

def rootedBits {n : ℕ} (S : Finset (RootVertex n)) :=
  decide (root n ∈ S) :: List.ofFn (fun i : Fin n => decide (Sum.inl i ∈ S))

inductive CutRequest where
  | ordinary {n : ℕ} (μ : Sym2 (Fin n) → ℕ) (L R : Finset (Fin n))
  | rooted {n : ℕ} (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (L R : Finset (RootVertex n))
  | odd {n : ℕ} (μ : Sym2 (Fin n) → ℕ) (D : ℕ)

def CutRequest.encode : CutRequest → List Symbol
  | .ordinary μ L R => tableHeader 0 μ ++ (shoreBits L).map bitSymbol ++ (shoreBits R).map bitSymbol
  | .rooted μ D L R => tableHeader 1 μ ++ encodedNat D ++ (rootedBits L).map bitSymbol ++ (rootedBits R).map bitSymbol
  | .odd μ D => tableHeader 2 μ ++ encodedNat D

theorem encodedWeights_length {n : ℕ} (μ : Sym2 (Fin n) → ℕ) :
    (encodedWeights μ).length = ∑ u : Fin n,∑ v : Fin n, (1+(μ s(u,v)).size) := by
  simp [encodedWeights,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def,encodedNat,Nat.size_eq_bits_len,Nat.add_comm]

theorem request_sizes {n : ℕ} (μ : Sym2 (Fin n) → ℕ) (r D : ℕ) :
    (∀ L R, ((CutRequest.ordinary μ L R).encode).length ≤ 4*inputLength μ r+6) ∧
    (∀ L R, ((CutRequest.rooted μ D L R).encode).length ≤ 4*inputLength μ r+D.size+6) ∧
    ((CutRequest.odd μ D).encode).length ≤ 4*inputLength μ r+D.size+6 := by
  have header (tag : Symbol) : (tableHeader tag μ).length ≤ inputLength μ r+1 := by
    simp [tableHeader,encodedWeights_length,inputLength]
    omega
  have nS := (input_sizes μ r).2.1
  constructor
  · intro L R
    simp only [CutRequest.encode,List.length_append,shoreBits,List.length_map,List.length_ofFn]
    have := header 0
    omega
  constructor
  · intro L R
    simp only [CutRequest.encode,List.length_append,rootedBits,List.length_map,List.length_cons,List.length_ofFn,
      encodedNat,List.length_nil,Nat.size_eq_bits_len]
    have := header 1
    omega
  · simp only [CutRequest.encode,List.length_append,encodedNat,List.length_map,List.length_singleton,Nat.size_eq_bits_len]
    have := header 2
    omega

end Overfull.V69.Algorithm
