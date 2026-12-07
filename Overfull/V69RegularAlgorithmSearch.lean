import Overfull.V69AlgorithmWeights
import Overfull.V64GeneralClassPackingProjection
import Mathlib.Data.Fintype.BigOperators

/-! The search of Theorem 13.1(2). Enumerate ordered five-tuples of
candidate shores. Once five singleton positions remain, a labeling of
the ten blocks is a constant-size search. Only binary capacities are read. -/

namespace Overfull.V69.RegularAlgorithm

open Finset Overfull.V64 Overfull.V64.Multigraph Algorithm

variable {n : ℕ}

abbrev Shore (n : ℕ) := Finset (Fin n)
abbrev Five (n : ℕ) := Fin 5 → Shore n
abbrev Parts (n : ℕ) := PetersenVertex → Shore n
abbrev Certificate (n : ℕ) := Five n × Parts n

def outside (X : Five n) := (univ.biUnion X)ᶜ

def cells (X : Five n) : Finset (Shore n) := univ.image X ∪ (outside X).image (fun u => {u})

def tFamily (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (X : Five n) : Bool :=
  decide ((∀ i, 3 ≤ (X i).card ∧ (X i).card % 2 = 1 ∧ weightBetween μ (X i) (X i) = D*((X i).card-1)) ∧
    ∀ i j, i ≠ j → Disjoint (X i) (X j))

def layout (X : Five n) (B : Parts n) : Bool :=
  decide ((∀ i, ∃ w, B w = X i) ∧ (∀ v : Fin n, ∃ w : PetersenVertex, v ∈ B w ∧ ∀ z, v ∈ B z → z=w))

private instance (u v : PetersenVertex) : Decidable (PetersenAdjacent u v) := by
  unfold PetersenAdjacent
  split <;> infer_instance

def pairWeight (μ : Sym2 (Fin n) → ℕ) (B : Parts n) (u v : PetersenVertex) :=
  if u=v then 0 else weightBetween μ (B u) (B v)

def petersenTest (μ : Sym2 (Fin n) → ℕ) (B : Parts n) : Bool :=
  decide ((∀ u v, 0 < pairWeight μ B u v ↔ PetersenAdjacent u v) ∧
    ∃ c : Fin 5 → PetersenVertex, Function.Injective c ∧
      (∀ i, PetersenAdjacent (c i) (c (i+1))) ∧ (∑ i, pairWeight μ B (c i) (c (i+1))) % 2 = 1)

def labelings (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (X : Five n) : Finset (Parts n) :=
  if (outside X).card = 5 ∧ tFamily μ D X = true then
    (Fintype.piFinset (fun _ : PetersenVertex => cells X)).filter (fun B => layout X B && petersenTest μ B)
  else ∅

def tuples (S : Finset (Shore n)) : Finset (Five n) := Fintype.piFinset (fun _ => S)

def obstructions (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (S : Finset (Shore n)) : Finset (Certificate n) :=
  (tuples S).biUnion fun X => (labelings μ D X).image (fun B => (X,B))

theorem mem_obstructions {μ : Sym2 (Fin n) → ℕ} {D : ℕ} {S : Finset (Shore n)} {X : Five n} {B : Parts n} :
    (X,B) ∈ obstructions μ D S ↔ (∀ i, X i ∈ S) ∧ (outside X).card=5 ∧ tFamily μ D X=true ∧
      (∀ w, B w ∈ cells X) ∧ layout X B=true ∧ petersenTest μ B=true := by
  simp only [obstructions,mem_biUnion,mem_image,Prod.mk.injEq,tuples,Fintype.mem_piFinset]
  constructor
  · rintro ⟨Y,hy,C,hc,rfl,rfl⟩
    unfold labelings at hc
    split at hc
    next H => exact ⟨hy,H.1,H.2,Fintype.mem_piFinset.mp (mem_filter.mp hc).1,
      (Bool.and_eq_true_iff.mp (mem_filter.mp hc).2).1,(Bool.and_eq_true_iff.mp (mem_filter.mp hc).2).2⟩
    · simp at hc
  · rintro ⟨hy,sz,fam,cells',lay,p⟩
    refine ⟨X,hy,B,?_,rfl,rfl⟩
    simp [labelings,sz,fam,cells',lay,p]

theorem search_bound (S : Finset (Shore n)) (X : Five n) (sz : (outside X).card = 5) :
    (tuples S).card = S.card^5 ∧ (Fintype.piFinset (fun _ : PetersenVertex => cells X)).card ≤ 10^10 := by
  have cap := card_union_le (univ.image X) ((outside X).image (fun u => ({u} : Shore n)))
  have a : (univ.image X).card ≤ 5 := card_image_le.trans (by simp)
  have b : ((outside X).image (fun u => ({u} : Shore n))).card ≤ 5 := card_image_le.trans_eq sz
  have bound : (cells X).card ≤ 10 := by unfold cells; omega
  have order : Fintype.card PetersenVertex = 10 := by decide
  simp only [tuples,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,order,true_and]
  exact Nat.pow_le_pow_left bound _

end Overfull.V69.RegularAlgorithm
