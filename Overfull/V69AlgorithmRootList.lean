import Overfull.V69AlgorithmRoot

/-! Running the prefix enumeration on the deficiency root, and retaining
precisely the nontrivial tight odd sets of the original graph. -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64

variable {n : ℕ}

def rootEnumeration (minCut : Finset (RootVertex n) → Finset (RootVertex n) → ℕ) (D : ℕ) :=
  LowCut.enumerate minCut D (root n) ((List.finRange n).map Sum.inl)

def tightList (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (minCut : Finset (RootVertex n) → Finset (RootVertex n) → ℕ) :=
  ((rootEnumeration minCut D).1.image (fun S => readOld Sᶜ)).filter
    (fun X => 3 ≤ X.card ∧ X.card % 2 = 1 ∧ rootCapacity μ D X = D)

open scoped Classical
variable {E : Type} [Fintype E] {G : Multigraph (Fin n) E}
variable {μ : Sym2 (Fin n) → ℕ} (weights : ∀ p, μ p = (G.bundle p).card)
variable {D r : ℕ} (degrees : ∀ v, G.degree v ≤ D)
variable {minCut : Finset (RootVertex n) → Finset (RootVertex n) → ℕ} (oracle : RootMinimumCut μ D minCut)

include weights degrees oracle
theorem rootEnumeration_spec :
    (rootEnumeration minCut D).1 = LowCut.solutions (rootGraph G D) D (root n) ∧
    (rootEnumeration minCut D).2 ≤ 2*n*(LowCut.solutions (rootGraph G D) D (root n)).card := by
  have full : LowCut.visited (root n) ((List.finRange n).map Sum.inl) = univ := by
    ext x
    rcases x with v | ⟨⟩ <;> simp [LowCut.visited,root]
  simpa only [rootEnumeration,full,inter_univ,image_id',List.length_map,List.length_finRange] using
    LowCut.enumerate_spec (rootGraph G D) (rootMinimum_sound weights degrees oracle) D (root n) ((List.finRange n).map Sum.inl)

theorem tightList_spec (X : Finset (Fin n)) :
    X ∈ tightList μ D minCut ↔ 3 ≤ X.card ∧ G.Tight D X := by
  constructor
  · intro h
    obtain ⟨_,large,par,eq⟩ := mem_filter.mp h
    have odd : Odd X.card := Nat.odd_iff.mpr par
    exact ⟨large,(rootCapacity_eq_iff weights degrees odd).mp eq⟩
  · rintro ⟨large,tight⟩
    have eq := (rootCapacity_eq_iff weights degrees tight.1).mpr tight
    refine mem_filter.mpr ⟨?_,large,Nat.odd_iff.mp tight.1,eq⟩
    let T := X.map (Function.Embedding.inl : Fin n ↪ RootVertex n)
    have no : root n ∉ T := by simp [T,root]
    have read : readOld T = X := by ext v; simp [readOld,T]
    have cap : ((rootGraph G D).boundaryEdges Tᶜ).card ≤ D := by
      have inside := rootCut_eq weights degrees Tᶜ
      rw [← inside]
      simpa [rootCut,awayShore,mem_compl.mpr no,read] using eq.le
    refine mem_image.mpr ⟨Tᶜ,?_,by simpa using read⟩
    rw [(rootEnumeration_spec weights degrees oracle).1]
    exact mem_filter.mpr ⟨mem_univ _,mem_compl.mpr no,cap⟩

theorem tightList_budget (pos : 0 < D) (order : 7 ≤ n) (cap : G.MultiplicityLE r) (dense : r*n < 5*D) :
    (tightList μ D minCut).card ≤ 64*n^2 ∧ (rootEnumeration minCut D).2 ≤ 64*n^3 := by
  let H := rootGraph G D
  let cuts := LowCut.solutions H D (root n)
  have size : Fintype.card (RootVertex n) = n+1 := by simp [RootVertex]
  have low := LowCut.low_cut_count H (rootGraph_lowCut G degrees cap dense) pos (root n)
    (by change 8 ≤ Fintype.card (RootVertex n); omega)
  rw [size] at low
  have bound : cuts.card ≤ 32*n*n := by
    calc cuts.card ≤ 32*(n+1-5)*(n+1-6) := by
           convert! low using 1
           simp only [cuts,LowCut.solutions]
           congr! 7
         _ ≤ 32*n*n := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  obtain ⟨exactCuts,tests⟩ := rootEnumeration_spec weights degrees oracle
  constructor
  · apply le_trans (b := (rootEnumeration minCut D).1.card)
    · exact (card_filter_le ..).trans (card_image_le ..)
    rw [exactCuts]
    nlinarith only [bound]
  · calc _ ≤ 2*n*cuts.card := tests
         _ ≤ 2*n*(32*n*n) := Nat.mul_le_mul_left _ bound
         _ = 64*n^3 := by ring

end Overfull.V69.Algorithm
