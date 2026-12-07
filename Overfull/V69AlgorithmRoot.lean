import Overfull.V69AlgorithmWeights
import Overfull.V64CompletionOldCuts

/-! The deficiency-root graph and its binary separation oracle.
Only the proof uses the individual missing incidences. -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64

abbrev RootVertex (n : ℕ) := Fin n ⊕ Unit

def root (n : ℕ) : RootVertex n := .inr ()

def readOld {n : ℕ} (S : Finset (RootVertex n)) : Finset (Fin n) := univ.filter fun v => Sum.inl v ∈ S

def awayShore {n : ℕ} (S : Finset (RootVertex n)) := if root n ∈ S then Sᶜ else S

def rootCut {n : ℕ} (μ : Sym2 (Fin n) → ℕ) (D : ℕ) (S : Finset (RootVertex n)) :=
  rootCapacity μ D (readOld (awayShore S))

def RootMinimumCut {n : ℕ} (μ : Sym2 (Fin n) → ℕ) (D : ℕ)
    (minCut : Finset (RootVertex n) → Finset (RootVertex n) → ℕ) : Prop :=
  ∀ L R, L.Nonempty → R.Nonempty → Disjoint L R →
    (∃ S, L ⊆ S ∧ Disjoint R S ∧ rootCut μ D S = minCut L R) ∧
    ∀ S, L ⊆ S → Disjoint R S → minCut L R ≤ rootCut μ D S

variable {n : ℕ} {E : Type} [Fintype E] (G : Multigraph (Fin n) E)

noncomputable abbrev rootGraph (D : ℕ) :=
  completion G D (fun _ => ()) (Empty.elim : Empty → Unit × Unit) (fun o => o.elim)

open scoped Classical

theorem rootGraph_old {D : ℕ} (u v : Fin n) :
    (rootGraph G D).multiplicity (.inl u) (.inl v) = G.multiplicity u v := by
  let H := rootGraph G D
  have eq : H.parallelEdges (.inl u) (.inl v) = (G.parallelEdges u v).map (oldCopy G D Empty) := by
    ext e
    rcases e with e | o | m
    · simp [H,Multigraph.parallelEdges,Multigraph.Joins,completion,oldCopy,Prod.ext_iff]
    · exact o.elim
    · simp [H,Multigraph.parallelEdges,Multigraph.Joins,completion,oldCopy,Prod.ext_iff]
  exact (congrArg card eq).trans (card_map ..)

theorem rootGraph_lowCut {D r : ℕ} (degrees : ∀ v, G.degree v ≤ D) (cap : G.MultiplicityLE r)
    (dense : r*n < 5*D) : LowCut.Hypotheses (rootGraph G D) D r := by
  refine Or.inr ⟨root n,?_,?_,?_⟩
  · rintro (v|⟨⟩) hv
    · exact completion_degree_old G D _ _ _ v (degrees v)
    · exact (hv rfl).elim
  · rintro (u|⟨⟩) (v|⟨⟩) hu hv
    · exact (rootGraph_old G u v).trans_le (cap u v)
    all_goals first | exact (hu rfl).elim | exact (hv rfl).elim
  · simpa [rootGraph] using dense

variable {G} {μ : Sym2 (Fin n) → ℕ} (weights : ∀ p, μ p = (G.bundle p).card)

include weights
theorem rootCut_eq {D : ℕ} (degrees : ∀ v, G.degree v ≤ D) (S : Finset (RootVertex n)) :
    rootCut μ D S = ((rootGraph G D).boundaryEdges S).card := by
  let T := awayShore S
  have no : root n ∉ T := by by_cases h : root n ∈ S <;> simp [T,awayShore,h]
  have new : newPart T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨⟩ h
    exact no (mem_newPart.mp h)
  have old : oldPart T = readOld T := by ext v; simp [readOld,mem_oldPart]
  have same : (rootGraph G D).boundaryEdges T = (rootGraph G D).boundaryEdges S := by
    by_cases h : root n ∈ S
    · rw [show T = Sᶜ by simp [T,awayShore,h]]
      convert! (rootGraph G D).boundaryEdges_compl S using 1
      congr! 6
    · rw [show T = S by simp [T,awayShore,h]]
  have phys := completion_boundary_old G D (fun _ => ()) Empty.elim (fun o => o.elim) T new
  change ((rootGraph G D).boundaryEdges T).card = _ at phys
  rw [old,same] at phys
  change rootCapacity μ D (readOld T) = _
  have identity := G.shorePotential_add D degrees (readOld T)
  have binary := rootCapacity_identity weights D degrees (readOld T)
  omega

theorem rootMinimum_sound {D : ℕ} (degrees : ∀ v, G.degree v ≤ D)
    {minCut : Finset (RootVertex n) → Finset (RootVertex n) → ℕ} (oracle : RootMinimumCut μ D minCut) :
    LowCut.MinimumCut (rootGraph G D) minCut := by
  intro L R hl hr apart
  simpa only [rootCut_eq weights degrees] using oracle L R hl hr apart

end Overfull.V69.Algorithm
