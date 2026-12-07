import Overfull.V64SplitBundles
import Overfull.V64Obstructions
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp

/-! Erdős–Stone counting on the disjoint tight shores in Theorem 12.4. -/

namespace Overfull.V64

open Finset
open scoped Classical

/-- The cited edge-count form of the Erdős–Stone–Simonovits theorem. -/
def ErdosStoneSimonovitsTheorem : Prop :=
  ∀ (W : Type) [Fintype W] (F : SimpleGraph W) (t : ℕ), 2 ≤ t → F.chromaticNumber = t →
    ∀ η : ℝ, 0 < η → ∃ M : ℕ, ∀ (U : Type) [Fintype U] (H : SimpleGraph U),
      M ≤ Fintype.card U → F.Free H →
      2 * (H.edgeFinset.card : ℝ) ≤ (((t:ℝ)-2)/(t-1)+η) * (Fintype.card U)^2

namespace Multigraph

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E)

theorem inducedEdgeCount_le_support_card {r : ℕ} (cap : G.MultiplicityLE r) (X : Finset V) :
    G.inducedEdgeCount X ≤ r * (G.bundleSupport.induce (X : Set V)).edgeFinset.card := by
  let S := G.bundleSupport.edgeFinset.filter fun p => p.toFinset ⊆ X
  have maps (e : E) (he : e ∈ G.inducedEdges X) : G.unorderedEnds e ∈ S := by
    refine mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ((G.edge_mem_bundleSupport _).mpr
      ⟨e,G.mem_bundle_iff.mpr rfl⟩),?_⟩
    rw [unorderedEnds,Sym2.toFinset_mk_eq,insert_subset_iff,singleton_subset_iff]
    exact G.mem_inducedEdges.mp he
  have bound (p : Sym2 V) : ((G.inducedEdges X).filter fun e => G.unorderedEnds e = p).card ≤ r := by
    apply (card_le_card (show (G.inducedEdges X).filter (fun e => G.unorderedEnds e = p) ⊆ G.bundle p from
      fun _ h => G.mem_bundle_iff.mpr (mem_filter.mp h).2)).trans
    induction p using Sym2.inductionOn with
    | _ u v => simpa only [bundle_mk,multiplicity] using cap u v
  calc G.inducedEdgeCount X = _ := card_eq_sum_card_fiberwise maps
       _ ≤ ∑ _p ∈ S, r := sum_le_sum fun p _ => bound p
       _ = r * (G.bundleSupport.induce (X : Set V)).edgeFinset.card := by
         simp [S,G.bundleSupport.card_filter_edgeFinset_toFinset_subset,Nat.mul_comm]

end Multigraph

/-- Packing excludes the obstruction whenever the extremal bound applies to
the smallest shore. The additive error is absorbed in the order threshold. -/
theorem forbidden_excludes_tight (erdos : ErdosStoneSimonovitsTheorem)
    {W : Type} [Fintype W] (F : SimpleGraph W) {k t : ℕ} (ktwo : 2 ≤ k) (t2 : 2 ≤ t)
    (chrom : F.chromaticNumber = t) (ε : ℝ) (eps : 0 < ε) :
    ∃ N : ℕ, ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (r d : ℕ),
      0 < r → N ≤ G.order → G.MultiplicityLE r → F.Free G.bundleSupport →
      (((t:ℝ)-2)/(t-1)/k + ε)*r*G.order ≤ d →
      ¬ ∃ X : Fin k → Finset V, G.TightFamily d X := by
  let α : ℝ := ((t:ℝ)-2)/(t-1)
  let β := α/k + ε
  have nonneg : 0 ≤ α := div_nonneg (sub_nonneg.mpr (by exact_mod_cast t2)) (by
    have h : (2:ℝ) ≤ t := by exact_mod_cast t2
    linarith)
  have kR : (2:ℝ) ≤ k := by exact_mod_cast ktwo
  have kpos : (0:ℝ) < k := by linarith
  have βpos : 0 < β := add_pos_of_nonneg_of_pos (div_nonneg nonneg kpos.le) eps
  have αeps : 0 ≤ α+ε := by linarith
  obtain ⟨M,extremal⟩ := erdos W F t t2 chrom ε eps
  obtain ⟨N,hN⟩ := exists_nat_gt (max (M/β) (2*k*(α+ε)/ε))
  refine ⟨N,?_⟩
  intro V E _ _ G r d rp large cap free dense
  rintro ⟨X,fam⟩
  let _ : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  obtain ⟨i,_,least⟩ := exists_min_image (univ : Finset (Fin k)) (fun j => (X j).card) univ_nonempty
  let s := (X i).card
  have s3 : 3 ≤ s := (fam.1 i).1
  have ks : k*s ≤ G.order := by
    have p := packing_card_bound X ∅ fam.2 (fun j => disjoint_bot_right) (fun j => least j (mem_univ j))
    simpa [Multigraph.order,s] using p
  have tight := (fam.1 i).2.2
  have basic := G.twice_inducedEdgeCount_le cap (X i)
  have ds : d ≤ r*s := Nat.le_of_mul_le_mul_right (tight.ge.trans basic) (by change 0 < s-1; omega)
  have dsR : (d:ℝ) ≤ r*s := by exact_mod_cast ds
  have rpR : (0:ℝ) < r := by exact_mod_cast rp
  change β*r*G.order ≤ d at dense
  have lower : β*G.order ≤ s := (mul_le_mul_iff_right₀ rpR).mp (by nlinarith only [dense,dsR])
  have nR : (N:ℝ) ≤ G.order := by exact_mod_cast large
  have enough := (div_lt_iff₀ βpos).mp ((le_max_left _ _).trans_lt (hN.trans_le nR))
  have Mbound : M ≤ s := by exact_mod_cast (show (M:ℝ) ≤ s by linarith)
  have extB := extremal (X i) (G.bundleSupport.induce (X i : Set V)) (by simpa using Mbound) (fun h =>
    free (h.trans ⟨SimpleGraph.Copy.induce _ _⟩))
  simp only [Fintype.card_coe] at extB
  have copies := G.inducedEdgeCount_le_support_card cap (X i)
  have multBound : d*(s-1) ≤ r*(2*(G.bundleSupport.induce (X i : Set V)).edgeFinset.card) := by
    nlinarith only [tight, Nat.mul_le_mul_left 2 copies,show s = (X i).card from rfl]
  have natural : ((s-1 : ℕ):ℝ) = (s:ℝ)-1 := by rw [Nat.cast_sub (show 1 ≤ s by omega),Nat.cast_one]
  have realBound : (d:ℝ)*(s-1:ℝ) ≤ r*(2*((G.bundleSupport.induce (X i : Set V)).edgeFinset.card:ℝ)) := by
    rw [← natural]; exact_mod_cast multBound
  change 2*((G.bundleSupport.induce (X i : Set V)).edgeFinset.card:ℝ) ≤ (α+ε)*(s:ℝ)^2 at extB
  have sR : (3:ℝ) ≤ s := by exact_mod_cast s3
  have srpos : (0:ℝ) < s-1 := by linarith
  have quadratic : (s:ℝ)^2 ≤ (s+2)*(s-1) := by nlinarith only [sR]
  have finalBound : β*G.order ≤ (α+ε)*(s+2) := by
    apply (mul_le_mul_iff_right₀ srpos).mp
    apply (mul_le_mul_iff_right₀ rpR).mp
    nlinarith only [mul_le_mul_of_nonneg_right dense srpos.le,realBound,
      mul_le_mul_of_nonneg_left extB rpR.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left quadratic αeps) rpR.le]
  have ksR : (k:ℝ)*s ≤ G.order := by exact_mod_cast ks
  have excess := (div_lt_iff₀ eps).mp ((le_max_right _ _).trans_lt (hN.trans_le nR))
  have βeq : (k:ℝ)*β = α+k*ε := by dsimp [β]; field_simp
  have slack : ε*G.order ≤ ((k:ℝ)-1)*ε*G.order :=
    mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_right kR eps.le]) (Nat.cast_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_left finalBound kpos.le,
    mul_le_mul_of_nonneg_left ksR αeps,excess,slack,congrArg (·*(G.order:ℝ)) βeq]

end Overfull.V64
