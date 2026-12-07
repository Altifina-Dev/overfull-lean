import Overfull.V64ForbiddenDensity
import Overfull.V64BoundaryAlternative

/-! The two coloring criteria of Theorem 12.4. The only extremal input is
the cited Erdős–Stone–Simonovits bound for finite simple graphs. -/

namespace Overfull.V64

open Finset
open scoped Classical

private theorem forbidden_range {k t : ℕ} (kp : 2 ≤ k) (tk : k+2 ≤ t)
    {ε : ℝ} (eps : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      1 ≤ ((k:ℝ)+1-c) * (((t:ℝ)-2)/(t-1)/k + ε) := by
  let c := min (1/2 : ℝ) ε
  let α : ℝ := ((t:ℝ)-2)/(t-1)
  have kR : (2:ℝ) ≤ k := by exact_mod_cast kp
  have tR : (k:ℝ)+2 ≤ t := by exact_mod_cast tk
  have kpos : (0:ℝ) < k := by linarith
  have tpos : (0:ℝ) < t-1 := by linarith
  have cp : 0 < c := lt_min (by norm_num) eps
  have small : c ≤ 1/2 := min_le_left _ _
  have small' : c ≤ ε := min_le_right _ _
  have alpha : α ≤ 1 := (div_le_iff₀ tpos).mpr (by linarith)
  have a : α/k ≤ 1 := (div_le_iff₀ kpos).mpr (by linarith)
  have main : 1 ≤ ((k:ℝ)+1)*(α/k) := by
    change 1 ≤ ((k:ℝ)+1)*(((t:ℝ)-2)/(t-1)/k)
    rw [← mul_div_assoc,le_div_iff₀ kpos,← mul_div_assoc,le_div_iff₀ tpos]
    nlinarith
  refine ⟨c,cp,by linarith,?_⟩
  change 1 ≤ ((k:ℝ)+1-c)*(α/k+ε)
  nlinarith only [main,mul_le_mul_of_nonneg_left a cp.le,small',
    mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ k+1-c by linarith) eps.le]

private theorem forbidden_colorable (erdos : ErdosStoneSimonovitsTheorem)
    (edmonds : EdmondsMatchingPolytopeTheorem) (ten : PlantholtTipnisTen)
    {W : Type} [Fintype W] (F : SimpleGraph W) {k t : ℕ} (kval : k = 4 ∨ k = 5)
    (tk : k+2 ≤ t) (chrom : F.chromaticNumber = t) {ε : ℝ} (eps : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (r d : ℕ),
      0 < r → N ≤ G.order → G.Feasible d → G.MultiplicityLE r → F.Free G.bundleSupport →
      (((t:ℝ)-2)/(t-1)/k + ε)*r*G.order ≤ d → (k = 5 → G.Regular d) → G.Colorable d := by
  have kp : 2 ≤ k := by omega
  obtain ⟨c,cp,c1,coef⟩ := forbidden_range kp tk eps
  obtain ⟨A,exclude⟩ := forbidden_excludes_tight erdos F kp (by omega) chrom ε eps
  obtain ⟨M,_,regular⟩ := regular_structure_of_edmonds edmonds ten c cp c1
  obtain ⟨L,irregular⟩ := four_old_of_edmonds edmonds ten c cp c1
  refine ⟨max (max (5*L) (M+1)) A,by omega,?_⟩
  intro V E _ _ G r d rp large f cap free dense reg
  have rn : (0:ℝ) < r*G.order := mul_pos (by exact_mod_cast rp)
      (by exact_mod_cast (show 0 < G.order by omega))
  have kR : (2:ℝ) ≤ k := by exact_mod_cast kp
  have pos : 0 < (k:ℝ)+1-c := by linarith
  have range : (r:ℝ)*G.order ≤ ((k:ℝ)+1-c)*d := by
    nlinarith only [mul_le_mul_of_nonneg_right coef rn.le,
      mul_le_mul_of_nonneg_left dense pos.le]
  have dpR : (0:ℝ) < d := by
    by_contra! h
    linarith only [mul_nonpos_of_nonneg_of_nonpos pos.le h,range,rn]
  have dp : 0 < d := by exact_mod_cast dpR
  by_contra bad
  apply exclude _ _ G r d rp (by omega) cap free dense
  rcases kval with rfl | rfl
  · norm_num at range
    have nd : 5*L ≤ G.order := by omega
    have realN : (5:ℝ)*L ≤ G.order := by exact_mod_cast nd
    have bigR : (L:ℝ)*r ≤ d := by
      nlinarith only [mul_le_mul_of_nonneg_left realN (Nat.cast_nonneg r),range,mul_nonneg cp.le dpR.le]
    have big : L*r ≤ d := by exact_mod_cast bigR
    obtain ⟨⟨X,_,family,_⟩,_,_⟩ := irregular d r rp dp big V E G f cap bad range
    exact ⟨X,family⟩
  · norm_num at range
    obtain ⟨X,family,_,_⟩ := regular d r rp V E G (show M ≤ G.order by omega)
      dp f cap bad (reg rfl) range
    exact ⟨X,family⟩

/-- **Theorem 12.4(1,2)**, with one order threshold for both characterizations. -/
theorem forbidden_coloring_criteria (erdos : ErdosStoneSimonovitsTheorem)
    (edmonds : EdmondsMatchingPolytopeTheorem) (ten : PlantholtTipnisTen)
    {W : Type} [Fintype W] (F : SimpleGraph W) {t : ℕ} (t6 : 6 ≤ t)
    (chrom : F.chromaticNumber = t) {ε : ℝ} (eps : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (r : ℕ),
      0 < r → N ≤ G.order → G.MultiplicityLE r → F.Free G.bundleSupport →
      (((((t:ℝ)-2)/(4*(t-1)) + ε)*r*G.order ≤ G.maxDegree) →
        (G.chromaticIndex = G.maxDegree ↔ G.NoOverfull G.maxDegree)) ∧
      (7 ≤ t → G.Regular G.maxDegree → ((((t:ℝ)-2)/(5*(t-1)) + ε)*r*G.order ≤ G.maxDegree) →
        (G.OneFactorization G.maxDegree ↔ G.NoOverfull G.maxDegree)) := by
  obtain ⟨N,Np,general⟩ := forbidden_colorable erdos edmonds ten F (k := 4) (Or.inl rfl) t6 chrom eps
  have regular : ∃ M : ℕ, ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (r : ℕ),
      7 ≤ t → 0 < r → M ≤ G.order → G.Feasible G.maxDegree → G.MultiplicityLE r → F.Free G.bundleSupport →
      (((t:ℝ)-2)/(t-1)/5 + ε)*r*G.order ≤ G.maxDegree → G.Regular G.maxDegree → G.Colorable G.maxDegree := by
    by_cases h : 7 ≤ t
    · obtain ⟨M,_,H⟩ := forbidden_colorable erdos edmonds ten F (k := 5) (Or.inr rfl) h chrom eps
      exact ⟨M,fun V E _ _ G r _ rp size f cap free dense reg =>
        H V E G r G.maxDegree rp size f cap free dense (fun _ => reg)⟩
    · exact ⟨0,fun _ _ _ _ _ _ ht => (h ht).elim⟩
  obtain ⟨M,H⟩ := regular
  refine ⟨max M N,by omega,?_⟩
  intro V E _ _ G r rp size cap free
  constructor
  · intro dense
    rw [G.chromaticIndex_eq_maxDegree_iff]
    refine ⟨G.noOverfull_of_colorable,fun no => general V E G r G.maxDegree rp (by omega)
      ⟨G.degree_le_maxDegree,no⟩ cap free ?_ (by intro h; omega)⟩
    simpa only [Nat.cast_ofNat,div_div,mul_comm (4:ℝ)] using dense
  · intro t7 reg dense
    rw [← G.colorable_iff_oneFactorization_of_regular reg]
    refine ⟨G.noOverfull_of_colorable,fun no => H V E G r t7 rp (by omega)
      ⟨G.degree_le_maxDegree,no⟩ cap free ?_ reg⟩
    simpa only [div_div,mul_comm (5:ℝ)] using dense

end Overfull.V64
