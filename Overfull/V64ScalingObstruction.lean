import Overfull.V64BoundaryAlternative
import Overfull.V64ApplicationsPetersen
import Overfull.V64SheetDegrees

/-! A consequence of the regular and four-old obstruction theorems.
In a double replication every quotient bundle is even, including the
bundles at a deleted vertex of the represented regular Petersen graph. -/

namespace Overfull.V64
namespace Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype E] (G : Multigraph V E)

def HasTightPetersenQuotient (d : ℕ) : Prop :=
  ∃ (k b : ℕ) (U : Finset V) (X : Fin k → Finset V)
    (R : Multigraph PetersenVertex (Fin b)) (z : Option PetersenVertex),
    (∀ i, G.Tight d (X i)) ∧ PetersenObstruction R d ∧ G.PetersenQuotient U X R z

theorem HasTightPetersenQuotient.odd_replication {d t : ℕ}
    (h : G.HasTightPetersenQuotient d) (odd : Odd t) :
    ¬ (G.parallelCopies t).Colorable (t*d) := by
  obtain ⟨k,b,U,X,R,z,tight,obs,Q⟩ := h
  exact Q.odd_replication_not_colorable tight obs odd

theorem double_has_no_tightPetersenQuotient (d : ℕ) :
    ¬ (G.parallelCopies 2).HasTightPetersenQuotient (2*d) := by
  rintro ⟨k,b,U,X,R,z,_,obs,π,labels,_,_,pairs⟩
  have represented (u v : PetersenVertex) (hu : some u ≠ z) (hv : some v ≠ z) :
      Even (R.multiplicity u v) := by
    by_cases ne : u = v
    · subst v
      simp [R.multiplicity_self]
    have eq : ((G.parallelCopies 2).quotientBundle U π u v).card = R.multiplicity u v := by
      convert pairs u v ne hu hv using 1
      unfold quotientBundle
      congr 3
    rw [← eq, G.quotientBundle_parallelCopies]
    exact ⟨_,two_mul _⟩
  have symmetric (u v : PetersenVertex) : R.multiplicity u v = R.multiplicity v u := by
    apply congrArg Finset.card
    ext e
    simp only [parallelEdges, mem_filter, mem_univ, true_and, Joins]
    exact or_comm
  have evenBundle (u v : PetersenVertex) : Even (R.multiplicity u v) := by
    cases z with
    | none => exact represented u v (by simp) (by simp)
    | some z =>
      have atZ (a : PetersenVertex) (ha : a ≠ z) : Even (R.multiplicity a z) := by
        have row := WeightedPartition.sum_multiplicity R a
        rw [← sum_erase_add _ _ (mem_univ z),obs.2.1 a] at row
        have evenRest : Even (∑ x ∈ univ.erase z, R.multiplicity a x) :=
          Finset.even_sum _ fun x hx => represented a x (by simpa using ha)
            (fun h => (mem_erase.mp hx).1 (Option.some.inj h))
        obtain ⟨l,hl⟩ := evenRest
        exact ⟨d-l,by omega⟩
      by_cases hu : u = z
      · subst u
        by_cases hv : v = z
        · subst v
          simp [R.multiplicity_self]
        · rw [symmetric]
          exact atZ v hv
      · by_cases hv : v = z
        · subst v
          exact atZ u hu
        · exact represented u v (by simpa using hu) (by simpa using hv)
  obtain ⟨C,_,odd⟩ := obs.2.2.2
  obtain ⟨l,hl⟩ := Finset.even_sum (s := univ) _ (fun i _ => evenBundle (C i) (C (i+1)))
  obtain ⟨m,hm⟩ := odd
  omega

/-- Either of the density ranges in Theorem 12.3. -/
def ScalingRange [Fintype V] (c : ℝ) (r d : ℕ) : Prop :=
  (r:ℝ)*G.order ≤ (5-c)*d ∨
    G.Regular d ∧ Even G.order ∧ (r:ℝ)*G.order ≤ (6-c)*d

theorem scalingRange_parallelCopies [Fintype V] {c : ℝ} {r d : ℕ} (t : ℕ)
    (range : G.ScalingRange c r d) : (G.parallelCopies t).ScalingRange c (t*r) (t*d) := by
  have scale (a : ℝ) (h : (r:ℝ)*G.order ≤ a*d) :
      ((t*r : ℕ):ℝ)*(G.parallelCopies t).order ≤ a*(t*d : ℕ) := by
    simp only [Nat.cast_mul]
    change (t:ℝ)*r*G.order ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg t)]
  rcases range with h | ⟨reg,even,h⟩
  · exact Or.inl (scale _ h)
  · exact Or.inr ⟨fun v => by rw [degree_parallelCopies,reg v],even,scale _ h⟩

end Multigraph

/-- The portion of the two structure theorems needed for odd replication. -/
theorem scaling_obstruction_of_edmonds (edmonds : EdmondsMatchingPolytopeTheorem)
    (ten : PlantholtTipnisTen) (c : ℝ) (cp : 0 < c) (c1 : c < 1) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E)
      (r d : ℕ), 0 < r → 0 < d → n₀ ≤ G.order → G.Feasible d → G.MultiplicityLE r →
      ¬ G.Colorable d → G.ScalingRange c r d → G.HasTightPetersenQuotient d := by
  obtain ⟨M,_,regular⟩ := regular_structure_of_edmonds edmonds ten c cp c1
  obtain ⟨L,irregular⟩ := four_old_of_edmonds edmonds ten c cp c1
  refine ⟨max (M+1) (5*L),by omega,?_⟩
  intro V E _ _ G r d rp dp large feasible cap bad range
  rcases range with dense | ⟨reg,_,dense⟩
  · have size : 5*L ≤ G.order := by omega
    have largeR : (5:ℝ)*L ≤ G.order := by exact_mod_cast size
    have hr : L*r ≤ d := by
      have le := mul_le_mul_of_nonneg_left largeR (Nat.cast_nonneg r)
      have : (L:ℝ)*r ≤ d := by nlinarith only [le,dense,mul_nonneg cp.le (Nat.cast_nonneg d)]
      exact_mod_cast this
    obtain ⟨⟨X,U,fam,desc⟩,_,_⟩ := irregular d r rp dp hr V E G feasible cap bad dense
    obtain ⟨b,R,z,obs,Q⟩ := desc.2.2.2.2
    exact ⟨4,b,U,X,R,some z,fun i => (fam.1 i).2,obs,Q⟩
  · obtain ⟨X,fam,_,_,b,R,obs,Q⟩ := regular d r rp V E G (show M ≤ G.order by omega)
      dp feasible cap bad reg dense
    exact ⟨5,b,Finset.univ,X,R,none,fun i => (fam.1 i).2,obs,Q⟩

end Overfull.V64
