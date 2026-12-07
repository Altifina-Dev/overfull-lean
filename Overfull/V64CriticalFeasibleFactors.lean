import Overfull.V64CriticalOverfullFactors
import Overfull.V64CriticalEndpointSwitch
import Overfull.V64CriticalClassSizes

/-! The spanning two-factor and the sizes of the remaining matchings for
a feasible critical multigraph with a tight full vertex set. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] (G : Multigraph V E)

private theorem choose_other {A : Type*} (S : Finset A) (large : 2 ≤ S.card) (a : A) :
    ∃ b ∈ S, b ≠ a := by
  by_contra! h
  have sub : S ⊆ {a} := fun i hi => mem_singleton.mpr (h i hi)
  have size := card_le_card sub
  simp at size
  omega

omit [Fintype V] in
private theorem eq_singleton_of_mem {S : Finset V} (one : S.card = 1) {v : V} (mem : v ∈ S) :
    S = {v} := by
  obtain ⟨w,hw⟩ := card_eq_one.mp one
  exact hw.trans (congrArg singleton (mem_singleton.mp (hw ▸ mem)).symm)

theorem Critical.two_near_perfect_at_deficient_endpoint {d : ℕ} (crit : G.Critical d)
    (full : G.Tight d univ) (e : E) {x y : V} (ends : G.Joins x y e) (deficient : G.degree y < d) :
    ∃ (c : ((univ : Finset E).erase e) → Fin d) (a b : Fin d),
      (G.onEdges (univ.erase e)).Proper c ∧ a ≠ b ∧
      G.uncoveredBy (deletionClass e c a) = {x} ∧ G.uncoveredBy (deletionClass e c b) = {y} := by
  have facts : x ≠ y ∧ G.Incident x e ∧ G.Incident y e := by
    rcases ends with h | h <;> have ne := G.loopless e <;> simp [h,Incident] at ne ⊢ <;> tauto
  obtain ⟨c,hc⟩ := crit.2.2.2 e
  obtain ⟨special,_,near⟩ := G.deletion_class_sizes_of_tight full e hc
  let S := univ.filter fun i => y ∈ G.uncoveredBy (deletionClass e c i)
  have many : 2 ≤ S.card := by
    have count := G.card_missing_classes e hc y
    have deg := G.deletion_degree_at e facts.2.2
    change 2 ≤ (univ.filter fun i => y ∈ G.uncoveredBy (deletionClass e c i)).card
    omega
  obtain ⟨a,ya,na⟩ := choose_other S many special
  have ay := (mem_filter.mp ya).2
  have singA := eq_singleton_of_mem (near a na) ay
  by_cases left : ∃ i ≠ special, x ∈ G.uncoveredBy (deletionClass e c i)
  · obtain ⟨i,ni,miss⟩ := left
    exact ⟨c,i,a,hc,fun eq => G.no_common_missing e crit.2.2.1 ends hc i miss (eq ▸ ay),
      eq_singleton_of_mem (near i ni) miss,singA⟩
  · obtain ⟨b,xb⟩ := crit.missing_at_endpoint G e hc facts.2.1
    have bs : b = special := by by_contra ne; exact left ⟨b,ne,xb⟩
    subst b
    obtain ⟨g,yg,ga⟩ := choose_other S many a
    have gy := (mem_filter.mp yg).2
    have gs : g ≠ special := fun eq => G.no_common_missing e crit.2.2.1 ends hc special xb (eq ▸ gy)
    obtain ⟨c',proper,sx,sy⟩ := G.switch_near_perfect e crit.2.2.1 facts.1 ends hc na ga gs singA xb
      (eq_singleton_of_mem (near g gs) gy)
    exact ⟨c',special,g,proper,gs.symm,sx,sy⟩

theorem Critical.twoFactor_feasible {d : ℕ} (crit : G.Critical d) (dp : 0 < d) (large : 2 ≤ G.order)
    (full : G.Tight d univ) (df : G.deficiency d = d) :
    ∃ (F : Finset E) (M : Fin (d-2) → Finset E), G.TwoFactorWithOneOddCycle F ∧ G.PartitionsComplement F M ∧
      ∃ j, (G.uncoveredBy (M j)).card = 3 ∧ ∀ i ≠ j, (G.uncoveredBy (M i)).card = 1 := by
  have low : ∃ v, G.degree v < d := by
    by_contra! h
    have zero : G.deficiency d = 0 := sum_eq_zero fun v _ => Nat.sub_eq_zero_of_le (h v)
    omega
  obtain ⟨y,hy⟩ := low
  have proper : ({y} : Finset V) ≠ univ := by
    intro eq
    have count := congrArg Finset.card eq
    simp only [card_singleton,card_univ] at count
    change 2 ≤ Fintype.card V at large
    omega
  obtain ⟨e,he⟩ := crit.1.2 {y} (singleton_nonempty _) proper
  obtain ⟨v,hv,inc⟩ := he.1
  have eq : v = y := mem_singleton.mp hv
  subst v
  obtain ⟨x,ends⟩ : ∃ x, G.Joins x y e := by
    rcases inc with h | h
    · exact ⟨(G.ends e).2,Or.inr (Prod.ext h.symm rfl)⟩
    · exact ⟨(G.ends e).1,Or.inl (Prod.ext rfl h.symm)⟩
  obtain ⟨c,a,b,hc,ab,xa,yb⟩ := crit.two_near_perfect_at_deficient_endpoint G full e ends hy
  let A := deletionClass e c a
  let B := deletionClass e c b
  let F := insert e (A ∪ B)
  have factor : G.TwoFactorWithOneOddCycle F := by
    rcases ends with h | h
    · exact G.twoFactor_of_almost_perfect e (G.deletionClass_matching e hc a) (G.deletionClass_matching e hc b)
        (deletionClass_disjoint e c ab) (deleted_not_mem_class e c a) (deleted_not_mem_class e c b)
        (congrArg Prod.fst h ▸ xa) (congrArg Prod.snd h ▸ yb)
    · rw [show F = insert e (B ∪ A) by simp only [F,union_comm]]
      exact G.twoFactor_of_almost_perfect e (G.deletionClass_matching e hc b) (G.deletionClass_matching e hc a)
        (deletionClass_disjoint e c ab.symm) (deleted_not_mem_class e c b) (deleted_not_mem_class e c a)
        (congrArg Prod.fst h ▸ yb) (congrArg Prod.snd h ▸ xa)
  obtain ⟨M,idx,partition,classes⟩ := G.partition_from_deletion e c hc a b ab
  obtain ⟨s,s3,others⟩ := G.deletion_class_sizes_of_tight full e hc
  have sa : s ≠ a := by rintro rfl; simp [xa] at s3
  have sb : s ≠ b := by rintro rfl; simp [yb] at s3
  let z : ((univ.erase a).erase b) := ⟨s,mem_erase.mpr ⟨sb,mem_erase.mpr ⟨sa,mem_univ _⟩⟩⟩
  refine ⟨F,M,factor,partition,idx.symm z,?_,?_⟩
  · rw [classes,Equiv.apply_symm_apply]
    exact s3
  · intro i ne
    rw [classes]
    exact others _ (fun eq => ne (idx.eq_symm_apply.mpr (Subtype.ext eq)))

end Overfull.V64.Multigraph
