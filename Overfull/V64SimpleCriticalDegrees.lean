import Overfull.V64SimpleCriticalFibers

/-! The three deficient vertices of a simple feasible critical multigraph,
their independence, and the degree list of Corollary 12.1(4). -/

namespace Overfull.V64.Multigraph

open Finset OutsideAttachments
open scoped Classical

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
variable {G : Multigraph V E} {R : Multigraph PetersenVertex F} {d : ℕ} {z : PetersenVertex}

/-- The degree parameter and the three vertices in the specified order. -/
def HasSimpleCriticalDegrees (G : Multigraph V E) (d a : ℕ) : Prop :=
  ∃ x y w : V, x ≠ y ∧ x ≠ w ∧ y ≠ w ∧
    G.multiplicity x y = 0 ∧ G.multiplicity x w = 0 ∧ G.multiplicity y w = 0 ∧
    G.degree x = a ∧ G.degree y = d+1-a ∧ G.degree w = d-1 ∧
    ∀ v, G.degree v < d ↔ v = x ∨ v = y ∨ v = w

private theorem three_indices : ∀ i j : Fin 3, j = i ∨ j = i+1 ∨ j = i+2 := by decide
private theorem distinct_indices : ∀ i : Fin 3, i ≠ i+1 ∧ i ≠ i+2 ∧ i+1 ≠ i+2 := by decide

private theorem unique_nonzero_of_sum_one {A : Type*} {B : Finset A} {δ : A → ℕ}
    (one : ∑ v ∈ B, δ v = 1) : ∃ v ∈ B, δ v = 1 ∧ ∀ u ∈ B, u ≠ v → δ u = 0 := by
  obtain ⟨v,hv,pos⟩ : ∃ v ∈ B, 0 < δ v := by
    by_contra! h
    have H := sum_eq_zero fun i (hi : i ∈ B) => Nat.eq_zero_of_le_zero (h i hi)
    omega
  have he := sum_erase_add B δ hv
  rw [one] at he
  refine ⟨v,hv,by omega,?_⟩
  intro u hu ne
  have low := single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,hu⟩)
  omega

theorem OutsideQuotient.simple_critical_degrees (Q : OutsideQuotient G (R := R) d univ z)
    (obs : PetersenObstruction R d) (simple : G.MultiplicityLE 1) (f : G.Feasible d) (large : 6 < d) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ (d+1)/2 ∧ G.HasSimpleCriticalDegrees d a := by
  let δ (v : V) := d-G.degree v
  let p := neighbor z
  let μ (i : Fin 3) := R.multiplicity z (p i)
  have μpos (i : Fin 3) : 0 < μ i := (obs.2.2.1 _ _).mpr ((neighbors_eq _ _).mpr ⟨i,rfl⟩)
  have sumμ : ∑ i, μ i = d := petersen_neighbor_bundle_sum obs z
  obtain ⟨⟨one,oneμ⟩,outside⟩ := simple_deleted_bundles obs large Q.five Q.away (Q.simple_singletons simple)
  have pick (i : Fin 3) :
      ∃ v : V, Q.project v = p i ∧ δ v = μ i ∧ ∀ u, Q.project u = p i → u ≠ v → δ u = 0 := by
    have sum := Q.fiber_deficiency f obs (neighbor_ne z i)
    by_cases h : p i ∈ Q.singles
    · obtain ⟨v,hv⟩ := Q.single _ h
      have pv := mem_vertexFiber.mp (hv ▸ mem_singleton_self v)
      refine ⟨v,pv,?_,?_⟩
      · change ∑ u ∈ vertexFiber Q.project (p i), δ u = μ i at sum
        simpa [hv] using sum
      · intro u hu ne
        exact (ne (mem_singleton.mp (hv ▸ mem_vertexFiber.mpr hu))).elim
    · have hμ : μ i = 1 := outside i h
      change ∑ u ∈ vertexFiber Q.project (p i), δ u = μ i at sum
      obtain ⟨v,hv,value,rest⟩ := unique_nonzero_of_sum_one (sum.trans hμ)
      exact ⟨v,mem_vertexFiber.mp hv,value.trans hμ.symm,fun u hu => rest u (mem_vertexFiber.mpr hu)⟩
  choose v project delta others using pick
  have inj : Function.Injective v := fun i j eq => neighbor_injective z
    ((project i).symm.trans ((congrArg Q.project eq).trans (project j)))
  have eqd (i : Fin 3) : G.degree (v i)+μ i = d := by
    have le := f.1 (v i)
    have h := delta i
    change d-G.degree (v i) = μ i at h
    omega
  have deficient (u : V) : G.degree u < d ↔ ∃ i, u = v i := by
    constructor
    · intro low
      have inFiber : u ∈ vertexFiber Q.project (Q.project u) := mem_vertexFiber.mpr rfl
      have le := single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) inFiber
      have sum := Q.fiber_deficiency f obs (Q.no_deleted_image u)
      have pos : 0 < R.multiplicity z (Q.project u) := by
        change ∑ v ∈ vertexFiber Q.project (Q.project u), δ v = _ at sum
        rw [sum] at le
        exact lt_of_lt_of_le (Nat.sub_pos_of_lt low) le
      obtain ⟨i,hi⟩ := (neighbors_eq z _).mp ((obs.2.2.1 _ _).mp pos)
      refine ⟨i,?_⟩
      by_contra ne
      exact (Nat.sub_pos_of_lt low).ne' (others i u hi ne)
    · rintro ⟨i,rfl⟩
      have := eqd i
      have := μpos i
      omega
  have independent (i j : Fin 3) (ij : i ≠ j) : G.multiplicity (v i) (v j) = 0 := by
    have ne : Q.project (v i) ≠ Q.project (v j) := by rw [project,project]; exact (neighbor_injective z).ne ij
    have cap := Q.bundle_bound ne
    rw [project,project] at cap
    exact Nat.eq_zero_of_not_pos fun pos => neighbors_independent z i j ((obs.2.2.1 _ _).mp (pos.trans_le cap))
  have perms (i : Fin 3) : μ i + μ (i+1) + μ (i+2) = d := by
    rw [← sumμ,Fin.sum_univ_three]
    fin_cases i <;> simp <;> omega
  have lower (i : Fin 3) : 2 ≤ G.degree (v i) := by
    have := eqd i
    have := perms i
    have := μpos (i+1)
    have := μpos (i+2)
    omega
  have oneD : G.degree (v one) = d-1 := by
    have := eqd one
    change μ one = 1 at oneμ
    omega
  have ds : G.degree (v (one+1))+G.degree (v (one+2)) = d+1 := by
    have := eqd (one+1)
    have := eqd (one+2)
    have := perms one
    change μ one = 1 at oneμ
    omega
  obtain ⟨j,k,jk,jo,ko,ordered,ds',exhaust⟩ :
      ∃ j k : Fin 3, j ≠ k ∧ j ≠ one ∧ k ≠ one ∧ G.degree (v j) ≤ G.degree (v k) ∧
        G.degree (v j)+G.degree (v k) = d+1 ∧ ∀ i, i = j ∨ i = k ∨ i = one := by
    obtain ⟨o1,o2,diff⟩ := distinct_indices one
    by_cases le : G.degree (v (one+1)) ≤ G.degree (v (one+2))
    · exact ⟨one+1,one+2,diff,o1.symm,o2.symm,le,ds,fun i => by have := three_indices one i; tauto⟩
    · exact ⟨one+2,one+1,diff.symm,o2.symm,o1.symm,by omega,by omega,fun i => by have := three_indices one i; tauto⟩
  refine ⟨G.degree (v j),lower j,by omega,v j,v k,v one,inj.ne jk,inj.ne jo,inj.ne ko,
    independent _ _ jk,independent _ _ jo,independent _ _ ko,rfl,by omega,oneD,?_⟩
  intro u
  rw [deficient]
  constructor
  · rintro ⟨i,rfl⟩
    rcases exhaust i with rfl | rfl | rfl <;> tauto
  · rintro (rfl | rfl | rfl)
    · exact ⟨j,rfl⟩
    · exact ⟨k,rfl⟩
    · exact ⟨one,rfl⟩

end Overfull.V64.Multigraph
