import Overfull.V64ApplicationsScaling
import Overfull.V64ApplicationsTransport
import Overfull.V64PetersenMatchingWeights

/-! Transporting colorings through Petersen quotients and odd replication. -/

namespace Overfull.V64

open Finset
open scoped Classical

namespace Multigraph

variable {V E F W : Type*} (G : Multigraph V E) [Fintype E]

theorem colorable_inducedOn {d : ℕ} (colorable : G.Colorable d) (U : Finset V) :
    (G.inducedOn U).Colorable d := by
  obtain ⟨c, hc⟩ := colorable
  refine ⟨fun e => c e.val, ?_⟩
  intro v e f he hf same
  exact Subtype.ext (hc ((G.incident_inducedOn_iff v e).mp he)
    ((G.incident_inducedOn_iff v f).mp hf) same)

theorem multiplicity_self (v : V) : G.multiplicity v v = 0 := by
  classical
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  have pair : G.ends e = (v,v) := by simpa [parallelEdges, Joins] using he
  exact G.loopless e ((congrArg Prod.fst pair).trans (congrArg Prod.snd pair).symm)

/-- View a set of vertices in an induced subgraph as a set in the host. -/
noncomputable def originalVertices (U : Finset V) (Y : Finset U) : Finset V :=
  Y.map (Function.Embedding.subtype (· ∈ U))

theorem originalVertices_card (U : Finset V) (Y : Finset U) :
    (originalVertices U Y).card = Y.card := card_map _

theorem mem_originalVertices {U : Finset V} {Y : Finset U} {u : U} :
    u.val ∈ originalVertices U Y ↔ u ∈ Y := by
  constructor
  · intro h
    obtain ⟨v,hv,eq⟩ := mem_map.mp h
    exact (Subtype.ext eq : v = u) ▸ hv
  · intro h
    exact mem_map.mpr ⟨u,h,rfl⟩

theorem originalVertices_subset (U : Finset V) (Y : Finset U) : originalVertices U Y ⊆ U := by
  intro x hx
  obtain ⟨v, _, rfl⟩ := mem_map.mp hx
  exact v.property

theorem originalVertices_fiber (U : Finset V) (π : U → W) (w : W) :
    originalVertices U (vertexFiber π w) =
      U.filter fun v => ∃ h : v ∈ U, π ⟨v,h⟩ = w := by
  ext v
  constructor
  · intro hv
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    exact mem_filter.mpr ⟨y.property,y.property,mem_vertexFiber.mp hy⟩
  · intro hv
    obtain ⟨_,h,hy⟩ := mem_filter.mp hv
    exact mem_map.mpr ⟨⟨v,h⟩,mem_vertexFiber.mpr hy,rfl⟩

theorem inducedEdgeCount_inducedOn (U : Finset V) (Y : Finset U) :
    (G.inducedOn U).inducedEdgeCount Y = G.inducedEdgeCount (originalVertices U Y) := by
  classical
  let H := G.inducedOn U
  have internal (e : G.inducedEdges U) : e ∈ H.inducedEdges Y ↔
      e.val ∈ G.inducedEdges (originalVertices U Y) := by
    rw [H.mem_inducedEdges, G.mem_inducedEdges]
    exact and_congr (mem_originalVertices (u := (H.ends e).1)).symm
      (mem_originalVertices (u := (H.ends e).2)).symm
  apply card_bij (fun (e : G.inducedEdges U) _ => e.val)
  · exact fun _ he => (internal _).mp he
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · intro e he
    have ends := G.mem_inducedEdges.mp he
    have inU := G.mem_inducedEdges.mpr
      ⟨originalVertices_subset U Y ends.1, originalVertices_subset U Y ends.2⟩
    exact ⟨⟨e,inU⟩, (internal _).mpr he,rfl⟩

theorem tight_inducedOn {U : Finset V} (Y : Finset U) {d : ℕ}
    (tight : G.Tight d (originalVertices U Y)) : (G.inducedOn U).Tight d Y := by
  obtain ⟨odd, full⟩ := tight
  rw [originalVertices_card] at odd full
  exact ⟨odd, (congrArg (2*·) (G.inducedEdgeCount_inducedOn U Y)).trans full⟩

/-- Unordered bundle of surviving labels between specified quotient vertices. -/
noncomputable def quotientBundle (U : Finset V) (π : U → W) (u v : W) : Finset E :=
  (G.inducedEdges U).filter fun e =>
    ∃ (h₁ : (G.ends e).1 ∈ U) (h₂ : (G.ends e).2 ∈ U),
      let p := (π ⟨(G.ends e).1,h₁⟩, π ⟨(G.ends e).2,h₂⟩)
      p = (u,v) ∨ p = (v,u)

theorem multiplicity_contract_inducedOn (U : Finset V) (π : U → W) {u v : W} (ne : u ≠ v) :
    ((G.inducedOn U).contract π).multiplicity u v = (G.quotientBundle U π u v).card := by
  classical
  let H := G.inducedOn U
  let Q := H.contract π
  let p (e : G.inducedEdges U) := (π (H.ends e).1, π (H.ends e).2)
  have correspondence (e : G.inducedEdges U) :
      e.val ∈ G.quotientBundle U π u v ↔ p e = (u,v) ∨ p e = (v,u) := by
    constructor
    · intro he
      obtain ⟨_,h₁,h₂,paired⟩ := mem_filter.mp he
      exact paired
    · intro hp
      have ends := G.mem_inducedEdges.mp e.property
      exact mem_filter.mpr ⟨e.property,ends.1,ends.2,hp⟩
  apply card_bij (fun (e : H.SurvivingEdge π) _ => e.val.val)
  · intro e he
    exact (correspondence e.val).mpr (mem_filter.mp he).2
  · exact fun _ _ _ _ eq => Subtype.ext (Subtype.ext eq)
  · intro e he
    let f : G.inducedEdges U := ⟨e,(mem_filter.mp he).1⟩
    have hp := (correspondence f).mp he
    have survives : π (H.ends f).1 ≠ π (H.ends f).2 := by
      rcases hp with h | h
      · exact fun eq => ne ((congrArg Prod.fst h).symm.trans (eq.trans (congrArg Prod.snd h)))
      · exact fun eq => ne.symm ((congrArg Prod.fst h).symm.trans (eq.trans (congrArg Prod.snd h)))
    exact ⟨⟨f,survives⟩, mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩

theorem quotientBundle_parallelCopies (U : Finset V) (π : U → W) (u v : W) (t : ℕ) :
    ((G.parallelCopies t).quotientBundle U π u v).card =
      t * (G.quotientBundle U π u v).card := by
  have sets : (G.parallelCopies t).quotientBundle U π u v =
      G.quotientBundle U π u v ×ˢ (univ : Finset (Fin t)) := by
    ext e
    simp [quotientBundle, parallelCopies]
  rw [sets, card_product, card_univ, Fintype.card_fin, Nat.mul_comm]

theorem PetersenQuotient.parallelCopies {k : ℕ} {U : Finset V} {X : Fin k → Finset V}
    [Fintype F] {R : Multigraph PetersenVertex F} {deleted : Option PetersenVertex}
    (quotient : G.PetersenQuotient U X R deleted) (t : ℕ) :
    (G.parallelCopies t).PetersenQuotient U X (R.parallelCopies t) deleted := by
  obtain ⟨π, labels, large, single, pairs⟩ := quotient
  refine ⟨π,labels,large,single,fun u v ne hu hv => ?_⟩
  calc
    _ = ((G.parallelCopies t).quotientBundle U π u v).card := by unfold quotientBundle; congr 3
    _ = t * (G.quotientBundle U π u v).card := G.quotientBundle_parallelCopies U π u v t
    _ = t * R.multiplicity u v := by
      congr 1
      convert pairs u v ne hu hv using 1
      unfold quotientBundle
      congr 3
    _ = _ := (R.multiplicity_parallelCopies t u v).symm

theorem multiplicity_onEdges_le (F : Finset E) (u v : V) :
    (G.onEdges F).multiplicity u v ≤ G.multiplicity u v := by
  apply card_le_card_of_injOn (fun e : F => e.val)
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
  · exact Subtype.val_injective.injOn

private theorem deleted_multiplicity_zero [Fintype V] (z u v : V) (hz : z = u ∨ z = v) :
    (G.onEdges (G.inducedEdges (univ.erase z))).multiplicity u v = 0 := by
  let H := G.onEdges (G.inducedEdges (univ.erase z))
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  have ends := G.mem_inducedEdges.mp e.property
  have h₁ := (mem_erase.mp ends.1).1
  have h₂ := (mem_erase.mp ends.2).1
  have joins : G.Joins u v e.val := (mem_filter.mp he).2
  rcases joins with h | h <;> rcases hz with h' | h'
  · exact h₁ ((congrArg Prod.fst h).trans h'.symm)
  · exact h₂ ((congrArg Prod.snd h).trans h'.symm)
  · exact h₂ ((congrArg Prod.snd h).trans h'.symm)
  · exact h₁ ((congrArg Prod.fst h).trans h'.symm)

private theorem colorable_deletion_of_bundle_bounds [Fintype V] [Fintype F]
    (Q : Multigraph V F) (z : V) {d : ℕ} (colorQ : Q.Colorable d)
    (counted : ∀ u v, u ≠ v → u ≠ z → v ≠ z → Q.multiplicity u v = G.multiplicity u v) :
    (G.vertexDeletion z).Colorable d := by
  let F₀ := G.inducedEdges (univ.erase z)
  have cap (u v : V) : (G.onEdges F₀).multiplicity u v ≤ Q.multiplicity u v := by
    by_cases endAt : z = u ∨ z = v
    · rw [G.deleted_multiplicity_zero z u v endAt]
      exact Nat.zero_le _
    by_cases eq : u = v
    · subst v
      rw [(G.onEdges F₀).multiplicity_self, Q.multiplicity_self]
    exact (G.multiplicity_onEdges_le F₀ u v).trans_eq
      (counted u v eq (fun e => endAt (Or.inl e.symm)) (fun e => endAt (Or.inr e.symm))).symm
  obtain ⟨c,hc⟩ := (G.onEdges F₀).colorable_of_multiplicity_le Q cap colorQ
  refine ⟨c, ?_⟩
  intro v e f he hf same
  exact @hc v.val e f ((G.incident_inducedOn_iff v e).mp he)
    ((G.incident_inducedOn_iff v f).mp hf) same

/-- Every coloring descends to the represented obstruction, on R or R−z
according to the specified deleted label. The witness counts only bundles
between surviving quotient vertices. -/
theorem PetersenQuotient.colorable {k d : ℕ} {U : Finset V} {X : Fin k → Finset V}
    [Fintype F] {R : Multigraph PetersenVertex F} {deleted : Option PetersenVertex}
    (quotient : G.PetersenQuotient U X R deleted) (tight : ∀ i, G.Tight d (X i))
    (color : G.Colorable d) :
    match deleted with | none => R.Colorable d | some z => (R.vertexDeletion z).Colorable d := by
  classical
  obtain ⟨π, labels, large, single, pairs⟩ := quotient
  let H := G.inducedOn U
  let Q := H.contract π
  have fiberTight (w : PetersenVertex) (nonempty : (vertexFiber π w).Nonempty) :
      H.Tight d (vertexFiber π w) := by
    by_cases largeFiber : w ∈ Set.range labels
    · obtain ⟨i,rfl⟩ := largeFiber
      apply G.tight_inducedOn
      have eq : originalVertices U (vertexFiber π (labels i)) = X i := by
        rw [originalVertices_fiber, (large i).2]
        congr 2
      rw [eq]
      exact tight i
    · have hsize : (vertexFiber π w).card = (if some w = deleted then 0 else 1) := by
        convert single w largeFiber using 1
        unfold vertexFiber
        congr 3
      have hone : (vertexFiber π w).card = 1 := by
        have positive := card_pos.mpr nonempty
        split at hsize <;> omega
      obtain ⟨u,hu⟩ := card_eq_one.mp hone
      rw [hu]
      exact H.tight_singleton d u
  have colorQ := H.colorable_contract (G.colorable_inducedOn color U) π fiberTight
  have counted (u v : PetersenVertex) (ne : u ≠ v)
      (hu : some u ≠ deleted) (hv : some v ≠ deleted) : Q.multiplicity u v = R.multiplicity u v := by
    trans (G.quotientBundle U π u v).card
    · convert G.multiplicity_contract_inducedOn U π ne using 1
      congr 2
      exact Subsingleton.elim _ _
    · convert pairs u v ne hu hv using 1
      unfold quotientBundle
      congr 3
  cases deleted with
  | none =>
    apply R.colorable_of_multiplicity_le Q _ colorQ
    intro u v
    by_cases ne : u = v
    · subst v
      rw [R.multiplicity_self, Q.multiplicity_self]
    · exact (counted u v ne (by simp) (by simp)).ge
  | some z =>
    exact R.colorable_deletion_of_bundle_bounds Q z colorQ fun u v ne hu hv =>
      counted u v ne (fun e => hu (Option.some.inj e)) (fun e => hv (Option.some.inj e))

end Multigraph

theorem PetersenObstruction.parallelCopies_of_odd {E : Type*} [Fintype E]
    {R : Multigraph PetersenVertex E} {d t : ℕ} (obs : PetersenObstruction R d) (odd : Odd t) :
    PetersenObstruction (R.parallelCopies t) (t*d) := by
  obtain ⟨feasible, regular, support, C, adj, oddCount⟩ := obs
  have positive : 0 < t := by obtain ⟨s,hs⟩ := odd; omega
  refine ⟨R.feasible_parallelCopies t feasible, (fun v => ?_), (fun u v => ?_), C, adj, ?_⟩
  · rw [R.degree_parallelCopies, regular v]
  · rw [R.multiplicity_parallelCopies, Nat.mul_pos_iff_of_pos_left positive]
    exact support u v
  · simp_rw [R.multiplicity_parallelCopies]
    rw [← mul_sum]
    exact odd.mul oddCount

theorem PetersenObstruction.odd_parallelCopies_not_colorable {E : Type*} [Fintype E]
    {R : Multigraph PetersenVertex E} {d t : ℕ} (obs : PetersenObstruction R d) (odd : Odd t) :
    ¬ (R.parallelCopies t).Colorable (t*d) ∧
      ∀ z, ¬ ((R.parallelCopies t).vertexDeletion z).Colorable (t*d) :=
  ⟨(obs.parallelCopies_of_odd odd).not_colorable,
   (obs.parallelCopies_of_odd odd).not_colorable_vertexDeletion⟩

/-- In both structural configurations all odd replications retain their
obstruction, including the unreplicated case t = 1. -/
theorem Multigraph.PetersenQuotient.odd_replication_not_colorable
    {V E F : Type*} [Fintype E] [Fintype F] {G : Multigraph V E} {k d t : ℕ}
    {U : Finset V} {X : Fin k → Finset V} {R : Multigraph PetersenVertex F}
    {deleted : Option PetersenVertex} (quotient : G.PetersenQuotient U X R deleted)
    (tight : ∀ i, G.Tight d (X i)) (obs : PetersenObstruction R d) (odd : Odd t) :
    ¬ (G.parallelCopies t).Colorable (t*d) := by
  intro color
  have scaled := quotient.parallelCopies G t
  have f (i) : (G.parallelCopies t).Tight (t*d) (X i) :=
    ⟨(tight i).1, G.tight_parallelCopies t (tight i).2⟩
  have induced := scaled.colorable _ f color
  obtain ⟨all, del⟩ := obs.odd_parallelCopies_not_colorable odd
  cases deleted with
  | none => exact all induced
  | some z => exact del z induced

end Overfull.V64
