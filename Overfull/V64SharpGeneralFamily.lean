import Overfull.V64SharpGeneralExpansion
import Overfull.V64SharpDeletionCounts
import Overfull.V64ApplicationsPendant

/-! The irregular sharpness examples at every order n ≥ 4q+1. -/

namespace Overfull.V64.SharpExpansion

open Finset
open scoped Classical

private noncomputable def deleted (T : FiniteGraph) (z : T.Vertex) : FiniteGraph :=
  let X := (univ : Finset T.Vertex).erase z
  { Vertex := X, Edge := T.graph.inducedEdges X, graph := T.graph.vertexDeletion z }

private structure Complete (T : FiniteGraph) (n D r : ℕ) : Prop where
  order_eq : T.graph.order = n
  connected : T.graph.Connected
  degree : T.graph.maxDegree = D
  cap : T.graph.MultiplicityLE r
  cover : T.graph.MatchingCover 2 (2*D)
  upper : T.graph.Colorable (D+1)
  lower : ¬ T.graph.Colorable D
  full : r < D → ∃ a b : T.Vertex, a ≠ b ∧ T.graph.multiplicity a b = r

private theorem finish_deletion {n D r : ℕ} (hD : 3 ≤ D) (odd : Odd n)
    (s : PuncturedStage (n+1) 0 D r) :
    ∃ T : FiniteGraph, Complete T n D r ∧ ∃ v, T.graph.degree v = 2 := by
  classical
  let R := s.T.graph
  let z := s.mark 0
  let X := (univ : Finset s.T.Vertex).erase z
  let T := deleted s.T z
  let H := R.vertexDeletion z
  have size : R.order = n+1 := s.order_eq
  have even : Even R.order := by
    rw [size]
    obtain ⟨j,hj⟩ := odd
    exact ⟨j+1,by omega⟩
  have eqX : s.X = ∅ := card_eq_zero.mp s.count
  have old (u : s.T.Vertex) (h : u ≠ z) : u ∈ X := mem_erase.mpr ⟨h,mem_univ _⟩
  have far₁ : s.mark 1 ≠ z := fun eq => (by decide : (1 : Fin 3) ≠ 0) (s.mark.injective eq)
  have far₂ : s.mark 2 ≠ z := fun eq => (by decide : (2 : Fin 3) ≠ 0) (s.mark.injective eq)
  let mate : X := ⟨s.mark 1,old _ far₁⟩
  let free : X := ⟨s.mark 2,old _ far₂⟩
  have deg (v : X) : H.degree v = D - R.multiplicity z v.val := by
    have sym : R.multiplicity v.val z = R.multiplicity z v.val := by
      unfold Multigraph.multiplicity
      congr 1
      ext e
      simp [Multigraph.parallelEdges,Multigraph.Joins,or_comm]
    exact (R.degree_vertexDeletion z v).trans (by rw [s.reg,sym])
  have degrees : ∀ v : X, H.degree v ≤ D := fun v => (deg v).le.trans (Nat.sub_le ..)
  have max : H.maxDegree = D := by
    apply le_antisymm (Finset.sup_le (fun v _ => degrees v))
    have nonedge : R.multiplicity z free.val = 0 := s.nonedge
    have eq : H.degree free = D := (deg free).trans (by rw [nonedge,Nat.sub_zero])
    exact eq.symm.le.trans (H.degree_le_maxDegree free)
  obtain ⟨M,perfect,twice⟩ := s.cover
  refine ⟨T, ⟨?_,s.connected,max,?_,R.matchingCover_inducedOn ⟨M,fun j => (perfect j).1,twice⟩ X,
    R.colorable_inducedOn s.upper X,fun h => s.lower (R.colorable_of_vertexDeletion z s.reg even h),?_⟩,
    mate,?_⟩
  · change Fintype.card X = n
    rw [Fintype.card_coe]
    have h := card_erase_add_one (mem_univ z)
    change X.card + 1 = (univ : Finset s.T.Vertex).card at h
    rw [card_univ] at h
    exact Nat.succ.inj (h.trans size)
  · change ∀ a b : X, (R.inducedOn X).multiplicity a b ≤ r
    intro a b
    rw [R.multiplicity_inducedOn X a b]
    by_contra! h
    have hit := s.heavy a.val b.val h
    have ha := (mem_erase.mp a.property).1
    have hb := (mem_erase.mp b.property).1
    rcases hit with h | h | h | h
    · exact ha h
    · exact hb h
    · exact notMem_empty _ (eqX ▸ h)
    · exact notMem_empty _ (eqX ▸ h)
  · intro strict
    obtain ⟨a,b,ab,az,bz,h⟩ := s.full strict (by decide)
    let a' : X := ⟨a,old _ az⟩
    let b' : X := ⟨b,old _ bz⟩
    exact ⟨a',b',fun eq => ab (congrArg Subtype.val eq),(R.multiplicity_inducedOn X a' b').trans h⟩
  · have eq := deg mate
    change H.degree mate = D - R.multiplicity (s.mark 0) (s.mark 1) at eq
    rw [s.spoke] at eq
    exact eq.trans (by omega)

private theorem odd_example {D r n : ℕ} (hD : 3 ≤ D) (hr : 0 < r)
    (odd : Odd n) (large : 4 * evenOrder D r hr + 1 ≤ n) :
    ∃ T : FiniteGraph, Complete T n D r ∧ ∃ v, T.graph.degree v = 2 := by
  let q := evenOrder D r hr
  let a := (q-2)/2
  let b := (n-(4*q+1))/2
  have qmin : 2 ≤ q := evenOrder_two_le D hr
  obtain ⟨u,hu⟩ := evenOrder_even D hr
  change q = u+u at hu
  change 4*q+1 ≤ n at large
  have qa : q = 2*a+2 := by dsimp [a]; omega
  have cap : D ≤ r*(2*a+1) := by
    have h := evenOrder_capacity D hr
    change D ≤ r*(q-1) at h
    simpa only [show q-1 = 2*a+1 by omega] using h
  have cap' : D ≤ r*(2*(a+b)+1) := cap.trans (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨s₀⟩ := punctured_start hD hr
  obtain ⟨s₁⟩ := punctured_replace (t := 3) s₀ hD hr cap
  obtain ⟨s₂⟩ := punctured_replace (t := 2) s₁ hD hr cap
  obtain ⟨s₃⟩ := punctured_replace (t := 1) s₂ hD hr cap
  obtain ⟨s₄⟩ := punctured_replace (t := 0) s₃ hD hr cap'
  apply finish_deletion hD odd
  convert s₄ using 1
  obtain ⟨w,hw⟩ := odd
  dsimp only [b]
  omega

private theorem with_leaf {T : FiniteGraph} {n D r : ℕ} (s : Complete T n D r)
    (hD : 3 ≤ D) (hr : 0 < r) (v : T.Vertex) (deg : T.graph.degree v = 2) :
    ∃ U : FiniteGraph, Complete U (n+1) D r := by
  let R := T.graph
  let S := R.addLeaf v
  let U : FiniteGraph := { Vertex := Option T.Vertex, Edge := Option T.Edge, graph := S }
  have room : R.degree v < R.maxDegree := by rw [deg,s.degree]; omega
  refine ⟨U, (R.order_addLeaf v).trans (congrArg (· + 1) s.order_eq), R.connected_addLeaf v s.connected,
    (R.maxDegree_addLeaf v room).trans s.degree, R.multiplicityLE_addLeaf v hr s.cap,
    R.matchingCover_addLeaf v s.cover (by rw [deg]; omega),
    R.colorable_addLeaf v s.upper (by rw [deg]; omega), fun h => s.lower (R.colorable_of_addLeaf v h), ?_⟩
  intro strict
  obtain ⟨a,b,ne,eq⟩ := s.full strict
  exact ⟨some a,some b,fun h => ne (Option.some.inj h),(R.multiplicity_addLeaf_some v a b).trans eq⟩

/-- Every n ≥ 4q+1 admits a connected feasible multigraph of chromatic
index D+1 and maximum degree D. A bundle has exactly r copies if r < D. -/
theorem general_every_order {D r n : ℕ} (hD : 3 ≤ D) (hr : 0 < r)
    (large : 4 * evenOrder D r hr + 1 ≤ n) :
    ∃ T : FiniteGraph, T.graph.order = n ∧ T.graph.Connected ∧ T.graph.Feasible D ∧
      T.graph.maxDegree = D ∧ T.graph.MultiplicityLE r ∧ T.graph.chromaticIndex = D+1 ∧
      (r < D → ∃ x y : T.Vertex, x ≠ y ∧ T.graph.multiplicity x y = r) := by
  have construction : ∃ T : FiniteGraph, Complete T n D r := by
    by_cases odd : Odd n
    · obtain ⟨T,s,_⟩ := odd_example hD hr odd large
      exact ⟨T,s⟩
    · have even := Nat.not_odd_iff_even.mp odd
      obtain ⟨j,hj⟩ := even
      have prev : Odd (n-1) := ⟨j-1,by omega⟩
      obtain ⟨T,s,v,deg⟩ := odd_example hD hr prev (by omega)
      obtain ⟨U,done⟩ := with_leaf s hD hr v deg
      exact ⟨U,(show n-1+1 = n by omega) ▸ done⟩
  obtain ⟨T,s⟩ := construction
  have upper := T.graph.chromaticIndex_le_of_colorable s.upper
  have lower : ¬ T.graph.chromaticIndex ≤ D := fun h => s.lower (T.graph.colorable_of_chromaticIndex_le h)
  exact ⟨T,s.order_eq,s.connected,T.graph.feasible_of_matchingCover (t := 2) (by decide) s.cover,
    s.degree,s.cap,by omega,s.full⟩

end Overfull.V64.SharpExpansion
