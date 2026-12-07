import Overfull.V64AttachmentBoundsQuotient
import Overfull.V64OutsideNeighborCounts
import Overfull.V64SharpBundleCover

/-! The attachment inequality of Corollary 11.3 counts the physical edges
of the original graph incident with an arbitrary nonempty outside set. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
variable {G : Overfull.V64.Multigraph V E} {R : Overfull.V64.Multigraph PetersenVertex F}

private theorem remaining_bundle {Q : Overfull.V64.Multigraph PetersenVertex E} {D : ℕ}
    (reg : R.Regular D) {w z : PetersenVertex} (degree : Q.degree w ≤ D)
    (same : ∀ a, a ≠ z → Q.multiplicity w a = R.multiplicity w a) :
    Q.multiplicity w z ≤ R.multiplicity w z := by
  classical
  have eq := sum_congr (s₁ := (univ : Finset PetersenVertex).erase z) rfl
    (fun a ha => same a (ne_of_mem_erase ha))
  have q := sum_erase_add (univ : Finset PetersenVertex) (Q.multiplicity w) (mem_univ z)
  have r := sum_erase_add (univ : Finset PetersenVertex) (R.multiplicity w) (mem_univ z)
  rw [WeightedPartition.sum_multiplicity] at q r
  rw [reg] at r
  have compare := q.le.trans (degree.trans r.ge)
  rw [eq] at compare
  exact Nat.le_of_add_le_add_left compare

set_option maxHeartbeats 800000 in
theorem OutsideQuotient.attachment_profile {D r : ℕ} {U Y : Finset V} {z : PetersenVertex}
    (data : OutsideQuotient G (R := R) D U z) (petersen : PetersenObstruction R D)
    (degrees : ∀ v, G.degree v ≤ D) (cap : G.MultiplicityLE r) (dis : Disjoint U Y) :
    ∃ g : PetersenVertex → ℕ,
      (∀ a, a ≠ z → g a = (G.edgesBetween (vertexFiber data.project a) Y).card) ∧
      (G.edgesBetween U Y).card = ∑ a, g a ∧
      (∀ a, g a ≤ R.multiplicity z a) ∧ (∀ a ∈ data.singles, g a ≤ r*Y.card) ∧
      ∀ a ∈ data.singles, ∀ b ∈ data.singles, R.multiplicity a b ≤ r := by
  classical
  let ρ := data.project
  let C (w : PetersenVertex) : Finset V := if w = z then ∅ else vertexFiber ρ w
  have out (v : V) : ρ v = z ↔ v ∉ U := by
    change data.project v = z ↔ _
    rw [← mem_vertexFiber,data.outside,mem_compl]
  have piece (w : PetersenVertex) (v : V) : v ∈ C w ↔ w ≠ z ∧ ρ v = w := by by_cases h : w = z <;> simp [C,h]
  have partition (v : V) : v ∈ U ↔ ∃ w, v ∈ C w := by
    simp only [piece]
    constructor
    · intro hv
      exact ⟨ρ v,fun h => (out v).mp h hv,rfl⟩
    · rintro ⟨w,ne,hw⟩
      by_contra hv
      exact ne (hw.symm.trans ((out v).mpr hv))
  have apart (a b : PetersenVertex) (ne : a ≠ b) : Disjoint (C a) (C b) :=
    disjoint_left.mpr fun v ha hb => ne (((piece a v).mp ha).2.symm.trans ((piece b v).mp hb).2)
  have external : Y ⊆ vertexFiber ρ z := fun v hv =>
    mem_vertexFiber.mpr ((out v).mpr fun h => disjoint_left.mp dis h hv)
  let g (w : PetersenVertex) := (G.edgesBetween (C w) Y).card
  have fits (w : PetersenVertex) : g w ≤ R.multiplicity z w := by
    by_cases ne : w = z
    · subst w
      simp [g,C,edgesBetween]
    · have bounded : (G.contract ρ).degree w ≤ D := by
        convert G.degree_contract_of_tight_fiber ρ degrees (data.tight w ne) using 1
        congr 2
        exact Subsingleton.elim _ _
      calc
        g w ≤ (G.edgesBetween (C w) (vertexFiber ρ z)).card := card_le_card (G.edgesBetween_mono_right _ external)
        _ = (G.contract ρ).multiplicity w z := by
          rw [show C w = vertexFiber ρ w by simp [C,ne]]
          convert G.edgesBetween_fibers ρ ne using 1
          congr 2
          exact Subsingleton.elim _ _
        _ ≤ R.multiplicity w z := remaining_bundle petersen.2.1 bounded (fun a ha => data.pairs w a ne ha)
        _ = R.multiplicity z w := SharpExpansion.swap_multiplicity R _ _
  have avoids {w : PetersenVertex} (h : w ∈ data.singles) : w ≠ z := fun eq => data.away (eq ▸ h)
  have limited (w : PetersenVertex) (hw : w ∈ data.singles) : g w ≤ r*Y.card := by
    obtain ⟨v,hv⟩ := data.single w hw
    have mem : v ∈ C w := by simp [C,avoids hw,ρ,hv]
    have outside : v ∉ Y := fun h => disjoint_left.mp dis ((partition v).mpr ⟨w,mem⟩) h
    simpa [g,C,avoids hw,ρ,hv] using G.singleton_edgesBetween_le outside cap
  have singleCap (a : PetersenVertex) (ha : a ∈ data.singles) (b : PetersenVertex) (hb : b ∈ data.singles) :
      R.multiplicity a b ≤ r := by
    by_cases eq : a = b
    · subst b
      simp [multiplicity_self]
    obtain ⟨v,hv⟩ := data.single a ha
    obtain ⟨w,hw⟩ := data.single b hb
    calc
      _ = (G.contract data.project).multiplicity a b := (data.pairs a b (avoids ha) (avoids hb)).symm
      _ = (G.edgesBetween (vertexFiber data.project a) (vertexFiber data.project b)).card := by
        convert (G.edgesBetween_fibers data.project eq).symm using 1
        congr 2
        exact Subsingleton.elim _ _
      _ = G.multiplicity v w := by rw [hv,hw,G.edgesBetween_singletons]; rfl
      _ ≤ r := cap _ _
  exact ⟨g,fun a ne => by simp [g,C,ne,ρ],G.edgesBetween_sum_partition dis C partition apart,fits,limited,singleCap⟩

theorem OutsideQuotient.attachment_bound {D r : ℕ} {U Y : Finset V} {z : PetersenVertex}
    (data : OutsideQuotient G (R := R) D U z) (petersen : PetersenObstruction R D)
    (degrees : ∀ v, G.degree v ≤ D) (cap : G.MultiplicityLE r) (hr : 0 < r)
    (large : 6*r < D) (dis : Disjoint U Y) (nonempty : Y.Nonempty) :
    (G.edgesBetween U Y).card ≤ min D (2*(r*Y.card)+2*r-1) := by
  obtain ⟨g,_,size,fits,limited,singleCap⟩ := data.attachment_profile petersen degrees cap dis
  rw [size]
  exact OutsideAttachments.neighbor_demands petersen hr large (Nat.le_mul_of_pos_right _ nonempty.card_pos)
    data.five data.away singleCap g fits limited

theorem described_attachment_bound {D r : ℕ} (hr : 0 < r) (large : 6*r < D)
    (feasible : G.Feasible D) (cap : G.MultiplicityLE r) {X : Fin 4 → Finset V}
    (family : G.TightFamily D X) {S : Finset V × Finset E} (desc : G.DescribedObstruction D X S)
    {Y : Finset V} (dis : Disjoint S.1 Y) (nonempty : Y.Nonempty) :
    (G.edgesBetween S.1 Y).card ≤ min D (2*(r*Y.card)+2*r-1) := by
  obtain ⟨b,R,z,petersen,quotient⟩ := desc.2.2.2.2
  obtain ⟨data⟩ := quotient.outsideQuotient G (fun i => (family.1 i).2)
  exact data.attachment_bound petersen feasible.1 cap hr large dis nonempty

end Overfull.V64.Multigraph
