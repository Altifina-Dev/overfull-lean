import Overfull.V64AttachmentBounds

/-! Reserve r places in the missing bundle at a specified singleton, as
in the two-obstruction case of Proposition 11.6(1). -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
variable {G : Overfull.V64.Multigraph V E} {R : Overfull.V64.Multigraph PetersenVertex F}

omit [Fintype V] in
theorem edgesBetween_union_right {A B C : Finset V} :
    G.edgesBetween A (B ∪ C) = G.edgesBetween A B ∪ G.edgesBetween A C := by
  ext e
  simp only [mem_edgesBetween,mem_union]
  tauto

omit [Fintype V] in
theorem card_edgesBetween_union_right {A B C : Finset V} (ab : Disjoint A B) (bc : Disjoint B C) :
    (G.edgesBetween A (B ∪ C)).card = (G.edgesBetween A B).card + (G.edgesBetween A C).card := by
  rw [edgesBetween_union_right,card_union_of_disjoint (G.disjoint_edgesBetween ab bc)]

private theorem row_difference {Q : Overfull.V64.Multigraph PetersenVertex E} {D : ℕ} (reg : R.Regular D)
    {w z : PetersenVertex} (same : ∀ a, a ≠ z → Q.multiplicity w a = R.multiplicity w a) :
    R.multiplicity w z + Q.degree w = Q.multiplicity w z + D := by
  classical
  have eq := sum_congr (s₁ := (univ : Finset PetersenVertex).erase z) rfl (fun a ha => same a (ne_of_mem_erase ha))
  have q := sum_erase_add (univ : Finset PetersenVertex) (Q.multiplicity w) (mem_univ z)
  have r := sum_erase_add (univ : Finset PetersenVertex) (R.multiplicity w) (mem_univ z)
  rw [WeightedPartition.sum_multiplicity] at q r
  rw [reg] at r
  rw [eq] at q
  rw [← q,← r]
  ac_rfl

theorem OutsideQuotient.singleton_missing {D : ℕ} {T : Finset V} {u : V} (out : u ∉ T)
    {z a : PetersenVertex} (data : OutsideQuotient G (R := R) D (insert u T) z) (reg : R.Regular D)
    (az : a ≠ z) (single : vertexFiber data.project a = {u}) :
    R.multiplicity z a + (G.edgesBetween T {u}).card = D := by
  classical
  let Q := G.contract data.project
  have degree : Q.degree a = G.degree u := by
    have row := G.sum_degree_vertexFiber data.project a
    rw [single,sum_singleton,G.inducedEdgeCount_singleton] at row
    simp only [Nat.mul_zero,Nat.zero_add] at row
    convert (show G.degree u = _ from row).symm using 1
    congr 2
    exact Subsingleton.elim _ _
  have missing : Q.multiplicity a z = (G.edgesBetween {u} (insert u T)ᶜ).card := by
    have counts := G.edgesBetween_fibers data.project az
    rw [single,data.outside] at counts
    convert counts.symm using 1
    congr 2
    exact Subsingleton.elim _ _
  have book := row_difference reg (fun b bz => data.pairs a b az bz)
  rw [degree,missing] at book
  let O := (insert u T)ᶜ
  have partition : G.edgesBetween {u} (O ∪ T) = G.incidentEdges u := by
    ext e
    have ne := G.loopless e
    simp only [mem_edgesBetween,mem_incidentEdges,Incident,mem_union,O,mem_compl,mem_insert,mem_singleton]
    grind
  have uO : Disjoint ({u} : Finset V) O := by simp [O]
  have oT : Disjoint O T := disjoint_compl_left.mono_right (subset_insert _ _)
  have counts := card_edgesBetween_union_right (G := G) uO oT
  rw [partition,G.edgesBetween_comm {u} T] at counts
  change G.degree u = (G.edgesBetween {u} (insert u T)ᶜ).card+(G.edgesBetween T {u}).card at counts
  rw [counts] at book
  rw [SharpExpansion.swap_multiplicity R z a]
  omega

theorem OutsideQuotient.reserve_singleton {D r : ℕ} {T : Finset V} {u v : V} {z a : PetersenVertex}
    (data : OutsideQuotient G (R := R) D (insert u T) z) (petersen : PetersenObstruction R D)
    (hr : 0 < r) (large : 6*r < D) (degrees : ∀ v, G.degree v ≤ D) (cap : G.MultiplicityLE r)
    (out : v ∉ insert u T) (uT : u ∉ T) (ha : a ∈ data.singles) (single : vertexFiber data.project a = {u})
    (room : r ≤ R.multiplicity z a) : (G.edgesBetween T {v}).card + r ≤ 4*r-1 := by
  classical
  have az : a ≠ z := fun eq => data.away (eq ▸ ha)
  have dis : Disjoint (insert u T) {v} := by simpa using out
  obtain ⟨g,byFiber,total,fits,limited,small⟩ := data.attachment_profile petersen degrees cap dis
  let f (b : PetersenVertex) := if b = a then r else g b
  have newFits (b) : f b ≤ R.multiplicity z b := by by_cases h : b = a <;> simp [f,h,room,fits]
  have newSmall (b) (hb : b ∈ data.singles) : f b ≤ r := by
    by_cases h : b = a
    · simp [f,h]
    · simpa [f,h] using limited b hb
  have bound := OutsideAttachments.neighbor_demands petersen hr large (le_refl r) data.five data.away small f newFits newSmall
  have value := byFiber a az
  rw [single] at value
  have vu : v ≠ u := fun h => out (h ▸ mem_insert_self u T)
  have uV : Disjoint ({v} : Finset V) {u} := by simpa using vu
  have uT' : Disjoint ({u} : Finset V) T := by simpa using uT
  have both := card_edgesBetween_union_right (G := G) uV uT'
  rw [singleton_union,G.edgesBetween_comm {v} (insert u T),G.edgesBetween_comm {v} {u},G.edgesBetween_comm {v} T] at both
  have sumOld := sum_erase_add (univ : Finset PetersenVertex) g (mem_univ a)
  have sumNew := sum_erase_add (univ : Finset PetersenVertex) f (mem_univ a)
  have same := sum_congr (s₁ := (univ : Finset PetersenVertex).erase a) rfl
    (fun b hb => (show f b = g b by simp [f,ne_of_mem_erase hb]))
  rw [← total,both,← value] at sumOld
  have kept : (univ.erase a).sum g = (G.edgesBetween T {v}).card :=
    Nat.add_right_cancel (sumOld.trans (Nat.add_comm ..))
  rw [same,kept,show f a = r by simp [f]] at sumNew
  exact sumNew.le.trans ((le_min_iff.mp bound).2.trans (by omega))

end Overfull.V64.Multigraph
