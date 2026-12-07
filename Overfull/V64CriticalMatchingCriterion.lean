import Overfull.V64CriticalMatchingMaximal

/-! The maximum-matching obstruction used on the doubled missed vertex:
on 2h vertices a failed perfect matching forces d+1 vertices of degrees
at most d, for some d<h. -/

namespace Overfull.V64.CriticalMatching

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {J : SimpleGraph V}

theorem Pairing.even_covered (N : Pairing J) : Even N.missedᶜ.card := by
  let idx := Fintype.equivFin V
  let F := univ.filter fun x => idx x < idx (N.mate x)
  have subset : F ⊆ N.missedᶜ := by
    intro x hx
    apply mem_compl.mpr
    intro hit
    have h := (mem_filter.mp hx).2
    simp [(N.mem_missed x).mp hit] at h
  have eq : F.image N.mate = N.missedᶜ \ F := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have low := (mem_filter.mp hy).2
      have rev : idx (N.mate (N.mate y)) < idx (N.mate y) := by rwa [N.inv y]
      refine mem_sdiff.mpr ⟨mem_compl.mpr ?_,fun h => rev.not_ge (mem_filter.mp h).2.le⟩
      intro h
      rw [(N.mem_missed _).mp h] at rev
      exact rev.false
    · intro hx
      obtain ⟨outside,notlow⟩ := mem_sdiff.mp hx
      have ne : N.mate x ≠ x := fun h => (mem_compl.mp outside) ((N.mem_missed _).mpr h)
      have lo : idx (N.mate x) < idx x :=
        lt_of_le_of_ne (le_of_not_gt (fun h => notlow (mem_filter.mpr ⟨mem_univ _,h⟩))) (idx.injective.ne ne)
      exact mem_image.mpr ⟨N.mate x,mem_filter.mpr ⟨mem_univ _,by rwa [N.inv x]⟩,N.inv x⟩
  have count := congrArg Finset.card eq
  rw [card_image_of_injective _ N.inv.injective,card_sdiff_of_subset subset] at count
  have le := card_le_card subset
  exact ⟨F.card,by omega⟩

theorem small_degrees_of_no_pairing (h : ℕ) (size : Fintype.card V = 2*h)
    (bad : ¬ ∃ N : Pairing J, N.missed = ∅) :
    ∃ k < h, k+1 ≤ (univ.filter fun v => J.degree v ≤ k).card := by
  obtain ⟨N,best⟩ := Pairing.exists_best J
  obtain ⟨m,hm⟩ := N.even_covered
  have nonempty : N.missed.Nonempty := nonempty_iff_ne_empty.mpr fun eq => bad ⟨N,eq⟩
  have comp := card_add_card_compl N.missed
  have pos := nonempty.card_pos
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < N.missed.card by omega)
  have degrees : J.degree u + J.degree v ≤ N.missedᶜ.card := by
    let A := J.neighborFinset u
    let B := (J.neighborFinset v).image N.mate
    have disj : Disjoint A B := by
      apply disjoint_left.mpr
      intro x hx hit
      obtain ⟨y,hy,eq⟩ := mem_image.mp hit
      have xx : y = N.mate x := (N.inv y).symm.trans (congrArg N.mate eq)
      exact best.no_augment hu hv uv ((J.mem_neighborFinset u x).mp hx) (xx ▸ (J.mem_neighborFinset v y).mp hy)
    have sub : A ∪ B ⊆ N.missedᶜ := by
      intro x hx
      apply mem_compl.mpr
      intro miss
      rcases mem_union.mp hx with a | b
      · exact best.nonadjacent hu miss ((J.mem_neighborFinset u x).mp a)
      · obtain ⟨y,hy,eq⟩ := mem_image.mp b
        have xy : y = x := (N.inv y).symm.trans ((congrArg N.mate eq).trans ((N.mem_missed _).mp miss))
        exact best.nonadjacent hv (xy ▸ miss) ((J.mem_neighborFinset v y).mp hy)
    have le := card_le_card sub
    rw [card_union_of_disjoint disj] at le
    simpa [A,B,card_image_of_injective _ N.inv.injective] using le
  have choose (w : V) (hw : w ∈ N.missed) (low : J.degree w < h) :
      ∃ k < h, k+1 ≤ (univ.filter fun v => J.degree v ≤ k).card := by
    let B := (J.neighborFinset w).image N.mate
    have absent : w ∉ B := by
      rintro hit
      obtain ⟨x,hx,eq⟩ := mem_image.mp hit
      have xx : x = w := N.inv.injective (eq.trans ((N.mem_missed _).mp hw).symm)
      exact ((J.mem_neighborFinset w x).mp hx).ne xx.symm
    have sub : insert w B ⊆ univ.filter (fun v => J.degree v ≤ J.degree w) := by
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_insert.mp hx with rfl | hit
      · exact le_rfl
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp hit
        exact best.low_mate hw ((J.mem_neighborFinset w v).mp hv)
    have le := card_le_card sub
    rw [card_insert_of_notMem absent] at le
    exact ⟨_,low,by simpa [B,card_image_of_injective _ N.inv.injective] using le⟩
  by_cases low : J.degree u < h
  · exact choose u hu low
  · exact choose v hv (by omega)

end Overfull.V64.CriticalMatching
