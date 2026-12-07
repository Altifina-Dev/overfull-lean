import Overfull.V64CriticalMatchingExchange

/-! Maximum matchings chosen to maximize the sum of degrees of their
missed vertices, with the three exchange consequences in Corollary 12.1. -/

namespace Overfull.V64.CriticalMatching

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {J : SimpleGraph V}

namespace Pairing

def Best (N : Pairing J) : Prop :=
  (∀ M : Pairing J, N.missed.card ≤ M.missed.card) ∧
  ∀ M : Pairing J, M.missed.card = N.missed.card →
    ∑ v ∈ M.missed, J.degree v ≤ ∑ v ∈ N.missed, J.degree v

theorem exists_best (J : SimpleGraph V) : ∃ N : Pairing J, N.Best := by
  let size (N : Pairing J) := N.missed.card
  let score (N : Pairing J) := ∑ x ∈ N.missed, J.degree x
  obtain ⟨A,_,minim⟩ := exists_min_image (univ : Finset (Pairing J)) size ⟨empty J,mem_univ _⟩
  let P := univ.filter fun N => size N = size A
  obtain ⟨N,hn,maxim⟩ := exists_max_image P score ⟨A,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have eq := (mem_filter.mp hn).2
  exact ⟨N,fun M => (show size N = size A from eq).le.trans (minim M (mem_univ _)),
    fun M h => maxim M (mem_filter.mpr ⟨mem_univ _,h.trans eq⟩)⟩

theorem Best.nonadjacent {N : Pairing J} (best : N.Best) {u v : V} (hu : u ∈ N.missed)
    (hv : v ∈ N.missed) : ¬ J.Adj u v := by
  intro adj
  have le := best.1 (N.pair ((N.mem_missed u).mp hu) ((N.mem_missed v).mp hv) adj)
  rw [missed_pair,card_erase_of_mem (mem_erase.mpr ⟨adj.ne.symm,hv⟩),card_erase_of_mem hu] at le
  have := card_pos.mpr ⟨u,hu⟩
  omega

theorem Best.exchange {N : Pairing J} (best : N.Best) {u x : V}
    (hu : u ∈ N.missed) (ux : J.Adj u x) :
    ∃ M : Pairing J, M.missed = insert (N.mate x) (N.missed.erase u) := by
  have xout : x ∉ N.missed := fun hx => best.nonadjacent hu hx ux
  have mx : N.mate x ≠ x := fun eq => xout ((N.mem_missed x).mpr eq)
  have miss : N.mate x ∉ N.missed := by
    simpa [N.inv x,eq_comm] using mx
  have xu := ux.ne.symm
  have mu : N.mate x ≠ u := fun h => miss (h ▸ hu)
  let A := N.unpair x
  have mA : A.missed = insert x (insert (N.mate x) N.missed) := N.missed_unpair x
  have a : u ∈ A.missed := mA ▸ mem_insert_of_mem (mem_insert_of_mem hu)
  have b : x ∈ A.missed := mA ▸ mem_insert_self ..
  refine ⟨A.pair ((A.mem_missed u).mp a) ((A.mem_missed x).mp b) ux,?_⟩
  rw [missed_pair,mA]
  ext w
  simp only [mem_erase,mem_insert]
  grind

theorem Best.low_mate {N : Pairing J} (best : N.Best) {u x : V}
    (hu : u ∈ N.missed) (ux : J.Adj u x) : J.degree (N.mate x) ≤ J.degree u := by
  obtain ⟨M,eq⟩ := best.exchange hu ux
  have mx : N.mate x ∉ N.missed := by
    intro hit
    have fixed := (N.mem_missed _).mp hit
    have xx : x = N.mate x := (N.inv x).symm.trans fixed
    exact best.nonadjacent hu (xx ▸ hit) ux
  have absent := notMem_mono (erase_subset u N.missed) mx
  have same : M.missed.card = N.missed.card := by
    rw [eq,card_insert_of_notMem absent]
    exact card_erase_add_one hu
  have le := best.2 M same
  rw [eq,sum_insert absent] at le
  have book := sum_erase_add N.missed (fun v => J.degree v) hu
  omega

theorem Best.no_augment {N : Pairing J} (best : N.Best) {u v x : V}
    (hu : u ∈ N.missed) (hv : v ∈ N.missed) (ne : u ≠ v)
    (ux : J.Adj u x) : ¬ J.Adj v (N.mate x) := by
  intro vx
  obtain ⟨M,eq⟩ := best.exchange hu ux
  have vm : v ∈ M.missed := eq ▸ mem_insert_of_mem (mem_erase.mpr ⟨ne.symm,hv⟩)
  have mm : N.mate x ∈ M.missed := eq ▸ mem_insert_self ..
  have le := best.1 (M.pair ((M.mem_missed _).mp vm) ((M.mem_missed _).mp mm) vx)
  have a := card_erase_add_one vm
  have b := card_erase_add_one (mem_erase.mpr ⟨vx.ne.symm,mm⟩ : N.mate x ∈ M.missed.erase v)
  have c := card_erase_add_one hu
  have upper := card_insert_le (N.mate x) (N.missed.erase u)
  rw [← eq] at upper
  rw [missed_pair] at le
  omega

end Pairing
end Overfull.V64.CriticalMatching
