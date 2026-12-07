import Overfull.V69AlgorithmWeights

/-! The four forced singleton positions in the general algorithm of Theorem 13.1. -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64 Overfull.V64.Multigraph

variable {n : ℕ}

def heavy (μ : Sym2 (Fin n) → ℕ) (r : ℕ) (B : Finset (Fin n)) :=
  Bᶜ.filter fun v => 10*r < weightBetween μ B {v}

/-- Select the first four indices from the vertex list, in its given order. -/
def firstFour (H : Finset (Fin n)) := ((H.sort (· ≤ ·)).take 4).toFinset

theorem firstFour_subset (H : Finset (Fin n)) : firstFour H ⊆ H := by
  intro v hv
  exact (mem_sort _).mp (List.mem_of_mem_take (List.mem_toFinset.mp hv))

theorem firstFour_card {H : Finset (Fin n)} (many : 4 ≤ H.card) : (firstFour H).card = 4 := by
  unfold firstFour
  rw [List.toFinset_card_of_nodup (H.sort_nodup _).take,List.length_take,length_sort,min_eq_left many]

open scoped Classical
variable {E : Type*} [Fintype E] {G : Multigraph (Fin n) E}
variable {μ : Sym2 (Fin n) → ℕ} (weights : ∀ p, μ p = (G.bundle p).card)

include weights
omit weights in
private theorem old_counts {D r : ℕ} (feasible : G.Feasible D) (cap : G.MultiplicityLE r)
    {X : Fin 4 → Finset (Fin n)} (family : G.TightFamily D X) {S : Finset (Fin n) × Finset E}
    (initial : G.DescribedObstruction D X S) :
    let B := univ.biUnion X
    (G.edgesBetween B S.1ᶜ).card ≤ 10*r ∧ 4*D ≤ (G.edgesBetween B (S.1 \ B)).card+20*r := by
  intro B
  convert! nine_shore_counts feasible.1 cap family initial using 1 <;> congr! 7

omit weights in
private theorem old_five {D : ℕ} {X : Fin 4 → Finset (Fin n)} {S : Finset (Fin n) × Finset E}
    (initial : G.DescribedObstruction D X S) : (S.1 \ univ.biUnion X).card = 5 := by
  convert! initial.2.2.2.1 using 1
  congr! 6

theorem heavy_forced {D r : ℕ} (feasible : G.Feasible D) (cap : G.MultiplicityLE r)
    {X : Fin 4 → Finset (Fin n)} (family : G.TightFamily D X) {S : Finset (Fin n) × Finset E}
    (initial : G.DescribedObstruction D X S) :
    heavy μ r (univ.biUnion X) ⊆ S.1 \ univ.biUnion X := by
  let B := univ.biUnion X
  intro w hw
  obtain ⟨away,high⟩ := mem_filter.mp hw
  have outside : w ∉ B := mem_compl.mp away
  refine mem_sdiff.mpr ⟨?_,outside⟩
  by_contra no
  have one : ({w} : Finset (Fin n)) ⊆ S.1ᶜ := singleton_subset_iff.mpr (mem_compl.mpr no)
  have cut := (card_le_card (G.edgesBetween_mono_right B one)).trans (old_counts feasible cap family initial).1
  have sep : Disjoint B {w} := by simpa using outside
  exact high.not_ge ((weightBetween_edges weights sep).trans_le cut)

theorem four_heavy {D r : ℕ} (feasible : G.Feasible D) (cap : G.MultiplicityLE r) (large : 70*r < D)
    {X : Fin 4 → Finset (Fin n)} (family : G.TightFamily D X) {S : Finset (Fin n) × Finset E}
    (initial : G.DescribedObstruction D X S) : 4 ≤ (heavy μ r (univ.biUnion X)).card := by
  let B := univ.biUnion X
  let W := S.1 \ B
  let H := heavy μ r B
  let wt (w : Fin n) := (G.edgesBetween B {w}).card
  have sub : H ⊆ W := heavy_forced weights feasible cap family initial
  have five : W.card = 5 := old_five initial
  have low := (old_counts feasible cap family initial).2
  change 4*D ≤ (G.edgesBetween B W).card+20*r at low
  rw [sum_to_singletons B W disjoint_sdiff] at low
  change 4*D ≤ (∑ w ∈ W,wt w)+20*r at low
  have high : ∑ w ∈ H,wt w ≤ H.card*D := by
    calc _ ≤ ∑ _w ∈ H,D := sum_le_sum fun w hw => by
            have sep : Disjoint ({w} : Finset (Fin n)) B := by simpa using (mem_sdiff.mp (sub hw)).2
            have deg := card_le_card (G.edgesBetween_subset_boundary sep)
            rw [G.boundary_singleton,G.edgesBetween_comm] at deg
            exact deg.trans (feasible.1 w)
         _ = _ := by simp
  have light : ∑ w ∈ W \ H,wt w ≤ (W \ H).card*(10*r) := by
    calc _ ≤ ∑ _w ∈ W \ H,10*r := sum_le_sum fun w hw => by
            obtain ⟨inW,out⟩ := mem_sdiff.mp hw
            have away : w ∉ B := (mem_sdiff.mp inW).2
            have sep : Disjoint B {w} := by simpa using away
            exact le_of_not_gt fun h => out (mem_filter.mpr ⟨mem_compl.mpr away,(weightBetween_edges weights sep).symm ▸ h⟩)
         _ = _ := by simp
  change 4 ≤ H.card
  by_contra! h
  have sum := sum_sdiff sub (f := wt)
  have few := card_sdiff_add_card_eq_card sub
  have hi := Nat.mul_le_mul_right D (show H.card ≤ 3 by omega)
  have lo := Nat.mul_le_mul_right (10*r) (show (W \ H).card ≤ 5 by omega)
  nlinarith only [low,large,high,light,sum,hi,lo]

theorem obstruction_last_vertex {D r : ℕ} (feasible : G.Feasible D) (cap : G.MultiplicityLE r) (large : 70*r < D)
    {X : Fin 4 → Finset (Fin n)} (family : G.TightFamily D X) {S : Finset (Fin n) × Finset E}
    (initial : G.DescribedObstruction D X S) :
    let B := univ.biUnion X
    let C := firstFour (heavy μ r B)
    ∃ v ∉ B ∪ C, S.1 \ B = insert v C := by
  intro B C
  have sub : C ⊆ S.1 \ B := (firstFour_subset _).trans (heavy_forced weights feasible cap family initial)
  have four : C.card = 4 := firstFour_card (four_heavy weights feasible cap large family initial)
  have five : (S.1 \ B).card = 5 := old_five initial
  have count := card_sdiff_add_card_eq_card sub
  rw [four,five] at count
  obtain ⟨v,hv⟩ := card_eq_one.mp (show ((S.1 \ B) \ C).card = 1 by omega)
  have mem : v ∈ (S.1 \ B) \ C := hv ▸ mem_singleton_self v
  obtain ⟨out,notC⟩ := mem_sdiff.mp mem
  exact ⟨v,fun h => (mem_union.mp h).elim (mem_sdiff.mp out).2 notC,
    (union_sdiff_of_subset sub).symm.trans (by rw [hv,union_singleton])⟩

end Overfull.V69.Algorithm
