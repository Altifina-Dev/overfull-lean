import Overfull.BoundaryRecordMoves

/-! Selecting a positive fraction of native colour classes whose crossing
degree is small after exceptional vertices are reassigned. -/

namespace Overfull.BoundaryRecords

open Finset SimpleGraph
open scoped Classical

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    {J : SimpleGraph V} [DecidableRel J.Adj] {d : ℕ}

/-- The length of a colour record counts its crossing edges once at each
recorded exceptional endpoint. -/
theorem record_mass (f : J.lineGraph.Coloring (Fin d)) (lab : V → L) (T : Finset V) :
    ∑ c, (record f lab T c).card = ∑ x ∈ T, (crossingColors f lab univ x).card := by
  classical
  have count (c : Fin d) : (record f lab T c).card =
      (T.filter (fun x => c∈crossingColors f lab univ x)).card := by
    have eq : (record f lab T c).image Prod.fst = T.filter (fun x => c∈crossingColors f lab univ x) := by
      ext x
      constructor
      · rintro h
        obtain ⟨⟨w,i⟩,mem,rfl⟩ := mem_image.mp h
        obtain ⟨wt,y,xy,ne,_,col⟩ := mem_filter.mp mem
        exact mem_filter.mpr ⟨(mem_product.mp wt).1,mem_filter.mpr ⟨mem_univ _,y,xy,ne,col⟩⟩
      · intro h
        obtain ⟨wh,hc⟩ := mem_filter.mp h
        obtain ⟨_,y,xy,ne,col⟩ := mem_filter.mp hc
        exact mem_image.mpr ⟨(x,lab y),mem_filter.mpr ⟨mem_product.mpr ⟨wh,mem_univ _⟩,y,xy,ne,rfl,col⟩,rfl⟩
    rw [←eq,card_image_of_injOn]
    rintro ⟨x,i⟩ hi ⟨y,j⟩ hj same
    change x=y at same
    subst y
    exact Prod.ext rfl (record_unique f lab T hi hj)
  simp_rw [count,card_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun x _ => by simp)

omit [DecidableEq V] [Fintype L] in
private theorem subset_crossing (f : J.lineGraph.Coloring (Fin d)) (lab : V → L) {S R : Finset (Fin d)}
    (sub : S⊆R) (x : V) : crossingColors f lab S x ⊆ crossingColors f lab R x :=
  fun _ h => mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩

/-- A fixed integer larger than every possible loss from deleting the colours
of edges within the moved vertices. -/
def moveLoss (M : ℕ) := ∑ i∈range (M+1), i.choose 2

private theorem choose_le_loss {n M : ℕ} (bound : n≤M) : n.choose 2≤moveLoss M :=
  single_le_sum (s := range (M+1)) (f := fun i => i.choose 2)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le bound))

/-- Native selection in Step 2, before choosing a common pairing of odd
labels. The threshold absorbs the constant number of colours lost between
moved vertices. The denominator gives an explicit positive density. -/
theorem native_selection (f : J.lineGraph.Coloring (Fin d)) (lab : V → L) (T : Finset V)
    (five : Fintype.card L≤5) (marked : Finset (Fin d)) (few : marked.card≤2)
    (size : 8≤d) (large : 8*moveLoss 500000*(800^500000)≤d)
    (budget : ∑ x ∈ T, (crossingColors f lab univ x).card ≤ 120000*d) :
    ∃ (U : Finset V) (lab' : V → L) (R : Finset (Fin d)), U⊆T ∧ U.card≤500000 ∧
      Disjoint R marked ∧ d ≤ R.card*(4*800^500000) ∧ (∀ x∉U, lab' x=lab x) ∧
      (∀ x∈U, crossingColors f lab' R x=∅) ∧
      (∀ x∈T, 100*(crossingColors f lab' R x).card ≤ R.card+100*500000) ∧
      ∀ x∉T, (crossingColors f lab' R x).card ≤ (crossingColors f lab univ x).card+500000 := by
  classical
  generalize eM : (500000:ℕ)=M at *
  let recs := record f lab T
  let short := (univ.filter fun c => (recs c).card≤M) \ marked
  have first : d≤2*short.card := by
    have h := many_short recs marked few (by simpa using size)
      (by simpa [recs,record_mass] using budget)
    simpa only [short,←eM,Fintype.card_fin] using h
  have non : short.Nonempty := card_pos.mp (by omega)
  obtain ⟨A,R₀,fam,live,bounded,many,frequency⟩ := select_records short non recs M
    (fun c hc => (mem_filter.mp (mem_sdiff.mp hc).1).2)
  have chosen (c) (hc : c∈R₀) : c∈short.filter (fun j => A⊆recs j) := fam ▸ hc
  have share (c) (hc : c∈R₀) : A ⊆ record f lab T c := (mem_filter.mp (chosen c hc)).2
  let U := A.image Prod.fst
  have bound : U.card≤M := card_image_le.trans bounded
  have ut : U⊆T := by
    obtain ⟨c,hc⟩ := live
    rintro x hx
    obtain ⟨⟨w,i⟩,hai,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp (share c hc hai)).1).1
  obtain ⟨lab',R,sub,loss,fixed,internal,moved⟩ := reassign_records f lab T A R₀ live share
  have maxLoss := choose_le_loss bound
  change R₀.card≤R.card+U.card.choose 2 at loss
  have enough : d≤2*R₀.card*800^M := by
    calc d ≤ 2*short.card := first
         _ ≤ 2*(R₀.card*800^M) := Nat.mul_le_mul_left _ many
         _ = _ := by ring
  have fourLoss : 4*moveLoss M ≤ R₀.card := by
    have scaled : (4*moveLoss M)*(2*800^M) ≤ R₀.card*(2*800^M) := by
      calc _ = 8*moveLoss M*800^M := by ring
           _ ≤ d := large
           _ ≤ 2*R₀.card*800^M := enough
           _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right scaled (by positivity)
  have density : d≤R.card*(4*800^M) := by
    calc d ≤ (2*R₀.card)*800^M := enough
         _ ≤ (4*R.card)*800^M := Nat.mul_le_mul_right _ (by omega)
         _ = _ := by ring
  refine ⟨U,lab',R,ut,bound,disjoint_left.mpr (fun c hc => (mem_sdiff.mp (mem_filter.mp (chosen c (sub hc))).1).2),
    density,fixed,internal,?_,?_⟩
  · intro x xt
    by_cases xu : x∈U
    · rw [internal x xu]; simp
    have rare := few_crossing_at_unmoved f lab T A R₀ frequency xt xu
    have small := card_le_card (subset_crossing f lab sub x)
    have after := moved x xu
    change (crossingColors f lab' R x).card ≤ (crossingColors f lab R x).card+U.card at after
    have cap := Nat.mul_le_mul_right R₀.card five
    omega
  · intro x xt
    have xu : x∉U := fun h => xt (ut h)
    have small := card_le_card (subset_crossing f lab (subset_univ R) x)
    exact (moved x xu).trans (Nat.add_le_add small bound)

end Overfull.BoundaryRecords
