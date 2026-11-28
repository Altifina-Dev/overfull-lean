import Overfull.FiveDonor
import Overfull.FiveExceptional

/-! Select a physical anchor for an exceptional system and a donor
circuit. Its two neighbor-pair cuts are crossed, at most three donor
edges avoid it, and every donor port there is fresh for the residual. -/

namespace Overfull.FiveActual

open Finset ContractCircuit FiveCorners ColorCircuits
open RepairFive (neighbors isolates)
open private size meets from Overfull.RepairFive
open private incident_card from Overfull.FiveDonor

variable {P E : Type*} {A : System L P E} {R : Finset E}

def Fresh (A : System L P E) (R : Finset E) (c : Circuit A) (v : L) :=
  ∀ p : Port L P, p.1=v → ∀ e∈c.edges, Hits A p e → ∀ f∈R, ¬Hits A p f

namespace Exceptional

variable (X : Exceptional A R)

private noncomputable def mask (c : Circuit A) (i : L) : Bool :=
  decide (X.order i∈visited A c)

private theorem size_mask (c : Circuit A) : size (X.mask c)=c.edges.card := by
  classical
  have nd : ((List.finRange 5).filter (X.mask c)).Nodup := (List.nodup_finRange _).filter _
  have set : ((List.finRange 5).filter (X.mask c)).toFinset = (visited A c).toFinset.map X.order.symm.toEmbedding := by
    ext i
    simp only [List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,mask,decide_eq_true_eq,Finset.mem_map]
    constructor
    · intro hi; exact ⟨X.order i,Multiset.mem_toFinset.mpr hi,X.order.symm_apply_apply i⟩
    · rintro ⟨j,hj,eq⟩
      have rep : X.order i=j := by simp only [←eq,Equiv.coe_toEmbedding,Equiv.apply_symm_apply]
      simpa only [rep] using Multiset.mem_toFinset.mp hj
  change ((List.finRange 5).filter (X.mask c)).length=c.edges.card
  have distinct : (visited A c).Nodup := c.simple
  rw [←List.toFinset_card_of_nodup nd,set,Finset.card_map,Multiset.toFinset_card_of_nodup distinct,visited_card]

private theorem fresh_unvisited (c : Circuit A) (loopless : ∀ e∈c.edges,(A.left e).1≠(A.right e).1)
    (v : L) (absence : v∉visited A c) : Fresh A R c v := by
  classical
  have count : (c.edges.filter (incident A v)).card=0 := by
    rw [incident_card A c.edges loopless,circuit_incidences,Multiset.count_eq_zero.mpr absence,mul_zero]
  intro p pv e he hits f hf
  have inc : incident A v e := hits.elim (fun h => Or.inl ((congrArg Prod.fst h).trans pv))
    (fun h => Or.inr ((congrArg Prod.fst h).trans pv))
  have pos := Multiset.card_pos_iff_exists_mem.mpr ⟨e,Multiset.mem_filter.mpr ⟨he,inc⟩⟩
  omega

private theorem diff_sides (s : L→Bool) (i : L) (b : Bool) (iso : isolates i b s=true)
    (x y : L) (first : neighbors i true x=true) (second : neighbors i false y=true) : s x≠s y := by
  have colors : ∀ i x y : L, ∀ b : Bool, neighbors i true x=true → neighbors i false y=true →
      neighbors i b x≠neighbors i b y := by decide
  have a := List.all_eq_true.mp iso x (by simp)
  have z := List.all_eq_true.mp iso y (by simp)
  have ax : (s x != s i)=neighbors i b x := beq_iff_eq.mp a
  have az : (s y != s i)=neighbors i b y := beq_iff_eq.mp z
  intro eq
  exact colors i x y b first second (ax.symm.trans ((congrArg (fun t : Bool => t != s i) eq).trans az))

/-- The two donor hypotheses of the absorption lemma produce one anchor
with all three properties used in the repair. -/
theorem anchor (c : Circuit A) (loopless : ∀ e∈c.edges,(A.left e).1≠(A.right e).1)
    (eligible : c.edges.card≤3 ∨ ∃ v∈visited A c, Fresh A R c v) :
    ∃ i : L, Fresh A R c (X.order i) ∧ (c.edges.filter (fun e => ¬incident A (X.order i) e)).card≤3 ∧
      ∀ (s : L→Bool) (b : Bool), isolates i b s=true →
        2≤slack A c.edges (fun v => s (X.order.symm v)) (fun _=>false) := by
  classical
  have crossed (i : L) (both : meets (X.mask c) (neighbors i true) ∧ meets (X.mask c) (neighbors i false)) :
      ∀ (s : L→Bool) (b : Bool), isolates i b s=true →
        2≤slack A c.edges (fun v => s (X.order.symm v)) (fun _=>false) := by
    obtain ⟨x,_,hx⟩ := List.any_eq_true.mp both.1
    obtain ⟨y,_,hy⟩ := List.any_eq_true.mp both.2
    obtain ⟨ox,hx⟩ := Bool.and_eq_true_iff.mp hx
    obtain ⟨oy,hy⟩ := Bool.and_eq_true_iff.mp hy
    have vx : X.order x∈visited A c := by simpa [mask] using ox
    have vy : X.order y∈visited A c := by simpa [mask] using oy
    intro s b iso
    apply crosses_twice A c _ vx vy
    simpa using diff_sides s i b iso x y hx hy
  by_cases small : c.edges.card≤3
  · have atStart : c.start.1∈visited A c := Multiset.mem_cons_self _ _
    have two := two_incidences A c loopless _ atStart
    have bound := Multiset.card_le_card (Multiset.filter_le (incident A c.start.1) c.edges)
    have sz : size (X.mask c)=2 ∨ size (X.mask c)=3 := by rw [X.size_mask]; omega
    obtain ⟨i,hole,atRed,atBlue⟩ := RepairFive.short_anchor _ sz
    have none : X.order i∉visited A c := by simpa [mask] using hole
    exact ⟨i,fresh_unvisited c loopless _ none,
      (Multiset.card_le_card (Multiset.filter_le _ _)).trans small,crossed _ ⟨atRed,atBlue⟩⟩
  · obtain ⟨w,hw,clean⟩ := eligible.resolve_left small
    let i := X.order.symm w
    have iw : X.order i=w := X.order.apply_symm_apply _
    have sz : 4≤size (X.mask c) := by rw [X.size_mask]; omega
    have use : X.mask c i=true := by simp [mask,iw,hw]
    have both := RepairFive.long_anchor _ i sz use
    have count := two_incidences A c loopless w hw
    have split := congrArg Multiset.card (Multiset.filter_add_not (incident A w) c.edges)
    rw [Multiset.card_add] at split
    have total := ColorCircuits.circuit_length A c
    simp at total
    refine ⟨i,iw.symm ▸ clean,?_,crossed i both⟩
    rw [iw]; omega

end Exceptional
end Overfull.FiveActual
