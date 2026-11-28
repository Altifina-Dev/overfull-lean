import Overfull.FiveMatching

/-! The exceptional system has ten physical edges, twenty endpoints in
all, and at most three original ports at any single assigned label. -/

namespace Overfull.FiveActual.Exceptional

open Finset ContractCircuit FiveCorners ColorCircuits
open RepairFive (Edge tail head touches)
open private mem_bank from Overfull.FiveActual
open private one from Overfull.FiveResidualCuts

variable {P E : Type} {A : System L P E} {R : Finset E} (X : Exceptional A R)
variable (loopless : ∀ e∈R,(A.left e).1≠(A.right e).1)

include X loopless in
theorem card_ten : R.card=10 := by
  classical
  have eq := X.chart.partition_sum loopless (fun _=>(1:ℕ))
  have bank (j : Edge) : (X.chart.bank j).card=1 := one X j
  simpa [bank] using eq

private theorem incident_type (i : L) (j : Edge) (e : E) (he : e∈X.chart.bank j) :
    incident A (X.order i) e ↔ touches i j=true := by
  have hb : e∈(actual A R).bank (X.order (tail j)) (X.order (head j)) := by
    change e∈(actual (FourLabel.changeParts A X.group) R).bank (X.order (tail j)) (X.order (head j)) at he
    rwa [coarsen_bank] at he
  have orient := ((mem_bank _ _ _ _ _).mp hb).2.2
  rcases orient with ⟨l,r⟩|⟨l,r⟩
  · simp [incident,l,r,touches]
  · simp [incident,l,r,touches,or_comm]

include loopless in
theorem four_here (i : L) : (R.filter (incident A (X.order i))).card=4 := by
  classical
  let w (e : E) : ℕ := if incident A (X.order i) e then 1 else 0
  have eq := X.chart.partition_sum loopless w
  have bank (j : Edge) : ∑ e∈X.chart.bank j,w e = if touches i j then 1 else 0 := by
    let k : ℕ := if touches i j then 1 else 0
    calc
      _ = ∑ _e∈X.chart.bank j,k := by
        apply sum_congr rfl; intro e he
        simp only [w,k,X.incident_type i j e he]
      _ = _ := by simp [k,show (X.chart.bank j).card=1 from one X j]
  simp_rw [bank] at eq
  have all : ∀ i : L, (∑ j : Edge, if touches i j then (1:ℕ) else 0)=4 := by decide
  rw [all] at eq
  simpa [w] using eq

include loopless in
private theorem hit_info {p : P} {i : L} {e : E} (he : e∈R) (h : Hits A (i,p) e) :
    incident A i e ∧ partAt A i e=p := by
  rcases h with left|right
  · have hl : (A.left e).1=i := congrArg Prod.fst left
    exact ⟨Or.inl hl,by simpa [partAt,hl] using congrArg Prod.snd left⟩
  · have hr : (A.right e).1=i := congrArg Prod.fst right
    have hl : (A.left e).1≠i := fun h=>loopless e he (h.trans hr.symm)
    exact ⟨Or.inr hr,by simpa [partAt,hl] using congrArg Prod.snd right⟩

include loopless in
/-- The endpoints may be measured after any further identification,
for instance at the original ends before private-leaf detachment. -/
theorem at_most_three {W : Type*} [DecidableEq W] (i : L) (project : P→W) :
    ((R.filter (incident A (X.order i))).image (fun e=>project (partAt A (X.order i) e))).card≤3 := by
  classical
  let S := R.filter (incident A (X.order i))
  let tag (e : E) := project (partAt A (X.order i) e)
  obtain ⟨p,e,f,he,hf,ne,here,there⟩ := X.same_port i
  obtain ⟨eI,eP⟩ := hit_info loopless he here
  obtain ⟨fI,fP⟩ := hit_info loopless hf there
  have selE : e∈S := mem_filter.mpr ⟨he,eI⟩
  have selF : f∈S := mem_filter.mpr ⟨hf,fI⟩
  have same : tag e=tag f := congrArg project (eP.trans fP.symm)
  have sub : S.image tag⊆(S.erase e).image tag := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    by_cases eq : v=e
    · subst v; exact mem_image.mpr ⟨f,mem_erase.mpr ⟨ne.symm,selF⟩,same.symm⟩
    · exact mem_image.mpr ⟨v,mem_erase.mpr ⟨eq,hv⟩,rfl⟩
  have bound := (card_le_card sub).trans card_image_le
  rw [card_erase_of_mem selE,show S.card=4 from X.four_here loopless i] at bound
  exact bound

include X loopless in
theorem at_most_twenty {W : Type*} [DecidableEq W] (project : Port L P→W) :
    (R.biUnion (fun e=>{project (A.left e),project (A.right e)})).card≤20 := by
  classical
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _e∈R,2 := by apply sum_le_sum; intro e _; exact card_le_two
    _ = 20 := by simp [X.card_ten loopless]

end Overfull.FiveActual.Exceptional
