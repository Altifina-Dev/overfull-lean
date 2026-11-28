import Overfull.FiveExceptional

/-! Delete one alternating four-cycle of an exceptional physical system.
Refining its parts can only increase the lower bounds on residual slack. -/

namespace Overfull.FiveActual

open Finset ContractCircuit FiveCorners
open RepairFive (Edge tail head red part cutSlack residual fourCycle isolates)
open private mem_bank from Overfull.FiveActual
open private leg lift_cycle legsBag four_slack from Overfull.FiveDeletion

variable {P E : Type*} {A : System L P E} {R : Finset E}

theorem coarsen_bank {Q : Type*} (A : System L P E) (f : L→P→Q) (R : Finset E) (v u : L) :
    (actual (FourLabel.changeParts A f) R).bank v u=(actual A R).bank v u := by
  ext e
  simp only [mem_bank,joins,FourLabel.changeParts,FourLabel.partMap,Function.comp_apply]

theorem refined_slack {V Q : Type*} (D : System V P E) (m : V→P→Q)
    (bag : Multiset E) (s : V→Bool) (p : Port V P) :
    slack (FourLabel.changeParts D m) bag s (portMark (FourLabel.changeParts D m) (FourLabel.partMap m p)) ≤
      slack D bag s (portMark D p) := by
  classical
  let H := FourLabel.changeParts D m
  let q := FourLabel.partMap m p
  have preserve (e : E) (hit : portMark D p e=true) : portMark H q e=true := by
    rcases (show D.left e=p ∨ D.right e=p by simpa [portMark] using hit) with l|r
    · have hl : H.left e=q := congrArg (FourLabel.partMap m) l; simp [portMark,hl]
    · have hr : H.right e=q := congrArg (FourLabel.partMap m) r; simp [portMark,hr]
  have per : ∀ a b k j : Bool, (k=true → j=true) → score a b j≤score a b k := by decide
  induction bag using Multiset.induction_on with
  | empty => simp [slack]
  | cons e es ih =>
    simp only [slack,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    exact add_le_add (per _ _ _ _ (preserve e)) ih

namespace Exceptional

variable (X : Exceptional A R)

def group (v : L) (p : P) := X.colorOfPart (X.order.symm v) p
def coarsened := FourLabel.changeParts A X.group

private theorem commutes (v : L) (e : E) (hit : incident A v e) :
    partAt X.coarsened v e=X.group v (partAt A v e) := by
  by_cases hl : (A.left e).1=v
  · simp [partAt,coarsened,FourLabel.changeParts,FourLabel.partMap,hl]
  · have hr := hit.resolve_left hl
    simp [partAt,coarsened,FourLabel.changeParts,FourLabel.partMap,hl,hr]

def chart : Chart X.coarsened R where
  perm := X.order
  port := fun _ b => b
  separate := fun _ => by decide
  physical := by
    intro i
    have ends : ∀ i : Edge, tail i≠head i := by decide
    constructor
    · intro e he
      rw [coarsened,coarsen_bank] at he
      have joined := ((mem_bank _ _ _ _ _).mp he).2.2
      have hit : incident A (X.order (tail i)) e := joined.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
      change partAt X.coarsened (X.order (tail i)) e=red i
      rw [X.commutes _ _ hit]
      simpa [group] using X.refines _ _ _ he (by simp [RepairFive.touches])
    · intro e he
      rw [coarsened,coarsen_bank,(actual A R).symm] at he
      have joined := ((mem_bank _ _ _ _ _).mp he).2.2
      have hit : incident A (X.order (head i)) e := joined.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
      change partAt X.coarsened (X.order (head i)) e=red i
      rw [X.commutes _ _ hit]
      simpa [group] using X.refines _ _ _ he (by simp [RepairFive.touches])

private theorem one (i : Edge) : X.chart.weight i=1 := by
  have ne : ∀ i : Edge, tail i≠head i := by decide
  change ((actual (FourLabel.changeParts A X.group) R).bank _ _).card=1
  rw [coarsen_bank]
  exact X.single _ _ (X.order.injective.ne (ne i))

/-- The four omitted classes are empty in this physical residual. Its
coarse cut slack equals the canonical six-edge calculation. -/
theorem delete_four (loopless : ∀ e∈R, (A.left e).1≠(A.right e).1) (i : L) :
    ∃ (c : Circuit A) (keep : Finset E),
      keep.val+c.edges=R.val ∧
      (∀ k f, f∈keep → ¬joins A f (X.order (tail (leg i k))) (X.order (head (leg i k)))) ∧
      ∀ (s : L→Bool) (v : L) (b : Bool),
        slack X.coarsened keep.val (X.chart.side s) (portMark X.coarsened (X.chart.endpoint v b)) =
          cutSlack (residual i) s v b := by
  classical
  let C := X.chart
  have available (k : Fin 4) : (C.bank (leg i k)).Nonempty := card_pos.mp (by change 0<X.chart.weight _; rw [X.one]; decide)
  choose edges inside using available
  obtain ⟨c,shape,_⟩ := lift_cycle C i edges inside
  have sub : c.edges≤R.val := by
    apply (Multiset.le_iff_subset c.distinctEdges).mpr
    intro f hf
    rw [shape] at hf
    have e : f=edges 0 ∨ f=edges 1 ∨ f=edges 2 ∨ f=edges 3 := by simpa [legsBag,or_assoc] using hf
    rcases e with rfl|rfl|rfl|rfl <;> exact ((mem_bank _ _ _ _ _).mp (inside _)).1
  let rest := R.val-c.edges
  have eq : rest+c.edges=R.val := tsub_add_cancel_of_le sub
  have nd := R.nodup
  rw [←eq] at nd
  let keep : Finset E := ⟨rest,(Multiset.nodup_add.mp nd).1⟩
  obtain ⟨raw,rawEdges⟩ := FourLabel.lift_changed_circuit A X.group c
  refine ⟨raw,keep,rawEdges.symm ▸ eq,?_,?_⟩
  · intro k f hf joined
    have orig : f∈R.val := eq ▸ Multiset.mem_add.mpr (Or.inl hf)
    have ne : ∀ j : Edge, tail j≠head j := by decide
    have member : f∈C.bank (leg i k) := (mem_bank X.coarsened R _ _ f).mpr
      ⟨orig,X.order.injective.ne (ne _),joined⟩
    have le : (C.bank (leg i k)).card≤1 := (X.one _).le
    have who := Finset.card_le_one.mp le f member (edges k) (inside k)
    have donor : edges k∈c.edges := by rw [shape]; fin_cases k <;> simp [legsBag]
    exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp nd).2.2 hf (who.symm ▸ donor)
  · intro s v b
    have physical := C.physical_slack loopless s v b
    have add : slack X.coarsened keep.val (C.side s) (portMark X.coarsened (C.endpoint v b)) +
        slack X.coarsened c.edges (C.side s) (portMark X.coarsened (C.endpoint v b)) =
        slack X.coarsened R.val (C.side s) (portMark X.coarsened (C.endpoint v b)) := by
      rw [←eq]; simp [slack,keep]
    rw [shape,four_slack C s i v b edges inside,physical] at add
    have pos (e : Edge) : 0<C.weight e := (X.one e).symm ▸ Nat.zero_lt_one
    have loss := CircuitReduction.removal_slack C.weight pos i s v b
    have unit : CircuitReduction.removeCycle C.weight i=residual i := by
      funext e
      change (X.chart.weight e - CircuitReduction.removed i e) = residual i e
      rw [X.one]
      simp only [CircuitReduction.removed,RepairFive.residual]
      cases fourCycle i e <;> rfl
    rw [unit] at loss
    change slack X.coarsened keep.val (C.side s) (portMark X.coarsened (C.endpoint v b))=_
    exact add_right_cancel (add.trans loss.symm)

end Exceptional
end Overfull.FiveActual
