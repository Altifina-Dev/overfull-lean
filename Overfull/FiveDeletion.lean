import Overfull.FiveWeights

/-! Each of the five canonical alternating four-cycles lifts to compatible
physical edge occurrences. Native irreducibility therefore forces all five
negative cut witnesses required by the multiplicity-one calculation. -/

namespace Overfull.FiveActual.Chart

open Finset ContractCircuit FiveCorners
open RepairFive (Label Edge tail head red cutSlack part)
open CircuitReduction (removed removeCycle ownCut nontrivial)
open private sides Mask represent from Overfull.CircuitReduction
open private cut_bounds from Overfull.FourLabel
open private mem_bank from Overfull.FiveActual

variable {P E : Type*} {A : System L P E} {es : Finset E} (C : Chart A es)

private def node (i : L) (k : Fin 4) : L :=
  i + match k.val with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 3

private def leg (i : L) (k : Fin 4) : Edge :=
  let base := (match k.val with | 0 => i+1 | 1 => i+2 | 2 => i+3 | _ => i+1 : L).val
  ⟨base + (if k.val%2=0 then 0 else 5),by
    have b : base<5 := Fin.isLt _
    split <;> omega⟩

private theorem geometry : ∀ i : L,
    (tail (leg i 0) = node i 0 ∧ head (leg i 0) = node i 1 ∧ red (leg i 0)=true) ∧
    (tail (leg i 1) = node i 1 ∧ head (leg i 1) = node i 2 ∧ red (leg i 1)=false) ∧
    (tail (leg i 2) = node i 3 ∧ head (leg i 2) = node i 2 ∧ red (leg i 2)=true) ∧
    (tail (leg i 3) = node i 0 ∧ head (leg i 3) = node i 3 ∧ red (leg i 3)=false) := by decide

private theorem nodes_injective : ∀ i, Function.Injective (node i) := by unfold Function.Injective; decide
private theorem legs_injective : ∀ i, Function.Injective (leg i) := by unfold Function.Injective; decide

private theorem oriented {i : Edge} {e : E} (h : e∈C.bank i) :
    Route A (C.endpoint (tail i) (red i)) (C.endpoint (head i) (red i)) {e} 0 := by
  rcases C.endpoints h with ⟨left,right⟩|⟨left,right⟩
  · rw [←left,←right]; exact .forward e
  · rw [←left,←right]; exact .backward e

private def legsBag (edges : Fin 4 → E) : Multiset E := {edges 0}+{edges 1}+{edges 2}+{edges 3}

private theorem lift_cycle (i : L) (edges : Fin 4 → E) (inBank : ∀ k, edges k ∈ C.bank (leg i k)) :
    ∃ c : Circuit A, c.edges=legsBag edges ∧ 0<c.edges.card := by
  have first := C.oriented (inBank 0)
  have second := C.oriented (inBank 1)
  have third := (C.oriented (inBank 2)).reverse
  have fourth := (C.oriented (inBank 3)).reverse
  obtain ⟨⟨t0,h0,c0⟩,⟨t1,h1,c1⟩,⟨t2,h2,c2⟩,⟨t3,h3,c3⟩⟩ := geometry i
  rw [t0,h0,c0] at first
  rw [t1,h1,c1] at second
  rw [t2,h2,c2] at third
  rw [t3,h3,c3] at fourth
  have r1 := Route.join first second rfl (C.separate _)
  have r2 := Route.join r1 third rfl (Ne.symm (C.separate _))
  have r3 := Route.join r2 fourth rfl (C.separate _)
  have inj : Function.Injective edges := by
    intro j k eq
    by_contra ne
    exact disjoint_left.mp (C.separated _ _ ((legs_injective i).ne ne)) (inBank j) (eq ▸ inBank k)
  let c : Circuit A := { start := C.endpoint (node i 0) true
                         finish := C.endpoint (node i 0) false
                         edges := legsBag edges
                         interior := ((0+{C.perm (node i 1)}+0)+{C.perm (node i 2)}+0)+{C.perm (node i 3)}+0
                         walk := r3
                         closed := rfl
                         allowed := Ne.symm (C.separate _)
                         simple := by
                           simp [endpoint,Multiset.singleton_add,C.perm.injective.eq_iff,(nodes_injective i).eq_iff]
                         distinctEdges := by simp [legsBag,Multiset.singleton_add,inj.eq_iff] }
  exact ⟨c,rfl,by simp [c,legsBag]⟩

private def canonScore (s : L → Bool) (v : L) (b : Bool) (e : Edge) :=
  score (s (tail e)) (s (head e)) (part v b e)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 20000 in
private theorem deletion_score : ∀ (m : Mask) (i v : L) (b : Bool),
    cutSlack (removed i) (sides m) v b =
      canonScore (sides m) v b (leg i 0) + canonScore (sides m) v b (leg i 1) +
      canonScore (sides m) v b (leg i 2) + canonScore (sides m) v b (leg i 3) := by decide

private theorem four_slack (s : L → Bool) (i v : L) (b : Bool) (edges : Fin 4 → E)
    (inside : ∀ k, edges k ∈ C.bank (leg i k)) :
    slack A (legsBag edges) (C.side s) (portMark A (C.endpoint v b)) = cutSlack (removed i) s v b := by
  have table := deletion_score (s 0,s 1,s 2,s 3,s 4) i v b
  rw [represent] at table
  rw [table]
  simp only [legsBag,slack,Multiset.map_add,Multiset.map_singleton,Multiset.sum_add,Multiset.sum_singleton,
    C.score_copy (inside 0),C.score_copy (inside 1),C.score_copy (inside 2),C.score_copy (inside 3),canonScore]

/-- Every failed removal has a negative canonical weighted cut, using an
actual occurrence in each of the four distinct canonical edge classes. -/
theorem failed_removals
    (loopless : ∀ f∈es, (A.left f).1≠(A.right f).1)
    (complete : ∀ v u : L, v≠u → ∃ f∈es, joins A f v u)
    (irr : ¬Reducible A es) (i : L) :
    ∃ s v b, cutSlack (removeCycle C.weight i) s v b < 0 := by
  classical
  have pos := C.positive_weight complete
  have available (k : Fin 4) : (C.bank (leg i k)).Nonempty := card_pos.mp (pos _)
  choose edges inside using available
  obtain ⟨c,eq,card⟩ := C.lift_cycle i edges inside
  have sub : c.edges ≤ es.val := by
    apply (Multiset.le_iff_subset c.distinctEdges).mpr
    intro f hf
    rw [eq] at hf
    have either : f=edges 0 ∨ f=edges 1 ∨ f=edges 2 ∨ f=edges 3 := by simpa [legsBag,or_assoc] using hf
    rcases either with rfl | rfl | rfl | rfl <;> exact ((mem_bank _ _ _ _ _).mp (inside _)).1
  let rest := es.val-c.edges
  have assembled : rest+c.edges=es.val := tsub_add_cancel_of_le sub
  have bad : ¬Admissible A rest := fun h => irr ⟨c,rest,assembled,card,h⟩
  obtain ⟨cut,p,negative⟩ : ∃ cut p, slack A rest cut (portMark A p)<0 := by
    by_contra! no; exact bad no
  obtain ⟨v,b,ep⟩ : ∃ v b, C.endpoint v b=p := by
    by_contra! absent
    have n (f : E) (hf : f∈rest) : portMark A p f=false := by
      have all : f∈es.val := assembled ▸ Multiset.mem_add.mpr (Or.inl hf)
      rw [←Finset.mem_def,←C.cover loopless] at all
      obtain ⟨e,_,he⟩ := mem_biUnion.mp all
      rcases C.endpoints he with ⟨l,r⟩ | ⟨l,r⟩ <;> simp [portMark,l,r,absent]
    have unm : slack A rest cut (portMark A p) = slack A rest cut (fun _ => false) := by
      unfold slack; apply congrArg Multiset.sum
      apply Multiset.map_congr rfl; intro f hf; rw [n f hf]
    have bound := (cut_bounds A rest cut (fun _ => false)).2.1
    omega
  let s (j : L) := cut (C.perm j)
  have native : C.side s=cut := by funext j; simp [side,s]
  rw [←ep,←native] at negative
  have add : slack A rest (C.side s) (portMark A (C.endpoint v b)) +
      slack A c.edges (C.side s) (portMark A (C.endpoint v b)) =
      slack A es.val (C.side s) (portMark A (C.endpoint v b)) := by
    rw [←assembled]; simp [slack]
  rw [eq,C.four_slack s i v b edges inside,C.physical_slack loopless] at add
  have diff := CircuitReduction.removal_slack C.weight pos i s v b
  exact ⟨s,v,b,by omega⟩

end Overfull.FiveActual.Chart
