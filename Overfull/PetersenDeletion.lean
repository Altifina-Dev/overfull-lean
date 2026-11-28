import Overfull.PetersenReplacement
import Overfull.Critical
import Overfull.Expansion
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Delete the zeroth punctured gadget, retaining its inner-cycle vertex.
This is the four-gadget simple graph in the general sharpness example. -/

namespace Overfull.PetersenReplacement

open Finset SimpleGraph ReplacementGadget Petersen Expansion

def removedEmbed (r : ℕ) : Local r ↪ Node r :=
  ⟨fun x => (0,some x),fun _ _ h => Option.some.inj (congrArg Prod.snd h)⟩

theorem removedEmbed_apply (r : ℕ) (x : Local r) : removedEmbed r x = (0,some x) := rfl

def removed (r : ℕ) : Finset (Node r) := univ.map (removedEmbed r)
def remaining (r : ℕ) := (removed r)ᶜ

def generalGraph (r : ℕ) : SimpleGraph (remaining r) :=
  (regularGraph r).induce (↑(remaining r) : Set (Node r))

noncomputable instance (r : ℕ) : DecidableRel (generalGraph r).Adj :=
  fun x y => inferInstanceAs (Decidable ((regularGraph r).Adj x.val y.val))

theorem removed_none (r : ℕ) (i : Index) : (i,none) ∉ removed r := by simp [removed,removedEmbed_apply]

theorem removed_some (r : ℕ) (i : Index) (x : Local r) : (i,some x) ∈ removed r ↔ i=0 := by
  simp [removed,removedEmbed_apply,eq_comm]

theorem remaining_none (r : ℕ) (i : Index) : (i,none) ∈ remaining r :=
  mem_compl.mpr (removed_none _ _)

theorem remaining_some (r : ℕ) (i : Index) (x : Local r) : (i,some x) ∈ remaining r ↔ i≠0 := by
  simp only [remaining,mem_compl,removed_some]

def hub (r : ℕ) (i : Index) : remaining r := ⟨(i,none),remaining_none r i⟩

def coreVertex (r : ℕ) (i : Index) (hi : i≠0) (x : Local r) : remaining r :=
  ⟨(i,some x),(remaining_some _ _ _).mpr hi⟩

theorem removed_card (r : ℕ) : (removed r).card = 2*((r+3)/2)+1 := by
  simp [removed, Local, Core, ZMod.card]

theorem general_order_raw (r : ℕ) : Fintype.card (remaining r) = 4*(2*((r+3)/2)+1)+5 := by
  rw [Fintype.card_coe,remaining,card_compl,removed_card,order]
  omega

theorem general_order (r : ℕ) : Fintype.card (remaining r) =
    if Even (r+3) then 4*(r+3)+9 else 4*(r+3)+5 := by
  rw [general_order_raw]
  split <;> rename_i e <;> rw [Nat.even_iff] at e <;> omega

theorem general_no_overfull (r : ℕ) : NoOverfull (generalGraph r) (r+3) :=
  noOverfull_of_copy (SimpleGraph.Copy.induce (regularGraph r) (↑(remaining r) : Set (Node r))) (no_overfull r)

theorem general_connected (r : ℕ) : (generalGraph r).Connected := by
  let G := generalGraph r
  have inner (i : Index) : G.Adj (hub r i) (hub r (i+2)) := ⟨.inl false,rfl⟩
  have ring (i : Index) : G.Reachable (hub r 0) (hub r i) := by
    have h₂ := (inner 0).reachable
    have h₄ := h₂.trans (inner 2).reachable
    have h₁ := h₄.trans (inner 4).reachable
    have h₃ := h₁.trans (inner 1).reachable
    fin_cases i
    · rfl
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
  have reach (v : remaining r) : G.Reachable (hub r 0) v := by
    rcases v with ⟨⟨i,_|x⟩,hv⟩
    · exact ring i
    · have hi := (remaining_some r i x).mp hv
      let s : Slot r := .inr 0
      have link : G.Adj (hub r i) (coreVertex r i hi (port s)) := ⟨s,rfl⟩
      let f : punctured (palette (r+3)) →g G := ⟨coreVertex r i hi,core_edge i⟩
      exact ((ring i).trans link.reachable).trans
        (((punctured_connected (r+3)).preconnected (port s) x).map f)
  let _ : Nonempty (remaining r) := ⟨hub r 0⟩
  exact ⟨fun x y => (reach x).symm.trans (reach y)⟩

theorem into_slots (r : ℕ) (A : Finset (Node r)) (v : Node r) :
    into (regularGraph r) A v = (univ.filter fun s : Slot r => step v s ∈ A).card := by
  symm
  apply card_bij (fun s _ => step v s)
  · intro s hs
    exact mem_filter.mpr ⟨(mem_filter.mp hs).2,⟨s,rfl⟩⟩
  · exact fun _ _ _ _ h => step_injective v h
  · intro w hw
    obtain ⟨inside,s,rfl⟩ := mem_filter.mp hw
    exact ⟨s,mem_filter.mpr ⟨mem_univ _,inside⟩,rfl⟩

theorem general_degree_slots (r : ℕ) (v : remaining r) :
    (generalGraph r).degree v = (univ.filter fun s : Slot r => step v.val s ∈ remaining r).card := by
  rw [← into_slots,← SimpleGraph.card_neighborFinset_eq_degree]
  apply card_bij (fun y _ => y.val)
  · intro y hy
    exact mem_filter.mpr ⟨y.property,((generalGraph r).mem_neighborFinset _ _).mp hy⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro y hy
    obtain ⟨inside,adj⟩ := mem_filter.mp hy
    exact ⟨⟨y,inside⟩,((generalGraph r).mem_neighborFinset _ _).mpr adj,rfl⟩

theorem general_degree_sum_slots (r : ℕ) (v : remaining r) :
    (generalGraph r).degree v + (univ.filter fun s : Slot r => step v.val s ∈ removed r).card = r+3 := by
  rw [general_degree_slots,add_comm]
  simpa only [remaining,mem_compl,card_univ,slot_count] using
    (card_filter_add_card_filter_not (s := univ) (fun s : Slot r => step v.val s ∈ removed r))

theorem general_deficiency_slots (r : ℕ) (v : remaining r) :
    r+3-(generalGraph r).degree v = (univ.filter fun s : Slot r => step v.val s ∈ removed r).card := by
  have h := general_degree_sum_slots r v
  omega

theorem step_removed_core_exits (r : ℕ) (x : Local r) (s : Slot r) :
    step (0,some x) s ∈ remaining r ↔ x=port s := by
  by_cases e : x=port s
  · subst x
    rcases s with (_|_)|s <;> simp [step,outerExit,remaining_some,remaining_none]
  · simp [step,e,remaining_some]

theorem general_degree_two (r : ℕ) : (generalGraph r).degree (hub r 0) = 2 := by
  rw [general_degree_slots,card_filter]
  change (∑ s : Slot r, if innerExit 0 s ∈ remaining r then 1 else 0) = 2
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  simp [innerExit,remaining_some,remaining_none]

theorem general_maxDegree (r : ℕ) : (generalGraph r).maxDegree = r+3 := by
  apply le_antisymm ((generalGraph r).maxDegree_le_of_forall_degree_le _ (fun v => by
    have h := general_degree_sum_slots r v
    omega))
  apply le_trans _ ((generalGraph r).degree_le_maxDegree (hub r 1))
  rw [general_degree_slots]
  have h (s : Slot r) : step (hub r 1).val s ∈ remaining r := by
    rcases s with (_|_)|s <;> simp [hub,step,innerExit,remaining_some,remaining_none]
  rw [filter_true_of_mem (fun s _ => h s),card_univ,slot_count]

theorem removed_cut_size (r : ℕ) : (∑ x ∈ removed r, into (regularGraph r) (remaining r) x) = r+3 := by
  simp only [removed,sum_map,removedEmbed_apply,into_slots,step_removed_core_exits,card_filter]
  rw [sum_comm]
  simp
  omega

theorem general_edge_count (r : ℕ) :
    2*(generalGraph r).edgeFinset.card = (r+3)*(Fintype.card (remaining r)-1) := by
  have symmetry := between_comm (regularGraph r) (remaining r) (removed r)
  unfold between at symmetry
  have eq : (∑ v ∈ remaining r, into (regularGraph r) (removed r) v) =
      ∑ v ∈ removed r, into (regularGraph r) (remaining r) v := by exact_mod_cast symmetry
  have cut : (∑ v : remaining r, into (regularGraph r) (removed r) v.val) = r+3 := by
    rw [← removed_cut_size,← eq]
    exact sum_attach _ _
  have total := sum_congr (s₁ := (univ : Finset (remaining r))) rfl
    (fun v _ => (general_degree_sum_slots r v))
  simp only [sum_add_distrib, ← into_slots, cut, sum_const,card_univ,smul_eq_mul,
    SimpleGraph.sum_degrees_eq_twice_card_edges] at total
  have pos : 0 < Fintype.card (remaining r) := Fintype.card_pos_iff.mpr ⟨hub r 0⟩
  have he : Fintype.card (remaining r) - 1 + 1 = Fintype.card (remaining r) := by omega
  have mul := congrArg (fun n => n*(r+3)) he
  rw [Nat.add_mul,one_mul] at mul
  rw [← Nat.mul_add] at total
  exact (Nat.add_right_cancel (total.trans mul.symm)).trans (Nat.mul_comm _ _)

/-- Every boundary incidence of the deleted gadget is the joining edge at
its port. This also identifies the missing neighbours of each survivor. -/
theorem neighbor_removed_iff (r : ℕ) (v : remaining r) (x : Local r) :
    (regularGraph r).Adj v.val (0,some x) ↔ ∃ s : Slot r, x=port s ∧ v.val=outerExit 0 s := by
  constructor
  · intro h
    obtain ⟨s,eq⟩ := h.symm
    have portEq := (step_removed_core_exits r x s).mp (eq ▸ v.property)
    exact ⟨s,portEq,by simpa [step,portEq] using eq.symm⟩
  · rintro ⟨s,rfl,eq⟩
    apply SimpleGraph.Adj.symm
    exact ⟨s,by simp [step,eq]⟩

theorem erased_core_adj_iff (r : ℕ) (x y : Local r) :
    (regularGraph r).Adj (0,some x) (0,some y) ↔ (punctured (palette (r+3))).Adj x y := by
  refine ⟨?_,core_edge 0⟩
  intro edge
  obtain ⟨s,hs⟩ := edge
  have diff : x ≠ port s := by
    intro eq
    have e := (step_removed_core_exits r x s).mpr eq
    rw [hs] at e
    exact (remaining_some _ _ _).mp e rfl
  have hy : 2*port s-x=y := by simpa [step,diff] using hs
  have ne := mate_ne (port s) (some x)
  have mids := round_mate (port s) (some x)
  simp [mate,diff,hy] at ne
  simp [mate,diff,hy,ReplacementGadget.round] at mids
  exact (punctured_adj _ _ _).mpr ⟨Ne.symm ne,mids ▸ (label r s).property⟩

end Overfull.PetersenReplacement
