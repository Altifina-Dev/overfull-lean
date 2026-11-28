import Overfull.ReplacementGadget
import Overfull.MatchingCover

/-! The five-gadget simple graph in the regular sharpness construction. -/

namespace Overfull.PetersenReplacement

open Finset SimpleGraph ReplacementGadget Petersen

/-- The two outer-cycle ports and the r+1 distinct spoke ports. -/
abbrev Slot (r : ℕ) := Bool ⊕ Fin (r+1)
abbrev Local (r : ℕ) := Core ((r+3)/2)
abbrev Node (r : ℕ) := Index × Option (Local r)

theorem slot_count (r : ℕ) : Fintype.card (Slot r) = r+3 := by simp [Slot,Fintype.card_sum]; omega

noncomputable def label (r : ℕ) : Slot r ≃ palette (r+3) :=
  Fintype.equivOfCardEq (by rw [slot_count,Fintype.card_coe,palette_card])

noncomputable def port {r : ℕ} (s : Slot r) : Local r := (label r s).val

theorem port_injective (r : ℕ) : Function.Injective (@port r) :=
  fun _ _ h => (label r).injective (Subtype.ext h)

private theorem offsets : ∀ i : Index, (i+1+4=i ∧ i+4+1=i ∧ i+2+3=i ∧ i+3+2=i) ∧
    i+1≠i ∧ i+2≠i ∧ i+3≠i ∧ i+4≠i ∧ i+2≠i+3 := by decide

noncomputable def outerExit {r : ℕ} (i : Index) : Slot r → Node r
  | .inl false => (i+4,some (port (.inl true)))
  | .inl true => (i+1,some (port (.inl false)))
  | .inr _ => (i,none)

noncomputable def innerExit {r : ℕ} (i : Index) : Slot r → Node r
  | .inl false => (i+2,none)
  | .inl true => (i+3,none)
  | .inr s => (i,some (port (.inr s)))

/-- A core vertex replaces its one missing mate by the boundary edge at its
port. A core vertex outside the port set keeps all its internal mates. -/
noncomputable def step {r : ℕ} : Node r → Slot r → Node r
  | (i,none), s => innerExit i s
  | (i,some x), s => if x=port s then outerExit i s else (i,some (2*port s-x))

private theorem exit_external {r : ℕ} (i : Index) (s : Slot r) (y : Local r) :
    outerExit i s ≠ (i,some y) := by
  obtain ⟨_,a,_,_,b,_⟩ := offsets i
  rcases s with (_|_)|s <;> simp [outerExit,a,b]

private theorem reflected_label {r : ℕ} (x : Local r) (s : Slot r) (h : x ≠ port s) :
    middle x (2*port s-x) = port s := by
  simpa [ReplacementGadget.round,mate,h] using round_mate (port s) (some x)

private theorem step_ne {r : ℕ} (v : Node r) (s : Slot r) : step v s ≠ v := by
  rcases v with ⟨i,_|x⟩
  · obtain ⟨_,_,a,b,_,_⟩ := offsets i
    rcases s with (_|_)|s <;> simp [step,innerExit,a,b]
  · by_cases h : x=port s
    · simpa [step,h] using exit_external i s x
    · have ne := mate_ne (port s) (some x)
      simpa [step,mate,h] using ne

private theorem inner_injective {r : ℕ} (i : Index) : Function.Injective (@innerExit r i) := by
  intro s t eq
  rcases s with (_|_)|a <;> rcases t with (_|_)|b <;>
    simp_all [innerExit,(offsets i).2.2.2.2.2,Ne.symm (offsets i).2.2.2.2.2,
      (port_injective r).eq_iff]

theorem step_injective {r : ℕ} (v : Node r) : Function.Injective (step v) := by
  rcases v with ⟨i,_|x⟩
  · exact inner_injective i
  intro s t eq
  by_cases hs : x=port s <;> by_cases ht : x=port t
  · exact port_injective r (hs.symm.trans ht)
  · have neq : port s ≠ port t := fun h => ht (hs.trans h)
    exact (exit_external i s _ (by simpa [step,hs,neq] using eq)).elim
  · have neq : port t ≠ port s := fun h => hs (ht.trans h)
    exact (exit_external i t _ (by simpa [step,ht,neq] using eq.symm)).elim
  · have h : 2*port s-x=2*port t-x := by simpa [step,hs,ht] using eq
    exact port_injective r ((reflected_label x s hs).symm.trans
      ((congrArg (middle x) h).trans (reflected_label x t ht)))

theorem reversible {r : ℕ} (v : Node r) (s : Slot r) : ∃ t, step (step v s) t = v := by
  rcases v with ⟨i,_|x⟩
  · obtain ⟨⟨_,_,a,b⟩,_⟩ := offsets i
    rcases s with (_|_)|s
    · exact ⟨.inl true,by simp [step,innerExit,a]⟩
    · exact ⟨.inl false,by simp [step,innerExit,b]⟩
    · exact ⟨.inr s,by simp [step,innerExit,outerExit]⟩
  · by_cases h : x=port s
    · subst x
      obtain ⟨⟨a,b,_,_⟩,_⟩ := offsets i
      rcases s with (_|_)|s
      · exact ⟨.inl true,by simp [step,outerExit,b]⟩
      · exact ⟨.inl false,by simp [step,outerExit,a]⟩
      · exact ⟨.inr s,by simp [step,outerExit,innerExit]⟩
    · have ne : 2*port s-x≠port s := fun eq => h (by linear_combination -eq)
      exact ⟨s,by simp [step,h,ne]⟩

def regularGraph (r : ℕ) : SimpleGraph (Node r) where
  Adj x y := ∃ s, step x s=y
  symm.symm x _ := by rintro ⟨s,rfl⟩; exact reversible x s
  loopless.irrefl x := by rintro ⟨s,h⟩; exact step_ne x s h

noncomputable instance (r : ℕ) : DecidableRel (regularGraph r).Adj := Classical.decRel _

theorem regular (r : ℕ) : (regularGraph r).IsRegularOfDegree (r+3) := by
  intro x
  let f (s : Slot r) : (regularGraph r).neighborSet x := ⟨step x s,s,rfl⟩
  have inj : Function.Injective f := fun _ _ e => step_injective x (congrArg Subtype.val e)
  have sur : Function.Surjective f := by rintro ⟨_,s,rfl⟩; exact ⟨s,rfl⟩
  rw [← SimpleGraph.card_neighborSet_eq_degree,← Fintype.card_of_bijective ⟨inj,sur⟩,slot_count]

theorem order (r : ℕ) : Fintype.card (Node r) = 5*(2*((r+3)/2)+2) := by
  rw [Fintype.card_prod,Fintype.card_fin,gadget_order]

theorem order_parity (r : ℕ) : Fintype.card (Node r) =
    if Even (r+3) then 5*(r+3)+10 else 5*(r+3)+5 := by
  rw [order]
  split <;> rename_i h <;> rw [Nat.even_iff] at h <;> omega

theorem core_edge {r : ℕ} (i : Index) {x y : Local r} (edge : (punctured (palette (r+3))).Adj x y) :
    (regularGraph r).Adj (i,some x) (i,some y) := by
  obtain ⟨hne,mem⟩ := (punctured_adj _ _ _).mp edge
  let s := (label r).symm ⟨middle x y,mem⟩
  have eq : port s=middle x y := congrArg Subtype.val ((label r).apply_symm_apply ⟨_,mem⟩)
  have mateEq := mate_round (x := some x) (y := some y) (fun eq => hne (Option.some.inj eq))
  change (if x=middle x y then none else some (2*middle x y-x)) = some y at mateEq
  split at mateEq
  · contradiction
  · rename_i h
    refine ⟨s,?_⟩
    change (if x=port s then outerExit i s else (i,some (2*port s-x)))=_
    rw [eq]
    split
    · contradiction
    · exact congrArg (fun z => (i,z)) mateEq

theorem connected (r : ℕ) : (regularGraph r).Connected := by
  let G := regularGraph r
  have inner (i : Index) : G.Adj (i,none) (i+2,none) := ⟨.inl false,rfl⟩
  have allInner (i : Index) : G.Reachable (0,none) (i,none) := by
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
  have all (x : Node r) : G.Reachable (0,none) x := by
    rcases x with ⟨i,_|x⟩
    · exact allInner i
    · let s : Slot r := .inr 0
      have link : G.Adj (i,none) (i,some (port s)) := ⟨s,rfl⟩
      let emb : punctured (palette (r+3)) →g G :=
        ⟨fun x => (i,some x),core_edge i⟩
      exact ((allInner i).trans link.reachable).trans
        (((punctured_connected (r+3)).preconnected (port s) x).map emb)
  exact ⟨fun x y => (all x).symm.trans (all y)⟩

open Petersen.DoubleCover

/-- In a single-spoke Petersen matching, these are the two local directions
at each cluster and each inner vertex. A missing direction denotes its spoke. -/
private def direction (inner : Bool) (j i : Index) : Option Bool :=
  if i=j then none else
    if inner then some (!decide (i=j+1 ∨ i=j+2)) else some (decide (i=j+1 ∨ i=j+3))

private def encode {r : ℕ} (t : Fin (r+1)) : Option Bool → Slot r
  | none => .inr t
  | some b => .inl b

private theorem enc_left {r : ℕ} (t : Fin (r+1)) (k : Option Bool) (b : Bool) :
    encode t k = .inl b ↔ k = some b := by cases k <;> simp [encode]

private theorem enc_right {r : ℕ} (t s : Fin (r+1)) (k : Option Bool) :
    encode t k = .inr s ↔ k = none ∧ t=s := by cases k <;> simp [encode]

def selected {r : ℕ} (inner : Bool) : Row r → Index → Slot r
  | .inl (.inl j), i => encode 0 (direction inner j i)
  | .inl (.inr _), _ => .inr 0
  | .inr (s,_), _ => .inr s.succ

private structure Agreement {r : ℕ} (o n : Index → Slot r) : Prop where
  prev : ∀ i, o i = .inl false → o (i+4) = .inl true
  next : ∀ i, o i = .inl true → o (i+1) = .inl false
  forward : ∀ i, n i = .inl false → n (i+2) = .inl true
  backward : ∀ i, n i = .inl true → n (i+3) = .inl false
  spoke : ∀ i t, o i = .inr t ↔ n i = .inr t

private theorem agree {r : ℕ} (a : Row r) : Agreement (selected false a) (selected true a) := by
  rcases a with (j|_)|⟨s,b⟩
  · have h : ∀ j i : Index,
        (direction false j i = some false → direction false j (i+4) = some true) ∧
        (direction false j i = some true → direction false j (i+1) = some false) ∧
        (direction true j i = some false → direction true j (i+2) = some true) ∧
        (direction true j i = some true → direction true j (i+3) = some false) ∧
        (direction false j i = none ↔ direction true j i = none) := by decide
    refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_,fun i t => ?_⟩
    · simpa only [selected,enc_left] using (h j i).1
    · simpa only [selected,enc_left] using (h j i).2.1
    · simpa only [selected,enc_left] using (h j i).2.2.1
    · simpa only [selected,enc_left] using (h j i).2.2.2.1
    · simp only [selected,enc_right,(h j i).2.2.2.2]
  · constructor <;> simp [selected]
  · constructor <;> simp [selected]

/-- The row matching uses the same round throughout a punctured gadget.
Its exposed port takes the joining edge selected by the Petersen row. -/
noncomputable def rowMate {r : ℕ} (a : Row r) : Node r → Node r
  | (i,none) => innerExit i (selected true a i)
  | (i,some x) => step (i,some x) (selected false a i)

theorem row_involutive {r : ℕ} (a : Row r) : Function.Involutive (rowMate a) := by
  rintro ⟨i,_|x⟩
  · obtain ⟨⟨_,_,u,v⟩,_⟩ := offsets i
    cases h : selected true a i with
    | inl b => cases b with
      | false => simp [rowMate,h,innerExit,(agree a).forward i h,u]
      | true => simp [rowMate,h,innerExit,(agree a).backward i h,v]
    | inr s => simp [rowMate,h,innerExit,step,(agree a).spoke i s |>.mpr h,outerExit]
  · let s := selected false a i
    by_cases eq : x=port s
    · subst x
      obtain ⟨⟨u,v,_,_⟩,_⟩ := offsets i
      cases sel : selected false a i with
      | inl b => cases b with
        | false => simp [rowMate,s,sel,step,outerExit,(agree a).prev i sel,v]
        | true => simp [rowMate,s,sel,step,outerExit,(agree a).next i sel,u]
      | inr j => simp [rowMate,s,sel,step,outerExit,(agree a).spoke i j |>.mp sel,innerExit]
    · have ne : 2*port s-x≠port s := fun h => eq (by linear_combination -h)
      change rowMate a (step (i,some x) s) = _
      simp [step,eq,ne,rowMate,s] at *

private theorem selected_twice {r : ℕ} (inner : Bool) (i : Index) (s : Slot r) :
    (univ.filter fun a : Row r => selected inner a i = s).card = 2 := by
  rw [card_filter]
  cases s with
  | inl b =>
    have check : ∀ (p b : Bool) (i : Index),
        (∑ j : Index, if direction p j i = some b then 1 else 0) = (2:ℕ) := by decide
    simpa [Fintype.sum_sum_type,selected,enc_left] using check inner b i
  | inr s =>
    have row (a : Row r) : (if selected inner a i = .inr s then 1 else 0) = spoke a i s := by
      rcases a with (j|_)|⟨t,b⟩
      · have h : ∀ (p : Bool) (j i : Index), direction p j i = none ↔ i=j := by decide
        simp only [selected,enc_right,h,spoke,eq_comm (a := (0 : Fin (r+1))) (b := s)]
      · simp [selected,spoke,eq_comm]
      · simp [selected,spoke,eq_comm]
    simpa only [row] using covers_each_spoke_twice i s

private noncomputable def rowsBetween {r : ℕ} (x y : Node r) : Finset (Row r) :=
  univ.filter fun a => rowMate a x = y

private theorem rows_symm {r : ℕ} (x y : Node r) : rowsBetween x y = rowsBetween y x := by
  ext a
  simp only [rowsBetween,mem_filter,mem_univ,true_and]
  exact ⟨fun h => h ▸ (row_involutive a x), fun h => h ▸ (row_involutive a y)⟩

private theorem two_rows {r : ℕ} (x y : Node r) (adj : (regularGraph r).Adj x y) :
    (rowsBetween x y).card = 2 := by
  obtain ⟨s,rfl⟩ := adj
  rcases x with ⟨i,_|x⟩
  · change (univ.filter fun a : Row r => step (i,none) (selected true a i) = step (i,none) s).card = 2
    simpa only [(step_injective (i,none)).eq_iff] using selected_twice true i s
  · change (univ.filter fun a : Row r => step (i,some x) (selected false a i) = step (i,some x) s).card = 2
    simpa only [(step_injective (i,some x)).eq_iff] using selected_twice false i s

theorem no_overfull (r : ℕ) : NoOverfull (regularGraph r) (r+3) := by
  let colors : Sym2 (Node r) → Finset (Row r) := Sym2.lift ⟨rowsBetween,rows_symm⟩
  apply noOverfull_of_double_matching_cover (regularGraph r) (rows r) (fun e => colors e.val)
  · rintro ⟨a,ha⟩
    induction a using Sym2.inductionOn with
    | _ x y => exact two_rows x y ha
  · rintro ⟨e,h⟩ ⟨f,g⟩ adj
    obtain ⟨ne,x,hx,hx'⟩ := lineGraph_adj_iff_exists.mp adj
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
    obtain ⟨z,rfl⟩ := Sym2.mem_iff_exists.mp hx'
    apply Finset.disjoint_left.mpr
    intro a hy hz
    have yz : y=z := (show rowMate a x=y from (mem_filter.mp hy).2).symm.trans (mem_filter.mp hz).2
    subst z
    exact ne rfl

end Overfull.PetersenReplacement
