import Overfull.FiveColors

/-! Identify the two globally aligned color classes with the standard
complementary pentagons used in the multiplicity calculation. -/

namespace Overfull.FiveCorners

open Finset
open RepairFive (Label Edge tail head red)

variable {E P : Type*} (G : Banks E P)

private abbrev Mask := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool

private def encode (f : L → L → Bool) : Mask :=
  (f 0 1,f 0 2,f 0 3,f 0 4,f 1 2,f 1 3,f 1 4,f 2 3,f 2 4,f 3 4)

private def graph (m : Mask) (u v : L) : Bool :=
  match (min u v).val, (max u v).val with
  | 0, 1 => m.1
  | 0, 2 => m.2.1
  | 0, 3 => m.2.2.1
  | 0, 4 => m.2.2.2.1
  | 1, 2 => m.2.2.2.2.1
  | 1, 3 => m.2.2.2.2.2.1
  | 1, 4 => m.2.2.2.2.2.2.1
  | 2, 3 => m.2.2.2.2.2.2.2.1
  | 2, 4 => m.2.2.2.2.2.2.2.2.1
  | 3, 4 => m.2.2.2.2.2.2.2.2.2
  | _, _ => false

private theorem graph_encode (f : L → L → Bool) (hs : ∀ v u, f v u = f u v) (u v : L) (uv : u≠v) :
    graph (encode f) u v = f u v := by
  fin_cases u <;> fin_cases v <;> first | exact (uv rfl).elim | rfl | exact hs _ _

private theorem graph_diag (m : Mask) : ∀ v : L, graph m v v = false := by
  intro v; fin_cases v <;> rfl

private def cycle (i : Fin 12) (v : L) : L :=
  match i.val with
  | 0 => ([0,1,2,3,4] : List L).get ⟨v.val,v.isLt⟩
  | 1 => ([0,1,2,4,3] : List L).get ⟨v.val,v.isLt⟩
  | 2 => ([0,1,3,2,4] : List L).get ⟨v.val,v.isLt⟩
  | 3 => ([0,1,3,4,2] : List L).get ⟨v.val,v.isLt⟩
  | 4 => ([0,1,4,2,3] : List L).get ⟨v.val,v.isLt⟩
  | 5 => ([0,1,4,3,2] : List L).get ⟨v.val,v.isLt⟩
  | 6 => ([0,2,1,3,4] : List L).get ⟨v.val,v.isLt⟩
  | 7 => ([0,2,1,4,3] : List L).get ⟨v.val,v.isLt⟩
  | 8 => ([0,2,3,1,4] : List L).get ⟨v.val,v.isLt⟩
  | 9 => ([0,2,4,1,3] : List L).get ⟨v.val,v.isLt⟩
  | 10 => ([0,3,1,2,4] : List L).get ⟨v.val,v.isLt⟩
  | _ => ([0,3,2,1,4] : List L).get ⟨v.val,v.isLt⟩

private theorem cycle_perm : ∀ i, Function.Bijective (cycle i) := by
  unfold Function.Bijective Function.Injective Function.Surjective; decide

private def two (m : Mask) (v : L) : Prop := (univ.filter (fun u => graph m v u = true)).card = 2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem all_cycles : ∀ m : Mask, (∀ v, two m v) → ∃ i : Fin 12,
    ∀ e : Edge, graph m (cycle i (tail e)) (cycle i (head e)) = red e := by
  unfold two
  decide

private theorem exhaustive_labels : ∀ (v a b c d : L), Five v a b c d → ∀ u,
    u=v ∨ u=a ∨ u=b ∨ u=c ∨ u=d := by unfold Five; decide

/-- Every two-regular simple graph on five labels consists of one
pentagon. The complementary color consists of the chords in this order. -/
theorem order_colors (color : L → L → Bool) (sym : ∀ v u, color v u = color u v)
    (degreeTwo : ∀ v, ∃ a b c d, Five v a b c d ∧ color v a = true ∧ color v b = true ∧
      color v c = false ∧ color v d = false) :
    ∃ σ : L ≃ L, ∀ e : Edge, color (σ (tail e)) (σ (head e)) = red e := by
  have two_at (v : L) : two (encode color) v := by
    obtain ⟨a,b,c,d,five,ha,hb,hc,hd⟩ := degreeTwo v
    have dif : v≠a ∧ v≠b ∧ v≠c ∧ v≠d ∧ a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d := by
      simp [Five,List.nodup_cons] at five; tauto
    obtain ⟨va,vb,vc,vd,ab,ac,ad,bc,bd⟩ := dif
    have all : (univ.filter (fun u => graph (encode color) v u = true)) = {a,b} := by
      ext u
      rcases exhaustive_labels _ _ _ _ _ five u with rfl | rfl | rfl | rfl | rfl
      · simp [graph_diag,va,vb]
      · simp [graph_encode color sym _ _ va,ha]
      · simp [graph_encode color sym _ _ vb,hb]
      · simp [graph_encode color sym _ _ vc,hc,ac.symm,bc.symm]
      · simp [graph_encode color sym _ _ vd,hd,ad.symm,bd.symm]
    simp [two,all,ab]
  obtain ⟨i,hi⟩ := all_cycles (encode color) two_at
  let σ := Equiv.ofBijective (cycle i) (cycle_perm i)
  refine ⟨σ,?_⟩
  intro e
  have ends : ∀ e : Edge, tail e ≠ head e := by decide
  exact (graph_encode color sym _ _ (σ.injective.ne (ends e))).symm.trans (hi e)

/-- In canonical pentagon order, both ends of every physical edge copy
have the part assigned to its red or blue class. The parts at a label
are distinct. -/
theorem pentagon_banks (h : Terminal G) :
    ∃ (σ : L ≃ L) (port : L → Bool → P), (∀ i, port i true ≠ port i false) ∧
      ∀ e : Edge, inPart G (σ (tail e)) (σ (head e)) (port (tail e) (red e)) ∧
        inPart G (σ (head e)) (σ (tail e)) (port (head e) (red e)) := by
  obtain ⟨color,sym,hv⟩ := aligned_banks G h
  choose a b c d p q data using hv
  have deg (v : L) : ∃ a b c d, Five v a b c d ∧ color v a = true ∧ color v b = true ∧
      color v c = false ∧ color v d = false := by
    obtain ⟨dist,_,ha,hb,hc,hd,_⟩ := data v
    exact ⟨_,_,_,_,dist,ha,hb,hc,hd⟩
  obtain ⟨σ,order⟩ := order_colors color sym deg
  let port (i : L) (t : Bool) := if t then p (σ i) else q (σ i)
  have label (i j : L) (ne : i≠j) : inPart G (σ i) (σ j) (port i (color (σ i) (σ j))) := by
    obtain ⟨dist,_,ha,hb,hc,hd,hA,hB,hC,hD,_⟩ := data (σ i)
    rcases exhaustive_labels _ _ _ _ _ dist (σ j) with eq | eq | eq | eq | eq
    · exact (ne (σ.injective eq.symm)).elim
    · simpa [port,eq,ha] using hA
    · simpa [port,eq,hb] using hB
    · simpa [port,eq,hc] using hC
    · simpa [port,eq,hd] using hD
  refine ⟨σ,port,fun i => (data (σ i)).2.1,?_⟩
  intro e
  have ends : ∀ e : Edge, tail e ≠ head e := by decide
  have hl := label _ _ (ends e)
  have hr := label _ _ (ends e).symm
  rw [order] at hl
  rw [sym _ _,order] at hr
  exact ⟨hl,hr⟩

end Overfull.FiveCorners
