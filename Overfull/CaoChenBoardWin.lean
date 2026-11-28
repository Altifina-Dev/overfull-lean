import Overfull.CaoChenBoardMoves

/-! Soundness of finite branching certificates for marked Kempe changes. -/
namespace Overfull.CaoChen.Board
open Finset SimpleGraph LeanPool.Vizing

def Win (s : Diagram) : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] {D : ℕ} {G : SimpleGraph V}
  (L : Labels V D), ¬G.lineGraph.Colorable D → ∀ c : PEC G (Fin D), Holds L c s → False

theorem win_closed {s : Diagram} (done : closed s) : Win s :=
  fun _ _ _ {_ _} _ nc _ h => h.impossible nc done

theorem win_shift {s t : Diagram} (x y z : Port) (b : Tone) (ok : shiftOK s t x y z b) (endgame : Win t) : Win s := by
  intro V _ _ D G L nc c h
  obtain ⟨f,hf⟩ := h.shift x y z b ok
  exact endgame V L nc f hf

theorem win_paint {s t : Diagram} (u v : Port) (a b : Tone) (ok : paintOK s t u v a b) (endgame : Win t) : Win s := by
  intro V _ _ D G L nc c h
  obtain ⟨f,hf⟩ := h.paint u v a b ok
  exact endgame V L nc f hf

structure Chain where
  x : Port
  y : Port
  t : Port
  back : Tone
  deriving DecidableEq, Repr

def certified (s : Diagram) (a b : Tone) (q : Chain) : Prop :=
  same q.x q.y s.left s.right ∧ hasEdge s q.y q.t b ∧
  (q.x,a)∈s.absent ∧ (q.y,q.back)∈s.absent ∧ (q.t,q.back)∈s.absent ∧ q.back≠a ∧ q.back≠b
instance (s : Diagram) (a b : Tone) (q : Chain) : Decidable (certified s a b q) := by unfold certified; infer_instance

inductive Gate where
  | any
  | inside (v : Port)
  | outside (v : Port)
  deriving DecidableEq, Repr

def enabled : Gate → Mask → Prop
  | .any,_ => True
  | .inside v,M => v∈M
  | .outside v,M => v∉M
instance (g : Gate) (M : Mask) : Decidable (enabled g M) := by cases g <;> unfold enabled <;> infer_instance

structure Reply where
  out : Bool
  target : Diagram
  deriving DecidableEq

def swappedBy (s : Diagram) (a b : Tone) (M : Mask) (out : Bool) :=
  swapped s a b (if out then Mᶜ else M)

def valid (s : Diagram) (a b : Tone) (r : Port) (cs : List Chain) (g : Gate) (moves : List Reply) : Prop :=
  cs.all (fun q => decide (certified s a b q))=true ∧
    ∀ M : Mask, feasible s a b r (cs.map (fun u => (u.x,u.t))) M → enabled g M →
    moves.any (fun e => decide (closed (swappedBy s a b M e.out) ∨ refines (swappedBy s a b M e.out) e.target))=true

instance (s : Diagram) (a b : Tone) (r : Port) (cs : List Chain) (g : Gate) (moves : List Reply) :
    Decidable (valid s a b r cs g moves) := by unfold valid; infer_instance

private theorem apply_valid {V : Type} [Fintype V] [DecidableEq V] {D : ℕ} {G : SimpleGraph V}
    (L : Labels V D) (nc : ¬G.lineGraph.Colorable D) (c : PEC G (Fin D)) {s : Diagram} (h : Holds L c s)
    (a b : Tone) (r : Port) (cs : List Chain) (g : Gate) (moves : List Reply)
    (check : valid s a b r cs g moves) (win : ∀ e∈moves, Win e.target)
    (trigger : enabled g (component L c a b r)) : False := by
  classical
  unfold valid at check
  simp only [List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at check
  have links := h.feasible nc a b r (cs.map fun u => (u.x,u.t)) (by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    obtain ⟨gap,edge,hx,hy,ht,ha,hb⟩ := check.1 q hq
    exact h.reaches nc gap edge ⟨hx,hy,ht⟩ ha hb)
  obtain ⟨e,he,answer⟩ := check.2 _ links trigger
  obtain ⟨f,hf⟩ := h.swap a b r e.out
  exact answer.elim (fun over => hf.impossible nc over) (fun sub => win e he V L nc f (hf.weaken sub))

theorem win_swap {s : Diagram} (a b : Tone) (r : Port) (cs : List Chain) (moves : List Reply)
    (ok : valid s a b r cs .any moves) (win : ∀ e∈moves, Win e.target) : Win s := by
  intro V _ _ D G L nc c h
  exact apply_valid L nc c h a b r cs .any moves ok win trivial

theorem win_split {s : Diagram} (a b : Tone) (u v : Port) (cs : List Chain) (one two : List Reply)
    (on : valid s a b u cs (.inside v) one) (off : valid s a b v cs (.outside u) two)
    (w1 : ∀ e∈one, Win e.target) (w2 : ∀ e∈two, Win e.target) : Win s := by
  intro V _ _ D G L nc c h
  classical
  by_cases same : v∈component L c a b u
  · exact apply_valid L nc c h a b u cs (.inside v) one on w1 same
  · have apart : u∉component L c a b v := fun bad =>
      same ((component_mem ..).mpr ((component_mem ..).mp bad).symm)
    exact apply_valid L nc c h a b v cs (.outside u) two off w2 apart

end Overfull.CaoChen.Board
