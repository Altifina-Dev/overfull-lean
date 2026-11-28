import Overfull.CaoChenBoard

/-! Checked updates of the local diagram and the alternating-chain
implication used after moving the uncolored edge. -/
namespace Overfull.CaoChen.Board
open SimpleGraph Finset LeanPool.Vizing
variable {V : Type} [DecidableEq V] {D : ℕ} {G : SimpleGraph V}
  {L : Labels V D} {c : PEC G (Fin D)} {s t : Diagram}

def same (i j u v : Port) : Prop := (i=u ∧ j=v) ∨ (i=v ∧ j=u)
instance (i j u v : Port) : Decidable (same i j u v) := by unfold same; infer_instance

def hasEdge (s : Diagram) (i j : Port) (a : Tone) : Prop :=
  ⟨i,j,a⟩∈s.edges ∨ ⟨j,i,a⟩∈s.edges
instance (s : Diagram) (i j : Port) (a : Tone) : Decidable (hasEdge s i j a) := by unfold hasEdge; infer_instance

omit [DecidableEq V] in
theorem Holds.colored (h : Holds L c s) {i j a} (hc : hasEdge s i j a) :
    c.col (L.node i) (L.node j)=some (L.ink a) := hc.elim (h.edge _) (fun hm => (c.col_symm ..).trans (h.edge _ hm))

omit [DecidableEq V] in
theorem Holds.holeAt (h : Holds L c s) {i j} (ok : same i j s.left s.right) : Hole c (L.node i) (L.node j) := by
  rcases ok with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.hole
  · exact h.hole.reverse c

omit [DecidableEq V] in
private theorem edge_ne {i j u v : Port} (off : ¬same i j u v) :
    s(L.node i,L.node j)≠s(L.node u,L.node v) := fun eq => off ((Sym2.eq_iff.mp eq).elim
      (fun h => Or.inl ⟨L.node.injective h.1,L.node.injective h.2⟩)
      (fun h => Or.inr ⟨L.node.injective h.1,L.node.injective h.2⟩))

def shiftOK (s t : Diagram) (x y z : Port) (b : Tone) : Prop :=
  same x y s.left s.right ∧ hasEdge s x z b ∧ (y,b)∈s.absent ∧ same t.left t.right x z ∧
  (∀ e∈t.edges, (same e.src e.dst x y ∧ e.ink=b) ∨
    (¬same e.src e.dst x y ∧ ¬same e.src e.dst x z ∧ hasEdge s e.src e.dst e.ink)) ∧
  (∀ p∈t.absent, (p.1=z ∧ p.2=b) ∨ (p∈s.absent ∧ (p.1≠y ∨ p.2≠b)))

instance (s t : Diagram) (x y z : Port) (b : Tone) : Decidable (shiftOK s t x y z b) := by
  unfold shiftOK
  infer_instance

theorem Holds.shift (h : Holds L c s) (x y z : Port) (b : Tone) (ok : shiftOK s t x y z b) :
    ∃ f : PEC G (Fin D), Holds L f t := by
  obtain ⟨gap,use,unused,ends,rows,cols⟩ := ok
  obtain ⟨f,hole,hit,other,cx,cy,cz⟩ := shift_hole (h.holeAt gap) (h.colored use) (h.free _ unused)
  refine ⟨f,⟨?_,?_,?_⟩⟩
  · rcases ends with ⟨a,d⟩|⟨a,d⟩
    · simpa only [a,d] using hole
    · simpa only [a,d] using hole.reverse f
  · intro e he
    rcases rows e he with ⟨eq,col⟩|⟨one,two,old⟩
    · rw [col]
      rcases eq with ⟨a,d⟩|⟨a,d⟩
      · simpa only [a,d] using hit
      · simpa only [a,d] using (f.col_symm _ _).trans hit
    · exact (other _ _ (edge_ne one) (edge_ne two)).trans (h.colored old)
  · rintro ⟨v,a⟩ hp
    rcases cols _ hp with ⟨rfl,rfl⟩|⟨old,keep⟩
    · exact (cz _).mpr (Or.inr rfl)
    · have free := h.free _ old
      by_cases vx : v=x
      · subst v; exact (cx _).mpr free
      by_cases vy : v=y
      · subst v; exact (cy _).mpr ⟨free,L.ink.injective.ne (keep.resolve_left (by simp))⟩
      by_cases vz : v=z
      · subst v; exact (cz _).mpr (Or.inl free)
      intro w col
      have off {j : Port} (ne : v≠j) : s(L.node v,w)≠s(L.node x,L.node j) := fun eq =>
        (Sym2.eq_iff.mp eq).elim (fun h => vx (L.node.injective h.1)) (fun h => ne (L.node.injective h.1))
      exact free w ((other _ _ (off vy) (off vz)).symm.trans col)

def paintOK (s t : Diagram) (u v : Port) (a b : Tone) : Prop :=
  hasEdge s u v b ∧ (u,a)∈s.absent ∧ (v,a)∈s.absent ∧ a≠b ∧
  ¬same s.left s.right u v ∧ same t.left t.right s.left s.right ∧
  t.edges.all (fun e => decide ((same e.src e.dst u v ∧ e.ink=a) ∨
    (¬same e.src e.dst u v ∧ hasEdge s e.src e.dst e.ink)))=true ∧
  t.absent.all (fun p => decide (((p.1=u ∨ p.1=v) ∧ p.2=b) ∨
    (p∈s.absent ∧ ((p.1≠u ∧ p.1≠v) ∨ p.2≠a))))=true

instance (s t : Diagram) (u v : Port) (a b : Tone) : Decidable (paintOK s t u v a b) := by
  unfold paintOK
  infer_instance

theorem Holds.paint (h : Holds L c s) (u v : Port) (a b : Tone) (ok : paintOK s t u v a b) :
    ∃ f : PEC G (Fin D), Holds L f t := by
  unfold paintOK at ok
  simp only [List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨edge,fu,fv,ab,diff,ends,rows,cols⟩ := ok
  have old := h.colored edge
  let f := c.setEdge (L.ink a) (c.col_adj old) (h.free _ fu) (h.free _ fv)
  have at_edge : f.col (L.node u) (L.node v)=some (L.ink a) := PEC.updFun_left ..
  have off {i j : V} (hh : s(i,j)≠s(L.node u,L.node v)) : f.col i j=c.col i j :=
    PEC.updFun_of_ne _ (fun eq => hh (Sym2.eq_iff.mpr eq))
  have gap : Hole f (L.node s.left) (L.node s.right) :=
    ⟨h.hole.1,(off (edge_ne diff)).trans h.hole.2.1,
     fun i j adj ne => c.extends_setEdge _ _ _ _ _ _ (h.hole.2.2 i j adj ne)⟩
  have neg : L.ink a≠L.ink b := L.ink.injective.ne ab
  have free_old (w : V) (atE : w=L.node u ∨ w=L.node v) : f.IsFree w (L.ink b) := by
    intro g hg
    by_cases same : s(w,g)=s(L.node u,L.node v)
    · rcases Sym2.eq_iff.mp same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact neg (Option.some.inj (at_edge.symm.trans hg))
      · exact neg (Option.some.inj (at_edge.symm.trans ((f.col_symm ..).trans hg)))
    · have was := (off same).symm.trans hg
      apply same
      rcases atE with rfl|rfl
      · exact Sym2.eq_iff.mpr (Or.inl ⟨rfl,c.col_proper was old⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨rfl,c.col_proper was ((c.col_symm ..).trans old)⟩)
  refine ⟨f,⟨?_,?_,?_⟩⟩
  · rcases ends with ⟨x,y⟩|⟨x,y⟩
    · simpa only [x,y] using gap
    · simpa only [x,y] using gap.reverse f
  · intro e he
    rcases rows e he with ⟨eq,col⟩|⟨diff,old⟩
    · rw [col]
      rcases eq with ⟨x,y⟩|⟨x,y⟩
      · simpa only [x,y] using at_edge
      · simpa only [x,y] using (f.col_symm ..).trans at_edge
    · exact (off (edge_ne diff)).trans (h.colored old)
  · rintro ⟨w,d⟩ hp
    rcases cols _ hp with ⟨atE,rfl⟩|⟨hv,keep⟩
    · exact free_old _ (atE.imp (congrArg L.node) (congrArg L.node))
    · have free := h.free _ hv
      intro j use
      by_cases eq : s(L.node w,j)=s(L.node u,L.node v)
      · rcases Sym2.eq_iff.mp eq with ⟨left,rfl⟩|⟨right,rfl⟩
        · have wu := L.node.injective left
          subst w
          exact (L.ink.injective.ne (keep.resolve_left (by simp))) (Option.some.inj (use.symm.trans at_edge))
        · have wv := L.node.injective right
          subst w
          exact (L.ink.injective.ne (keep.resolve_left (by simp))) (Option.some.inj (use.symm.trans ((f.col_symm ..).trans at_edge)))
      · exact free j ((off eq).symm.trans use)

omit [DecidableEq V] in
theorem Holds.reaches {x y a b h : _} (sc : Holds L c s) (notcol : ¬G.lineGraph.Colorable D)
    {w : Port} (gap : same x y s.left s.right) (color : hasEdge s y w b)
    (free : (x,a)∈s.absent ∧ (y,h)∈s.absent ∧ (w,h)∈s.absent) (ha : h≠a) (hb : h≠b) :
    (c.kempeGraph (L.ink a) (L.ink b)).Reachable (L.node x) (L.node w) := by
  classical
  exact forced_terminal (sc.holeAt gap) notcol (sc.colored color) (sc.free _ free.1)
    (sc.free _ free.2.1) (sc.free _ free.2.2) (L.ink.injective.ne ha) (L.ink.injective.ne hb)

end Overfull.CaoChen.Board
