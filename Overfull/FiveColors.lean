import Overfull.FiveCorners

/-! Passage from the five-label corner classification to globally consistent
colors of actual parallel classes, with their original multiplicities. -/

namespace Overfull.FiveCorners

open Finset

variable {E P : Type*} (G : Banks E P)

private structure Split (v : L) where
  a : L
  b : L
  c : L
  d : L
  p : P
  q : P
  distinct : Five v a b c d
  parts : p ≠ q
  ha : inPart G v a p
  hb : inPart G v b p
  hc : inPart G v c q
  hd : inPart G v d q

private noncomputable def selectSplit (h : Terminal G) (v : L) : Split G v :=
  Classical.choice (by
    obtain ⟨a,b,c,d,p,q,five,ne,ha,hb,hc,hd⟩ := paired_banks G h v
    exact ⟨⟨a,b,c,d,p,q,five,ne,ha,hb,hc,hd⟩⟩)

private def Split.sign {v : L} (s : Split G v) (u : L) : Bool := decide (u=s.a ∨ u=s.b)

private def Split.port {v : L} (s : Split G v) (k : Bool) : P := if k then s.p else s.q

private theorem enumerates : ∀ v a b c d : L, Five v a b c d → ∀ j,
    j=v ∨ j=a ∨ j=b ∨ j=c ∨ j=d := by unfold Five; decide

private theorem Split.membership {v u : L} (s : Split G v) (ne : v≠u) :
    inPart G v u (s.port G (s.sign G u)) := by
  have dis := s.distinct
  have dc : s.c ≠ s.a ∧ s.c ≠ s.b ∧ s.d ≠ s.a ∧ s.d ≠ s.b := by
    simp [Five,List.nodup_cons] at dis; grind
  rcases enumerates v s.a s.b s.c s.d dis u with hv | h | h | h | h
  · exact (ne hv.symm).elim
  · simpa [h,Split.sign,Split.port] using s.ha
  · simpa [h,Split.sign,Split.port] using s.hb
  · simpa [h,Split.sign,Split.port,dc.1,dc.2.1] using s.hc
  · simpa [h,Split.sign,Split.port,dc.2.2.1,dc.2.2.2] using s.hd

private theorem Split.corner_iff (h : Terminal G) {v x y : L} (s : Split G v)
    (vx : v≠x) (vy : v≠y) :
    corner G v x y ↔ s.sign G x = s.sign G y := by
  constructor
  · rintro ⟨p,hx,hy⟩
    obtain ⟨e,he⟩ := h.support _ _ vx
    obtain ⟨f,hf⟩ := h.support _ _ vy
    have eq : s.port G (s.sign G x) = s.port G (s.sign G y) :=
      ((s.membership G vx) e he).symm.trans ((hx _ he).trans ((hy _ hf).symm.trans ((s.membership G vy) f hf)))
    cases sx : s.sign G x <;> cases sy : s.sign G y <;> simp_all [Split.port,s.parts,Ne.symm s.parts]
  · intro eq
    exact ⟨_, s.membership G vx, eq.symm ▸ s.membership G vy⟩

private theorem Split.balanced (h : Terminal G) {v : L} (s : Split G v) :
    mass G v s.a + mass G v s.b = mass G v s.c + mass G v s.d := by
  classical
  have dis := s.distinct
  have neq : v ≠ s.a ∧ v ≠ s.b ∧ v ≠ s.c ∧ v ≠ s.d ∧ s.a ≠ s.b ∧ s.a ≠ s.c ∧
      s.a ≠ s.d ∧ s.b ≠ s.c ∧ s.b ≠ s.d ∧ s.c ≠ s.d := by
    simp [Five,List.nodup_cons] at dis; tauto
  obtain ⟨va,vb,vc,vd,ab,ac,ad,bc,bd,cd⟩ := neq
  have cover : (univ : Finset L) = {v,s.a,s.b,s.c,s.d} := by
    ext j; simp only [mem_univ,true_iff,mem_insert,mem_singleton]
    exact enumerates _ _ _ _ _ dis j
  have deg : degree G v = mass G v s.a + mass G v s.b + mass G v s.c + mass G v s.d := by
    simp [degree,cover,va,vb,vc,vd,ab,ac,ad,bc,bd,cd,mass,G.diag,add_assoc]
  have bound {x y : L} {p : P} (xy : x≠y) (hx : inPart G v x p) (hy : inPart G v y p) :
      mass G v x + mass G v y ≤ ∑ u, partMass G v u p := by
    calc
      _ = ∑ u ∈ ({x,y} : Finset L), partMass G v u p := by
        simp [partMass,mass,filter_eq_self.mpr hx,filter_eq_self.mpr hy,xy]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have left := bound ab s.ha s.hb
  have right := bound cd s.hc s.hd
  have a := h.localBound v s.p
  have b := h.localBound v s.q
  omega

/-- The same color occurs at both endpoints of every parallel class.
At each label exactly two neighbors have either color, all their actual
edge copies belong to its physical part, and the two total multiplicities agree. -/
theorem aligned_banks (h : Terminal G) :
    ∃ color : L → L → Bool, (∀ v u, color v u = color u v) ∧
      ∀ v, ∃ (a b c d : L) (p q : P), Five v a b c d ∧ p≠q ∧
        color v a = true ∧ color v b = true ∧ color v c = false ∧ color v d = false ∧
        inPart G v a p ∧ inPart G v b p ∧ inPart G v c q ∧ inPart G v d q ∧
        mass G v a + mass G v b = mass G v c + mass G v d := by
  let s := selectSplit G h
  let sign (v u : L) := (s v).sign G u
  have unique (v x y : L) (vx : v≠x) (xy : x≠y) (yv : y≠v) :
      CircuitReduction.OneCorner (sign v x = sign v y) (sign x v = sign x y) (sign y x = sign y v) := by
    have h' := unique_corner G h v x y vx xy yv
    have equiv : corner G y v x ↔ corner G y x v := by
      constructor <;> rintro ⟨p,h1,h2⟩ <;> exact ⟨p,h2,h1⟩
    rw [equiv,(s v).corner_iff G h vx yv.symm,(s x).corner_iff G h vx.symm xy,
      (s y).corner_iff G h xy.symm yv] at h'
    exact h'
  obtain ⟨flip,align⟩ := CircuitReduction.align_parts sign 0 unique
  refine ⟨fun v u => sign v u ^^ flip v,align,?_⟩
  intro v
  let t := s v
  have dis := t.distinct
  have neq : t.c ≠ t.a ∧ t.c ≠ t.b ∧ t.d ≠ t.a ∧ t.d ≠ t.b := by
    simp [Five,List.nodup_cons] at dis; grind
  obtain ⟨ca,cb,da,db⟩ := neq
  have sa : sign v t.a = true := by simp [sign,Split.sign,t]
  have sb : sign v t.b = true := by simp [sign,Split.sign,t]
  have sc : sign v t.c = false := by change decide (t.c=t.a ∨ t.c=t.b) = false; simp [ca,cb]
  have sd : sign v t.d = false := by change decide (t.d=t.a ∨ t.d=t.b) = false; simp [da,db]
  cases hv : flip v with
  | false =>
    refine ⟨t.a,t.b,t.c,t.d,t.p,t.q,dis,t.parts,?_,?_,?_,?_,t.ha,t.hb,t.hc,t.hd,t.balanced G h⟩
    all_goals simp [sa,sb,sc,sd,hv]
  | true =>
    have nd : Five v t.c t.d t.a t.b := by simp [Five,List.nodup_cons] at *; grind
    refine ⟨t.c,t.d,t.a,t.b,t.q,t.p,nd,t.parts.symm,?_,?_,?_,?_,t.hc,t.hd,t.ha,t.hb,(t.balanced G h).symm⟩
    all_goals simp [sa,sb,sc,sd,hv]

end Overfull.FiveCorners
