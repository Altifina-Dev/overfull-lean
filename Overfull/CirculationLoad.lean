import Overfull.CirculationEndpoints
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Incidence and padding estimates for the distributed auxiliary multigraph. -/

namespace Overfull.FormalCirculation.Load

open Finset Overfull.Cube Endpoints
open scoped Classical

variable {E V : Type} {k r : ℕ} (tail head : E → V) (g : V → Point k) (color : E → Fin r)

/-- Count raw private occurrences in both directions, before padding. -/
noncomputable def raw (l : Link V k r) :=
  Nat.card (Token k r tail head g color l false) + Nat.card (Token k r tail head g color l true)

def touches (x : Vertex V k r) (l : Link V k r) : Prop :=
  (linkEnds g l).1=x ∨ (linkEnds g l).2=x

private def explicitEnds : Link V k r → Vertex V k r × Vertex V k r
  | .inl (v,a) => (.inl v,.inr (.inr a))
  | .inr (.inl v) => (.inl v,.inr (.inl (g v)))
  | .inr (.inr (.inl (p,a))) => (.inr (.inl p),.inr (.inr a))
  | .inr (.inr (.inr h)) => (.inr (.inl h.val.2),.inr (.inl (flip k h.val.1 h.val.2)))

private theorem unroll (l : Link V k r) : linkEnds g l=explicitEnds g l := by
  rcases l with (⟨u,a⟩ | u | ⟨p,a⟩ | q) <;> rfl

open scoped Classical in
noncomputable def incident [Fintype V] (w : Link V k r → ℕ) (x : Vertex V k r) :=
  ∑ l, if touches g x l then w l else 0

private theorem old_parts (v : V) (l : Link V k r) :
    touches g (.inl v) l ↔
      (match l with
       | .inl (u,_) => u=v
       | .inr (.inl u) => u=v
       | _ => False) := by
  rcases l with (⟨u,a⟩ | u | ⟨p,a⟩ | q) <;> simp [touches,unroll,explicitEnds]

private theorem cube_parts (p : Point k) (l : Link V k r) :
    touches g (.inr (.inl p)) l ↔
      (match l with
       | .inl _ => False
       | .inr (.inl u) => g u=p
       | .inr (.inr (.inl (q,_))) => q=p
       | .inr (.inr (.inr h)) => h.val.2=p ∨ flip k h.val.1 h.val.2=p) := by
  rcases l with (⟨u,a⟩ | u | ⟨q,a⟩ | h) <;> simp [touches,unroll,explicitEnds]

private theorem label_parts (a : Label r) (l : Link V k r) :
    touches g (.inr (.inr a)) l ↔
      (match l with
       | .inl (_,b) => b=a
       | .inr (.inl _) => False
       | .inr (.inr (.inl (_,b))) => b=a
       | .inr (.inr (.inr _)) => False) := by
  rcases l with (⟨u,b⟩ | u | ⟨q,b⟩ | h) <;> simp [touches,unroll,explicitEnds]

private theorem sum_on_rows {I J : Type} [Fintype I] [Fintype J] (w : I → J → ℕ) (i : I) :
    (∑ u, ∑ v, if u=i then w u v else 0) = ∑ j, w i j := by
  classical
  trans ∑ u, if u=i then ∑ j, w u j else 0
  · apply sum_congr rfl
    intro u _
    by_cases hu : u=i <;> simp [hu]
  · simp

private theorem at_old [Fintype V] (w : Link V k r → ℕ) (v : V) :
    incident g w (.inl v)=(∑ a, w (.inl (v,a))) + w (.inr (.inl v)) := by
  classical
  unfold incident
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,old_parts]
  rw [sum_on_rows]
  simp

private theorem at_label [Fintype V] (w : Link V k r → ℕ) (a : Label r) :
    incident g w (.inr (.inr a))=(∑ v, w (.inl (v,a))) + ∑ p, w (.inr (.inr (.inl (p,a)))) := by
  classical
  unfold incident
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,label_parts]
  simp

private theorem at_cube [Fintype V] (w : Link V k r → ℕ) (p : Point k) :
    incident g w (.inr (.inl p)) =
      (∑ v, if g v=p then w (.inr (.inl v)) else 0) +
      (∑ a, w (.inr (.inr (.inl (p,a))))) +
      ∑ h : Horizontal k, if h.val.2=p ∨ flip k h.val.1 h.val.2=p then w (.inr (.inr (.inr h))) else 0 := by
  classical
  unfold incident
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,cube_parts]
  rw [sum_on_rows]
  simp [Nat.add_assoc]

noncomputable def count {U : Type*} (P : U → Prop) := Nat.card {u // P u}

private theorem partition [Fintype E] {I : Type} [Fintype I] (f : E → I) (P : E → Prop) :
    (∑ i, count (fun e => P e ∧ f e=i))=count P := by
  classical
  let eqv : ((i : I) × {e // P e ∧ f e=i}) ≃ {e // P e} :=
    { toFun := fun z => ⟨z.2.val,z.2.property.1⟩
      invFun := fun z => ⟨f z.val,⟨z.val,z.property,rfl⟩⟩
      left_inv := by rintro ⟨i,e,good,rfl⟩; rfl
      right_inv := by intro z; rfl }
  simpa only [count,Nat.card_eq_fintype_card,Fintype.card_sigma] using Fintype.card_congr eqv

private theorem collect_first [Fintype E] {I : Type} [Fintype I] (f : E → I) (P : E → Prop) :
    (∑ i, count (fun e => f e=i ∧ P e))=count P := by
  simpa only [and_comm] using partition f P

private theorem raw_old_label [Fintype E] (v : V) (a : Label r) :
    raw tail head g color (.inl (v,a)) =
      2*(count (fun e => head e=v ∧ Sum.inl (color e)=a) +
         count (fun e => tail e=v ∧ Sum.inl (color e)=a)) := by
  classical
  simp [raw,Token,count,Nat.card_eq_fintype_card,two_mul]

private theorem raw_old_cube (v : V) :
    raw tail head g color (.inr (.inl v))=count (fun e => head e=v)+count (fun e => tail e=v) := rfl

private theorem raw_cube_label [Fintype E] (p : Point k) (a : Label r) :
    raw tail head g color (.inr (.inr (.inl (p,a)))) =
      count (fun e => g (head e)=p ∧ Sum.inl (color e)=a) +
      count (fun e => g (tail e)=p ∧ Sum.inl (color e)=a) + 2*(schedule k).length := by
  classical
  simp [raw,Token,count,Nat.card_eq_fintype_card,Time]
  omega

/-- The total private incidence at an original vertex, including both directions
of its old-to-label links and its old-to-cube link, is exactly three times
the total degree of that vertex in the input. -/
theorem old_raw [Fintype E] [Fintype V] (v : V) :
    incident g (raw tail head g color) (.inl v) =
      3*(count (fun e => head e=v)+count (fun e => tail e=v)) := by
  rw [at_old,raw_old_cube]
  simp only [raw_old_label,← Finset.mul_sum,Finset.sum_add_distrib]
  rw [partition,partition]
  omega

/-- Exact incidence at a label. Every request of that label contributes six
copies, and every cube point contributes two copies at each time. -/
theorem label_raw [Fintype E] [Fintype V] (a : Label r) :
    incident g (raw tail head g color) (.inr (.inr a)) =
      6*count (fun e => Sum.inl (color e)=a) + Fintype.card (Point k)*(2*(schedule k).length) := by
  rw [at_label]
  simp only [raw_old_label,raw_cube_label,← Finset.mul_sum,Finset.sum_add_distrib]
  rw [collect_first,collect_first,collect_first,collect_first]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  let aCount := count (fun e => Sum.inl (color e)=a)
  change 2*(aCount+aCount)+(aCount+aCount+2*(Fintype.card (Point k)*(schedule k).length)) = _
  ring

/-- A horizontal representative is determined by its time and by which of the
two directions reaches a specified point. -/
private theorem horizontal_at_most (p : Point k) :
    count (fun q : Horizontal k => q.val.2=p ∨ flip k q.val.1 q.val.2=p) ≤ 2*(schedule k).length := by
  classical
  let A := {q : Horizontal k // q.val.2=p ∨ flip k q.val.1 q.val.2=p}
  let code (q : A) := (q.val.val.1,decide (q.val.val.2=p))
  have inj : Function.Injective code := by
    rintro ⟨⟨⟨t,u⟩,hu⟩,hit⟩ ⟨⟨⟨s,v⟩,hv⟩,hit'⟩ eq
    obtain ⟨rfl,bits⟩ := Prod.mk.inj eq
    have same : u=p ↔ v=p := by simpa using bits
    have fixed : Function.Injective (flip k t) := (schedule_involutive k _ (List.getElem_mem t.isLt)).injective
    have uv : u=v := by
      by_cases h : u=p
      · exact h.trans ((same.mp h).symm)
      · exact fixed ((hit.resolve_left h).trans ((hit'.resolve_left (mt same.mpr h)).symm))
    subst v
    rfl
  have bound := Fintype.card_le_of_injective code inj
  simpa [count,Nat.card_eq_fintype_card,A,Time,Nat.mul_comm] using bound

private theorem push_count [Fintype E] [Fintype V] (m : E → V) (p : Point k) :
    (∑ v, if g v=p then count (fun e => m e=v) else 0) = count (fun e => g (m e)=p) := by
  classical
  have atV v : (if g v=p then count (fun e => m e=v) else 0) =
      count (fun e => g (m e)=p ∧ m e=v) := by
    by_cases h : g v=p
    · simp only [ite_eq_left h]
      apply congrArg count
      funext e
      exact propext ⟨fun he => ⟨he ▸ h,he⟩,And.right⟩
    · simp only [ite_eq_right h]
      have empty : IsEmpty {e // g (m e)=p ∧ m e=v} := ⟨fun ⟨e,he,eq⟩ => h (eq ▸ he)⟩
      simp [count]
  exact (Finset.sum_congr rfl (fun v _ => atV v)).trans (partition m _)

/-- Bound at a cube point in terms of its two request fibers and the size of
the fixed cube schedule. -/
theorem cube_raw_le [Fintype E] [Fintype V] (p : Point k) :
    incident g (raw tail head g color) (.inr (.inl p)) ≤
      2*(count (fun e => g (head e)=p)+count (fun e => g (tail e)=p)) +
        6*Fintype.card (Label r)*(schedule k).length := by
  classical
  rw [at_cube]
  simp only [raw_old_cube,ite_add_zero,Finset.sum_add_distrib,raw_cube_label]
  rw [push_count,push_count,partition,partition]
  let P (h : Horizontal k) := h.val.2=p ∨ flip k h.val.1 h.val.2=p
  have hr (h : Horizontal k) : raw tail head g color (.inr (.inr (.inr h)))=2*Fintype.card (Label r) := by
    simp [raw,Token,Nat.card_eq_fintype_card,two_mul]
  have hm : (∑ h : Horizontal k, if P h then raw tail head g color (.inr (.inr (.inr h))) else 0) =
      count P * (2*Fintype.card (Label r)) := by
    simp_rw [hr]
    rw [← Finset.sum_filter]
    simp [count,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [hm]
  have h := Nat.mul_le_mul_right (2*Fintype.card (Label r)) (horizontal_at_most p)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  dsimp only [P] at *
  nlinarith only [h]

open scoped Classical in
noncomputable def padded [Fintype E] [Fintype V] (x : Vertex V k r) :=
  ∑ l : Present k r tail head g color, if touches g x l.val then
    Fintype.card (Slot (lastStage (height k r tail head g color l)) (Point (height k r tail head g color l+1))) else 0

/-- Padding increases the incident load by at most a logarithmic factor in
the raw load at the same vertex. Empty links add no slots. -/
theorem padded_le [Fintype E] [Fintype V] (x : Vertex V k r) :
    let d := incident g (raw tail head g color) x
    padded tail head g color x ≤ 8*(1+d.log2)*d := by
  classical
  let rawL := raw tail head g color
  let d := incident g rawL x
  let weight (l : Link V k r) := if touches g x l then rawL l else 0
  have totals : ∑ l, weight l=d := rfl
  have per (l : Present k r tail head g color) : (if touches g x l.val then
      Fintype.card (Slot (lastStage (height k r tail head g color l)) (Point (height k r tail head g color l+1))) else 0)
      ≤ 8*(1+d.log2)*weight l.val := by
    by_cases hit : touches g x l.val
    · simp only [ite_eq_left hit]
      have cap : capacity k r tail head g color l ≤ rawL l.val := by
        simp [capacity,rawL,raw,Nat.card_eq_fintype_card]
      have sub : rawL l.val ≤ d := by
        rw [← totals]
        simpa [weight,hit] using Finset.single_le_sum (s := univ) (f := weight)
          (fun i _ => Nat.zero_le (weight i)) (mem_univ l.val)
      have hl : (capacity k r tail head g color l).log2 ≤ d.log2 := by
        by_cases zero : capacity k r tail head g color l=0
        · simp [zero]
        · apply (Nat.le_log2 (show d ≠ 0 by omega)).2
          exact (Nat.log2_self_le zero).trans (cap.trans sub)
      simp only [weight,ite_eq_left hit]
      exact (link_cost k r tail head g color l).trans (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left hl _)) cap)
    · simp [hit,weight]
  have subTotal : (∑ l : Present k r tail head g color, weight l.val) ≤ d := by
    rw [← totals]
    exact Finset.sum_le_sum_of_injOn (fun l => l.val) (fun _ _ _ _ eq => Subtype.ext eq)
      (subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
  apply (Finset.sum_le_sum (fun l _ => per l)).trans
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ subTotal


/-- An unpadded request label occurs at most once at each source cube point. -/
theorem requests_of_label [Fintype E] (a : Label r)
    (proper : ∀ e f, color e=color f → g (head e)=g (head f) → e=f) :
    count (fun e => Sum.inl (color e)=a) ≤ Fintype.card (Point k) := by
  let functor (z : {e : E // Sum.inl (color e)=a}) := g (head z.val)
  have inj : Function.Injective functor := by
    intro e f h
    exact Subtype.ext (proper _ _ (Sum.inl.inj (e.property.trans f.property.symm)) h)
  simpa only [count,Nat.card_eq_fintype_card] using Fintype.card_le_of_injective functor inj

/-- The proper request coloring bounds the incident load at each label, even
when its arcs at different old vertices have the same request color. -/
theorem label_raw_le [Fintype E] [Fintype V] (a : Label r)
    (proper : ∀ e f, color e=color f → g (head e)=g (head f) → e=f) :
    incident g (raw tail head g color) (.inr (.inr a)) ≤
      (6+2*(schedule k).length)*Fintype.card (Point k) := by
  rw [label_raw]
  have cap := Nat.mul_le_mul_left 6 (requests_of_label head g color a proper)
  nlinarith only [cap]

/-- The sum of the padded slots at a vertex counts the actual incident
private copies in the directed multigraph used by the exact cover. -/
theorem padded_counts_edges [Fintype E] [Fintype V] (x : Vertex V k r) :
    let ends := edgeEnds tail head g color
    count (fun c : Copies (height k r tail head g color) =>
      (ends (.inr c)).1=x ∨ (ends (.inr c)).2=x) = padded tail head g color x := by
  classical
  change count (fun c : Copies (height k r tail head g color) =>
      (edgeEnds tail head g color (.inr c)).1=x ∨ (edgeEnds tail head g color (.inr c)).2=x) = _
  let h := height k r tail head g color
  have atSlot (l : Present k r tail head g color) (s : Slot (lastStage (h l)) (Point (h l+1))) :
      (let ends := edgeEnds tail head g color (.inr ⟨l,s⟩); ends.1=x ∨ ends.2=x) ↔ touches g x l.val := by
    cases s with
    | inl _ => rfl
    | inr _ => exact or_comm
  simp only [count,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,Fintype.sum_sigma,padded]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hit : touches g x l.val <;> simp [atSlot,hit]

end Overfull.FormalCirculation.Load
