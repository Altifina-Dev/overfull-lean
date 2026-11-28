import Overfull.PetersenDeletion
import Overfull.SharpRegular

/-! A colouring after deleting the zeroth odd core would extend across it.
The colours missing on the retained graph specify a permutation of the
rounds in the deleted core. -/

namespace Overfull.PetersenReplacement
open Finset SimpleGraph Petersen

variable {r : ℕ}

private noncomputable def back (x : Node r) (s : Slot r) := (reversible x s).choose

private theorem back_eq (x : Node r) (s : Slot r) : step (step x s) (back x s) = x :=
  (reversible x s).choose_spec

private theorem back_ident {x y : Node r} {s t : Slot r}
    (xy : step x s = y) (yx : step y t = x) : back x s = t :=
  step_injective _ ((back_eq x s).trans (xy ▸ yx).symm)

private theorem from_slots (p : Node r → Slot r → Fin (r+3))
    (proper : ∀ v, Function.Injective (p v))
    (same : ∀ x y s t, step x s = y → step y t = x → p x s = p y t) :
    (regularGraph r).lineGraph.Colorable (r+3) := by
  classical
  let val (x y : Node r) := if h : (regularGraph r).Adj x y then some (p x h.choose) else none
  have on {x y : Node r} (h : (regularGraph r).Adj x y) : val x y = some (p x h.choose) := by simp [val,h]
  let f : LeanPool.Vizing.PEC (regularGraph r) (Fin (r+3)) := {
    col := val
    col_symm x y := by
      by_cases h : (regularGraph r).Adj x y
      · rw [on h,on h.symm,same x y _ _ h.choose_spec h.symm.choose_spec]
      · simp [val,h,show ¬(regularGraph r).Adj y x from fun a => h a.symm]
    col_adj := by
      intro x y c h
      by_contra hn
      simp [val,hn] at h
    col_proper := by
      intro x y z c h g
      by_cases edge : (regularGraph r).Adj x y
      · by_cases edge' : (regularGraph r).Adj x z
        · rw [on edge] at h
          rw [on edge'] at g
          have he := proper x ((Option.some.inj h).trans (Option.some.inj g).symm)
          exact edge.choose_spec.symm.trans ((congrArg (step x) he).trans edge'.choose_spec)
        · simp [val,edge'] at g
      · simp [val,edge] at h }
  exact ⟨f.lineGraphColoring (fun x y h => by change val x y ≠ none; rw [on h]; simp)⟩

private theorem is_removed {x : Node r} (h : x ∉ remaining r) : ∃ a : Local r, x = (0,some a) := by
  have yes : x ∈ removed r := by simpa [remaining] using h
  obtain ⟨a,_,ha⟩ := mem_map.mp yes
  exact ⟨a,ha.symm⟩

private abbrev Crossing (r : ℕ) := Σ x : remaining r,
    {s : Slot r // s ∈ univ.filter (fun i => step x.val i ∈ removed r)}

private noncomputable def cutRound (e : Crossing r) := back e.1.val e.2.val

private theorem cut_tip (e : Crossing r) : step e.1.val e.2.val = (0,some (port (cutRound e))) := by
  let y := step e.1.val e.2.val
  have hr : y ∈ removed r := (mem_filter.mp e.2.property).2
  have old := back_eq e.1.val e.2.val
  change step y (cutRound e) = _ at old
  obtain ⟨x,hx⟩ := is_removed (show y ∉ remaining r from fun h => mem_compl.mp h hr)
  rw [hx] at old
  have hp := (step_removed_core_exits r x (cutRound e)).mp (old ▸ e.1.property)
  exact hx.trans (congrArg (fun a => (0,some a)) hp)

private theorem cutRound_injective (r : ℕ) : Function.Injective (@cutRound r) := by
  rintro ⟨x,s⟩ ⟨y,t⟩ eq
  have tip := (cut_tip ⟨x,s⟩).trans ((congrArg (fun a => (0,some (port a))) eq).trans (cut_tip ⟨y,t⟩).symm)
  have hx := back_eq x.val s.val
  have hy := back_eq y.val t.val
  change step (step x.val s.val) (cutRound ⟨x,s⟩) = _ at hx
  change step (step y.val t.val) (cutRound ⟨y,t⟩) = _ at hy
  rw [tip,eq,hy] at hx
  obtain rfl : x = y := Subtype.ext hx.symm
  have st : s = t := Subtype.ext (step_injective _ tip)
  cases st
  rfl

private theorem internal_back {x y : Node r} {s t : Slot r} (hx : x ∉ remaining r)
    (hy : y ∉ remaining r) (xy : step x s=y) (yx : step y t=x) : s=t := by
  obtain ⟨a,rfl⟩ := is_removed hx
  have ne : a ≠ port s := fun h => hy (xy ▸ (step_removed_core_exits r a s).mpr h)
  have yn : y = (0,some (2*port s-a)) := xy.symm.trans (by simp [step,ne])
  have ne' : 2*port s-a ≠ port s := fun h => ne (by linear_combination -h)
  apply step_injective y
  rw [yx,yn]
  simp [step,ne']

private theorem color_crossing (f : (generalGraph r).lineGraph.Coloring (Fin (r+3))) :
    ∃ g : Crossing r ≃ Fin (r+3), ∀ e : Crossing r, g e ∈ missingColors (generalGraph r) f e.1 := by
  classical
  let n := Fintype.card (remaining r)
  have odd : Odd n := ⟨2*(2*((r+3)/2)+1)+2,by dsimp [n]; rw [general_order_raw]; omega⟩
  have half : 2*(n/2)=n-1 := by obtain ⟨k,h⟩ := odd; omega
  have cnt := general_edge_count r
  change 2*_=(r+3)*(n-1) at cnt
  have tight : (generalGraph r).edgeFinset.card = (r+3)*(n/2) := by
    rw [← half,← Nat.mul_left_comm] at cnt
    omega
  let outer (x : remaining r) := univ.filter (fun i : Slot r => step x.val i ∈ removed r)
  obtain ⟨g,hg⟩ := Saturation.restore_deleted_star (generalGraph r) f odd tight
    (fun x => (outer x).card) (fun x => (general_deficiency_slots r x).symm)
  let fibers (x : remaining r) : outer x ≃ Fin ((outer x).card) :=
    (Fintype.equivFin _).trans (finCongr (Fintype.card_coe _))
  let conv := Equiv.sigmaCongrRight fibers
  exact ⟨conv.trans g,fun e => hg e.1 (fibers e.1 e.2)⟩

private noncomputable def oldPaint (f : (generalGraph r).lineGraph.Coloring (Fin (r+3)))
    (x : remaining r) (s : Slot r) (h : step x.val s ∈ remaining r) :=
  f ⟨s(x,(⟨step x.val s,h⟩ : remaining r)),show (generalGraph r).Adj x _ from ⟨s,rfl⟩⟩

private theorem old_used (f : (generalGraph r).lineGraph.Coloring (Fin (r+3)))
    (x : remaining r) (s : Slot r) (h : step x.val s ∈ remaining r) :
    oldPaint f x s h ∉ missingColors (generalGraph r) f x := by
  intro absent
  apply (mem_missingColors _ f _ _).mp absent
  exact ⟨⟨s(x,(⟨step x.val s,h⟩ : remaining r)),⟨s,rfl⟩,Sym2.mem_mk_left ..⟩,rfl⟩

private theorem old_inj (f : (generalGraph r).lineGraph.Coloring (Fin (r+3)))
    (x : remaining r) (s t : Slot r) (hs : step x.val s ∈ remaining r)
    (ht : step x.val t ∈ remaining r) (same : oldPaint f x s hs = oldPaint f x t ht) : s=t := by
  let e (j : Slot r) (h : step x.val j ∈ remaining r) : (generalGraph r).incidenceSet x :=
    ⟨s(x,(⟨step x.val j,h⟩ : remaining r)),⟨j,rfl⟩,Sym2.mem_mk_left ..⟩
  have eq := incidentColor_injective _ f x (a₁ := e s hs) (a₂ := e t ht) same
  have pair := congrArg Subtype.val eq
  rcases Sym2.eq_iff.mp pair with a|a
  · exact step_injective _ (congrArg Subtype.val a.2)
  · exact step_injective _ (congrArg Subtype.val (a.2.trans a.1))

private theorem old_symm (f : (generalGraph r).lineGraph.Coloring (Fin (r+3)))
    (x y : remaining r) (s t : Slot r) (xy : step x.val s=y.val) (yx : step y.val t=x.val) :
    oldPaint f x s (xy ▸ y.property) = oldPaint f y t (yx ▸ x.property) := by
  apply congrArg f
  apply Subtype.ext
  change s(x,_) = s(y,_)
  rw [show (⟨step x.val s,xy ▸ y.property⟩ : remaining r) = y from Subtype.ext xy,
    show (⟨step y.val t,yx ▸ x.property⟩ : remaining r) = x from Subtype.ext yx,Sym2.eq_swap]

private def crossingAt (x : remaining r) (s : Slot r) (h : step x.val s ∉ remaining r) : Crossing r :=
  ⟨x,s,mem_filter.mpr ⟨mem_univ _,by simpa [remaining] using h⟩⟩

set_option maxHeartbeats 900000 in
/-- Any putative colouring of the retained graph extends to the five
pieces: at the fifth piece just permute the rounds of the fixed factorization. -/
theorem extend_fifth (f : (generalGraph r).lineGraph.Coloring (Fin (r+3))) :
    (regularGraph r).lineGraph.Colorable (r+3) := by
  classical
  obtain ⟨g,fresh⟩ := color_crossing f
  have bij : Function.Bijective (@cutRound r) := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨cutRound_injective r,(Fintype.card_congr g).trans ((Fintype.card_fin _).trans (slot_count r).symm)⟩
  let palette := (Equiv.ofBijective _ bij).symm.trans g
  have perm (e : Crossing r) : palette (cutRound e) = g e :=
    congrArg g ((Equiv.ofBijective _ bij).symm_apply_apply e)
  let onOld (x : remaining r) (s : Slot r) :=
    if h : step x.val s ∈ remaining r then oldPaint f x s h else g (crossingAt x s h)
  let p (v : Node r) (s : Slot r) :=
    if mem : v ∈ remaining r then onOld ⟨v,mem⟩ s else palette s
  have injectOld (x : remaining r) : Function.Injective (onOld x) := by
    intro s t eq
    by_cases hs : step x.val s ∈ remaining r <;> by_cases ht : step x.val t ∈ remaining r
    · exact old_inj f x s t hs ht (by simpa [onOld,hs,ht] using eq)
    · apply False.elim
      apply old_used f x s hs
      have h : oldPaint f x s hs = g (crossingAt x t ht) := by simpa [onOld,hs,ht] using eq
      rw [h]
      exact fresh (crossingAt x t ht)
    · apply False.elim
      apply old_used f x t ht
      have h : oldPaint f x t ht = g (crossingAt x s hs) := by simpa [onOld,hs,ht] using eq.symm
      rw [h]
      exact fresh (crossingAt x s hs)
    · have h : g (crossingAt x s hs) = g (crossingAt x t ht) := by simpa [onOld,hs,ht] using eq
      exact congrArg (fun e : Crossing r => e.2.val) (g.injective h)
  have crossing {x y : Node r} (hx : x ∈ remaining r) (hy : y ∉ remaining r) {s t : Slot r}
      (xy : step x s=y) (yx : step y t=x) : p x s=p y t := by
    have absent : step x s ∉ remaining r := xy ▸ hy
    let e := crossingAt ⟨x,hx⟩ s absent
    have key : cutRound e = t := back_ident xy yx
    calc
      p x s = g e := by simp [p,hx,onOld,absent,e]
      _ = palette (cutRound e) := (perm e).symm
      _ = p y t := by simp [key,p,hy]
  apply from_slots p
  · intro v
    by_cases h : v ∈ remaining r
    · simpa [p,h] using injectOld ⟨v,h⟩
    · simpa [p,h] using palette.injective
  · intro x y s t xy yx
    by_cases hx : x ∈ remaining r <;> by_cases hy : y ∈ remaining r
    · have fx : step x s ∈ remaining r := xy ▸ hy
      have fy : step y t ∈ remaining r := yx ▸ hx
      simpa [p,onOld,hx,hy,fx,fy] using old_symm f ⟨x,hx⟩ ⟨y,hy⟩ s t xy yx
    · exact crossing hx hy xy yx
    · exact (crossing hy hx yx xy).symm
    · simp [p,hx,hy,internal_back hx hy xy yx]

theorem general_not_colorable (r : ℕ) : ¬(generalGraph r).lineGraph.Colorable (r+3) :=
  fun ⟨f⟩ => not_colorable r (extend_fifth f)

end Overfull.PetersenReplacement
