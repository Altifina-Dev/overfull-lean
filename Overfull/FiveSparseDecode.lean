import Overfull.FiveSparseTableBase
import Overfull.FiveSparseLocal

/-! Transfer the finite support classification to the arbitrary
parallel classes and physical forbidden parts. -/

namespace Overfull.FiveSparse

open Finset FiveCorners FiveActual
open scoped Classical

variable {P E : Type*} (G : Banks E P)

private def packS (s : FiveSparseTable.N → Bool) : FiveSparseTable.SBits := (s 0,s 1,s 2,s 3)
private def packC (c : FiveSparseTable.N → FiveSparseTable.N → Bool) : FiveSparseTable.CBits := (c 0 1,c 0 2,c 0 3,c 1 2,c 1 3,c 2 3)

private theorem unpackS (s : FiveSparseTable.N → Bool) (j : FiveSparseTable.N) : FiveSparseTable.supportBits (packS s) j=s j := by
  fin_cases j <;> rfl

private theorem unpackC (c : FiveSparseTable.N → FiveSparseTable.N → Bool) (diag : ∀ i, c i i=false)
    (sym : ∀ i j, c i j=c j i) (i j : FiveSparseTable.N) : FiveSparseTable.cornerBits (packC c) i j=c i j := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact (diag _).symm | exact sym _ _

private theorem slot_ne : ∀ v x y : L, v≠x → v≠y → x≠y → FiveSparseTable.slot v x ≠ FiveSparseTable.slot v y := by decide
private theorem slot_inverse : ∀ v : L, ∀ i : FiveSparseTable.N, FiveSparseTable.slot v (FiveSparseTable.neighbor v i)=i := by decide

private def Represents (v : L) (r : FiveSparseTable.Row) :=
  (∀ j, FiveSparseTable.seen r j = decide (busy G v (FiveSparseTable.neighbor v j))) ∧
  ∀ j k, FiveSparseTable.blocked r j k = decide (block G v (FiveSparseTable.neighbor v j) (FiveSparseTable.neighbor v k))

private theorem represent_row (h : Partial G) (v : L) (active : ∃ u,busy G v u) : ∃ r, Represents G v r := by
  let s (j : FiveSparseTable.N) := decide (busy G v (FiveSparseTable.neighbor v j))
  let c (j k : FiveSparseTable.N) := decide (block G v (FiveSparseTable.neighbor v j) (FiveSparseTable.neighbor v k))
  have zero (j : FiveSparseTable.N) : c j j=false := by simp [c,block]
  have sym (j k : FiveSparseTable.N) : c j k=c k j := by
    apply Bool.eq_iff_iff.mpr
    simp only [c,decide_eq_true_eq]
    exact block_symmetric G _ _ _
  have valid : FiveSparseTable.rowValid (packS s) (packC c) := by
    unfold FiveSparseTable.rowValid
    simp only [unpackS,unpackC c zero sym,c,s,decide_eq_true_eq,decide_eq_false_iff_not]
    refine ⟨fun j k f => ⟨f.2.1,f.2.2.1⟩,?_,?_⟩
    · exact fun _ _ _ _ _ diff a b => block_transitive G ((FiveSparseTable.neighbor_inj v).ne diff) a b
    · obtain ⟨u,hu⟩ := active
      obtain ⟨x,y,xy,hx,hy,no⟩ := open_pair G h hu
      have vx : v≠x := fun e => not_self G v (e.symm ▸ hx)
      have vy : v≠y := fun e => not_self G v (e.symm ▸ hy)
      refine ⟨FiveSparseTable.slot v x,FiveSparseTable.slot v y,slot_ne _ _ _ vx vy xy,?_⟩
      rw [FiveSparseTable.neighbor_slot _ _ vx,FiveSparseTable.neighbor_slot _ _ vy]
      exact ⟨hx,hy,fun b => no b.2.2.2⟩
  obtain ⟨r,hs,hc⟩ := FiveSparseTable.realize _ _ valid
  exact ⟨r,fun j => (hs j).trans (unpackS _ j),fun j k => (hc j k).trans (unpackC c zero sym j k)⟩

private theorem decode_excluded {r : L→FiveSparseTable.Row} (repr : ∀ v, Represents G v (r v)) {v u : L}
    (ne : v≠u) (yes : FiveSparseTable.excluded (r v) (FiveSparseTable.slot v u)=true) : excludes G v u := by
  obtain ⟨seen,rule⟩ := (FiveSparseTable.excluded_spec _ _).mp yes
  have seenI {w : L} (vw : v≠w) :
      FiveSparseTable.seen (r v) (FiveSparseTable.slot v w)=true ↔ busy G v w := by
    rw [(repr v).1,FiveSparseTable.neighbor_slot _ _ vw,decide_eq_true_eq]
  refine ⟨(seenI ne).mp seen,?_⟩
  intro x y xu yu xy hx hy
  have vx : v≠x := fun e => not_self G v (e.symm ▸ hx)
  have vy : v≠y := fun e => not_self G v (e.symm ▸ hy)
  have yesB := rule _ _ (slot_ne _ _ _ vx ne xu) (slot_ne _ _ _ vy ne yu)
    (slot_ne _ _ _ vx vy xy) ((seenI vx).mpr hx) ((seenI vy).mpr hy)
  rw [(repr v).2,FiveSparseTable.neighbor_slot _ _ vx,FiveSparseTable.neighbor_slot _ _ vy,decide_eq_true_eq] at yesB
  exact yesB.2.2.2

private theorem decode_forced {r : L→FiveSparseTable.Row} (repr : ∀ v, Represents G v (r v)) {v u : L}
    (ne : v≠u) (yes : FiveSparseTable.forced (r v) (FiveSparseTable.slot v u)=true) : forces G v u := by
  rcases (FiveSparseTable.forced_spec _ _).mp yes with exc | ⟨j,diff,pair⟩
  · exact Or.inl (decode_excluded G repr ne exc)
  · rw [(repr v).2,FiveSparseTable.neighbor_slot _ _ ne,decide_eq_true_eq] at pair
    exact Or.inr ⟨_,pair.1.symm,pair⟩

/-- For five active labels with arbitrary parallel copies, the tested
support is complete or a label of degree at most three has every
incident class uniform at the opposite label. -/
theorem of_certified_rows (classify : ∀ r : FiveCorners.L → FiveSparseTable.Row,
    FiveSparseTable.gate1 (r 0) (r 1)=true → FiveSparseTable.gate2 (r 0) (r 1) (r 2)=true →
    FiveSparseTable.gate3 (r 0) (r 1) (r 2) (r 3)=true → FiveSparseTable.gate4 (r 0) (r 1) (r 2) (r 3) (r 4)=true →
    FiveSparseTable.outcome r=true) (h : Partial G) (active : ∀ v, ∃ u,busy G v u) :
    (∀ v u, v≠u → busy G v u) ∨ Nonempty (Suppressor G) := by
  choose r repr using fun v => represent_row G h v (active v)
  have seen {v u : L} (vu : v≠u) :
      FiveSparseTable.seen (r v) (FiveSparseTable.slot v u)=true ↔ busy G v u := by
    rw [(repr v).1,FiveSparseTable.neighbor_slot _ _ vu,decide_eq_true_eq]
  have blocked {v u w : L} (vu : v≠u) (vw : v≠w) :
      FiveSparseTable.blocked (r v) (FiveSparseTable.slot v u) (FiveSparseTable.slot v w)=true ↔ block G v u w := by
    rw [(repr v).2,FiveSparseTable.neighbor_slot _ _ vu,FiveSparseTable.neighbor_slot _ _ vw,decide_eq_true_eq]
  have exclusion {v u : L} (vu : v≠u) (ex : FiveSparseTable.excluded (r v) (FiveSparseTable.slot v u)=true)
      (fo : FiveSparseTable.forced (r u) (FiveSparseTable.slot u v)=true) : False :=
    (excluded_varies G h (decode_excluded G repr vu ex)).2 (forced_uniform G h (decode_forced G repr vu.symm fo))
  have pair (v u : L) (vu : v≠u) : FiveSparseTable.pairGate v u (r v) (r u)=true := by
    have eq := Bool.eq_iff_iff.mpr ((seen vu).trans ((sym_busy G v u).trans (seen vu.symm).symm))
    have test : ∀ a b : Bool, (a=true → b=true → False) → (!(a&&b))=true := by decide
    simp only [FiveSparseTable.pairGate,eq,beq_self_eq_true,Bool.true_and,Bool.and_eq_true]
    exact ⟨test _ _ (exclusion vu),test _ _ (exclusion vu.symm)⟩
  have tri (v u w : L) (vu : v≠u) (uw : u≠w) (wv : w≠v) :
      FiveSparseTable.triangleGate v u w (r v) (r u) (r w)=true := by
    have test : ∀ a b c d e f : Bool,
        (a=true → b=true → c=true → d=true ∨ e=true ∨ f=true) →
        (!(a&&b&&c) || d || e || f)=true := by decide
    apply test
    intro a b c
    rcases covered_triangle G h vu uw wv ((seen vu).mp a) ((seen uw).mp c)
      ((sym_busy G v w).mp ((seen wv.symm).mp b)) with atV | atU | atW
    · exact Or.inl ((blocked vu wv.symm).mpr atV)
    · exact Or.inr (Or.inl ((blocked vu.symm uw).mpr atU))
    · exact Or.inr (Or.inr ((blocked wv uw.symm).mpr atW))
  have out := classify r
    (by simp only [FiveSparseTable.gate1,pair 0 1 (by decide)])
    (by simp only [FiveSparseTable.gate2,pair 0 2 (by decide),pair 1 2 (by decide),tri 0 1 2 (by decide) (by decide) (by decide),Bool.true_and])
    (by simp only [FiveSparseTable.gate3,pair 0 3 (by decide),pair 1 3 (by decide),pair 2 3 (by decide),tri 0 1 3 (by decide) (by decide) (by decide),tri 0 2 3 (by decide) (by decide) (by decide),tri 1 2 3 (by decide) (by decide) (by decide),Bool.true_and])
    (by simp only [FiveSparseTable.gate4,pair 0 4 (by decide),pair 1 4 (by decide),pair 2 4 (by decide),pair 3 4 (by decide),tri 0 1 4 (by decide) (by decide) (by decide),tri 0 2 4 (by decide) (by decide) (by decide),tri 0 3 4 (by decide) (by decide) (by decide),tri 1 2 4 (by decide) (by decide) (by decide),tri 1 3 4 (by decide) (by decide) (by decide),tri 2 3 4 (by decide) (by decide) (by decide),Bool.true_and])
  rcases Bool.or_eq_true_iff.mp out with all | someCenter
  · left
    intro v u vu
    exact (seen vu).mp (List.all_eq_true.mp (List.all_eq_true.mp all v (by simp)) (FiveSparseTable.slot v u) (by simp))
  · obtain ⟨v,_,hv⟩ := List.any_eq_true.mp someCenter
    obtain ⟨gap,far⟩ := Bool.and_eq_true_iff.mp hv
    have miss : ∃ j : FiveSparseTable.N, FiveSparseTable.seen (r v) j=false := by
      by_contra! no
      have all : (List.finRange 4).all (FiveSparseTable.seen (r v))=true := List.all_eq_true.mpr (fun j _ => by simpa using no j)
      simp [all] at gap
    obtain ⟨j,missing⟩ := miss
    have skip : ∀ j : FiveSparseTable.N, Function.Injective j.succAbove ∧ ∀ k : FiveSparseTable.N, k≠j → ∃ i : Fin 3,j.succAbove i=k := by
      unfold Function.Injective; decide
    let n := FiveSparseTable.neighbor v ∘ j.succAbove
    right
    refine ⟨⟨v,n,(FiveSparseTable.neighbor_inj v).comp (skip j).1,fun i => (FiveSparseTable.neighbor_ne v _).symm,?_,?_⟩⟩
    · intro u busyU
      have vu : v≠u := fun eq => not_self G v (eq.symm ▸ busyU)
      have k := (seen vu).mpr busyU
      have diff : FiveSparseTable.slot v u≠j := fun eq => Bool.false_ne_true (missing.symm.trans (eq ▸ k))
      obtain ⟨i,hi⟩ := (skip j).2 _ diff
      exact ⟨i,by simp [n,hi,FiveSparseTable.neighbor_slot _ _ vu]⟩
    · intro i
      by_cases support : busy G v (n i)
      · have vu : v≠n i := FiveSparseTable.neighbor_ne _ _
        have trueSeen : FiveSparseTable.seen (r v) (j.succAbove i)=true := by
          simpa only [n,Function.comp_apply,slot_inverse] using (seen vu).mpr support
        have t := List.all_eq_true.mp far (j.succAbove i) (by simp)
        simp only [trueSeen,Bool.not_true,Bool.false_or] at t
        exact forced_uniform G h (decode_forced G repr vu.symm t)
      · intro e he; exact (support ⟨e,G.symm _ _ ▸ he⟩).elim

end Overfull.FiveSparse
