import Overfull.V69PaletteCirculationGroups
import Overfull.V69PaletteCirculationTemplates

/-! Applying the template matchings to the labels of the requests actually
selected by a balanced subgraph of the original oriented graph. -/

namespace Overfull.V69.Palette.Circulation
open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] {k s r : ℕ}

noncomputable def points (S : Finset E) (label : E → Fin r) (q : E → Fin s) (i : Fin r) :=
  (S.filter (fun e => label e = i)).image q

theorem point_count (S : Finset E) (label : E → Fin r) (q : E → Fin s)
    (inj : ∀ a b, label a=label b → q a=q b → a=b) (x : Fin s) :
    (∑ i, if x ∈ points S label q i then 1 else 0 : ℕ) =
      (S.filter (fun e => q e=x)).card := by
  let A := S.filter (fun e => q e=x)
  have eq : univ.filter (fun i => x ∈ points S label q i) = A.image label := by
    ext i
    simp [points,A,eq_comm,and_left_comm,and_comm]
  rw [← card_filter,eq]
  apply card_image_of_injOn
  intro u hu v hv hit
  exact inj u v hit ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)

omit [Fintype E] in
theorem one_point (S : Finset E) (label : E → Fin r) (q : E → Fin s)
    (inj : ∀ a b, label a=label b → q a=q b → a=b) (i : Fin r) (x : Fin s) :
    ((S.filter (fun e => label e=i)).filter (fun e => q e=x)).card =
      if x ∈ points S label q i then 1 else 0 := by
  let A := (S.filter (fun e => label e=i)).filter (fun e => q e=x)
  have tiny : A.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro a b ha hb
    exact inj a b ((mem_filter.mp (mem_filter.mp ha).1).2.trans (mem_filter.mp (mem_filter.mp hb).1).2.symm)
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have pos : A.Nonempty ↔ x ∈ points S label q i := by
    simp [A,points,Finset.Nonempty,eq_comm,and_assoc]
  change A.card = _
  split_ifs with h
  · have := card_pos.mpr (pos.mpr h); omega
  · rw [not_nonempty_iff_eq_empty.mp (fun yes => h (pos.mp yes)),card_empty]

/-- Every balanced query produces the bounded multiplicities of the selected
nonloop group triangles. The net flow for each label is determined by the
actual selected requests at the source and destination of its group. -/
theorem balanced_requests (T : Templates k s) (t h : E → V) (g : V → Fin s) (label : E → Fin r)
    (proper : ∀ e f, label e=label f → (g (h e)=g (h f) ∨ g (t e)=g (t f)) → e=f)
    (S : Finset E) (bal : ∀ v, (S.filter (fun e => h e=v)).card = (S.filter (fun e => t e=v)).card) :
    ∃ M : Fin r → Fin s → Fin s → ℕ, (∀ i x y, M i x y ≤ 4) ∧
      (∀ x y, ∑ i, M i x y = ∑ i, M i y x) ∧
      (∀ i x, (∑ y, M i x y) + ((S.filter (fun e => label e=i)).filter (fun e => g (t e)=x)).card =
        (∑ y, M i y x) + ((S.filter (fun e => label e=i)).filter (fun e => g (h e)=x)).card) ∧
      ∀ i x y, x≠y → 0 < M i x y → y ∈ T.neighbors x := by
  classical
  let src (e : E) := g (h e)
  let dst (e : E) := g (t e)
  have a e f (eq : label e=label f) (p : src e=src f) := proper e f eq (Or.inl p)
  have b e f (eq : label e=label f) (p : dst e=dst f) := proper e f eq (Or.inr p)
  have same (i : Fin r) : (points S label src i).card = (points S label dst i).card := by
    have size (q : E → Fin s) (inj : ∀ e f, label e=label f → q e=q f → e=f) :
        (points S label q i).card = (S.filter (fun e => label e=i)).card :=
      card_image_of_injOn (fun e he f hf => inj e f ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm))
    rw [size _ a,size _ b]
  have sums (x : Fin s) : (∑ i, if x ∈ points S label src i then 1 else 0 : ℕ) =
      ∑ i, if x ∈ points S label dst i then 1 else 0 := by
    rw [point_count S label src a,point_count S label dst b]
    have group (q : E → V) :
        (S.filter (fun e => g (q e)=x)).card =
          ∑ v ∈ univ.filter (fun v => g v=x), (S.filter (fun e => q e=v)).card := by
      simpa using (sum_card_fiberwise_eq_card_filter S (univ.filter (fun v => g v=x)) q).symm
    rw [show (S.filter (fun e => src e=x)).card = _ from group h,
      show (S.filter (fun e => dst e=x)).card = _ from group t]
    simp_rw [bal]
  obtain ⟨M,cap,mirror,net,adj⟩ := template_routes T _ _ same sums
  exact ⟨M,cap,mirror,fun i x => by
    simpa only [←one_point S label src a,←one_point S label dst b] using net i x,adj⟩

end Overfull.V69.Palette.Circulation
