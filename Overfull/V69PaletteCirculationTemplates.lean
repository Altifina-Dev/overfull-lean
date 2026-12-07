import Overfull.V69PaletteMatchingTemplate
import Overfull.V69PaletteCirculationReversal

/-! Projecting the retained template matchings to group vertices before
reversing the cycle covers in Lemma 5.3. -/

namespace Overfull.V69.Palette.Circulation
open Finset Overfull.V69.Palette.Template
open scoped Classical

structure Templates (k s : ℕ) where
  graph : (Bool × Fin s) → (Bool × Fin s) → Prop
  left : ∀ x, (univ.filter (graph x)).card ≤ k
  right : ∀ y, (univ.filter (fun x => graph x y)).card ≤ k
  matchable : ∀ A B : Finset (Fin s), A.card = B.card →
    ∃ f : retained A ≃ retained B, ∀ x, graph x.val (f x).val

theorem templates_exist : ∃ k : ℕ, 0 < k ∧ Nonempty (∀ s, Templates k s) := by
  obtain ⟨k,pos,make⟩ := matching_template
  have one (s : ℕ) : Nonempty (Templates k s) := by
    cases s with
    | zero =>
      refine ⟨⟨fun _ _ => False,fun x => x.2.elim0,fun y => y.2.elim0,?_⟩⟩
      intro A B _
      have empty (z : Finset (Fin 0)) : z = ∅ := by ext a; exact a.elim0
      rw [empty A,empty B]
      exact ⟨Equiv.refl _,fun x => x.val.2.elim0⟩
    | succ s =>
      obtain ⟨G,hl,hr,matchable⟩ := make (s+1) (Nat.succ_pos _)
      exact ⟨⟨G,hl,hr,matchable⟩⟩
  exact ⟨k,pos,⟨fun s => (one s).some⟩⟩

namespace Templates

variable {k s : ℕ} (T : Templates k s)

noncomputable def neighbors (x : Fin s) : Finset (Fin s) :=
  univ.biUnion (fun b : Bool => (univ.filter (T.graph (b,x))).image Prod.snd ∪
    (univ.filter (fun p => T.graph p (b,x))).image Prod.snd)

theorem neighbors_card (x : Fin s) : (T.neighbors x).card ≤ 4*k := by
  have cap (b : Bool) : (((univ.filter (T.graph (b,x))).image Prod.snd) ∪
      (univ.filter (fun p => T.graph p (b,x))).image Prod.snd).card ≤ k+k :=
    (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (T.left _))
      (card_image_le.trans (T.right _)))
  have H := card_biUnion_le_card_mul (univ : Finset Bool) _ (k+k) (fun b _ => cap b)
  simp only [card_univ,Fintype.card_bool] at H
  exact H.trans (by omega)

theorem adjacent {u v : Bool × Fin s} (edge : T.graph u v) :
    v.2 ∈ T.neighbors u.2 ∧ u.2 ∈ T.neighbors v.2 :=
  ⟨mem_biUnion.mpr ⟨u.1,mem_univ _,mem_union_left _
      (mem_image_of_mem Prod.snd (mem_filter.mpr ⟨mem_univ v,edge⟩))⟩,
    mem_biUnion.mpr ⟨v.1,mem_univ _,mem_union_right _
      (mem_image_of_mem Prod.snd (mem_filter.mpr ⟨mem_univ u,edge⟩))⟩⟩

end Templates

private theorem retained_count {s : ℕ} (A : Finset (Fin s)) (x : Fin s) :
    (univ.filter (fun p : retained A => p.val.2 = x)).card = 1 + if x ∈ A then 1 else 0 := by
  rw [card_filter, sum_coe_sort (retained A) (fun p => if p.2 = x then 1 else 0)]
  have split : Disjoint ((univ : Finset (Fin s)).map
      (⟨fun v => (false,v),fun _ _ h => congrArg Prod.snd h⟩ : Fin s ↪ Bool × Fin s))
    (A.map (⟨fun v => (true,v),fun _ _ h => congrArg Prod.snd h⟩ : Fin s ↪ Bool × Fin s)) := by
    apply disjoint_left.mpr
    intro p hl hr
    obtain ⟨u,_,rfl⟩ := mem_map.mp hl
    obtain ⟨w,_,eq⟩ := mem_map.mp hr
    exact Bool.noConfusion (congrArg Prod.fst eq)
  rw [retained,sum_union split,sum_map,sum_map]
  change (∑ v : Fin s, if v=x then 1 else 0) + (∑ v ∈ A, if v=x then 1 else 0) = _
  simp

private noncomputable def projected {s : ℕ} {A B : Finset (Fin s)} (p : retained A ≃ retained B)
    (x y : Fin s) := (univ.filter (fun u : retained A => u.val.2=x ∧ (p u).val.2=y)).card

private theorem projected_row {s : ℕ} {A B : Finset (Fin s)} (p : retained A ≃ retained B)
    (x : Fin s) : ∑ y, projected p x y = 1 + if x ∈ A then 1 else 0 := by
  have H := sum_card_fiberwise_eq_card_filter
    (univ.filter (fun u : retained A => u.val.2=x)) (univ : Finset (Fin s)) (fun u => (p u).val.2)
  rw [←retained_count A x]
  simpa [filter_filter,projected] using H

private theorem projected_col {s : ℕ} {A B : Finset (Fin s)} (p : retained A ≃ retained B)
    (y : Fin s) : ∑ x, projected p x y = 1 + if y ∈ B then 1 else 0 := by
  have eq (x : Fin s) : projected p x y = projected p.symm y x := by
    simp only [projected,card_filter]
    rw [←p.sum_comp (fun u : retained B =>
      if u.val.2=y ∧ (p.symm u).val.2=x then (1:ℕ) else 0)]
    simp [and_comm]
  simp only [eq,projected_row]

/-- Selection of at most four triangles per oriented group pair and label.
The projected matchings cancel the source/destination discrepancy at each
label, while the two reversed cycle covers per label balance every group
pair in the sum over labels. -/
theorem template_routes {k s r : ℕ} (T : Templates k s)
    (A B : Fin r → Finset (Fin s)) (size : ∀ i, (A i).card = (B i).card)
    (balance : ∀ x, (∑ i, if x ∈ A i then 1 else 0 : ℕ) = ∑ i, if x ∈ B i then 1 else 0) :
    ∃ M : Fin r → Fin s → Fin s → ℕ,
      (∀ i x y, M i x y ≤ 4) ∧ (∀ x y, ∑ i, M i x y = ∑ i, M i y x) ∧
      (∀ i x, (∑ y, M i x y) + (if x ∈ B i then 1 else 0) =
        (∑ y, M i y x) + (if x ∈ A i then 1 else 0)) ∧
      ∀ i x y, x ≠ y → 0 < M i x y → y ∈ T.neighbors x := by
  choose p good using (fun i => T.matchable (A i) (B i) (size i))
  let H (i : Fin r) := projected (p i)
  have out (i : Fin r) (x : Fin s) : ∑ y, H i x y = 1 + if x ∈ A i then 1 else 0 := projected_row ..
  have inc (i : Fin r) (x : Fin s) : ∑ y, H i y x = 1 + if x ∈ B i then 1 else 0 := projected_col ..
  have Hpos {i x y} (pos : 0 < H i x y) : y ∈ T.neighbors x ∧ x ∈ T.neighbors y := by
    obtain ⟨z,hz⟩ := card_pos.mp pos
    obtain ⟨xv,yv⟩ := (mem_filter.mp hz).2
    exact xv ▸ yv ▸ T.adjacent (good i z)
  have cap (i : Fin r) (x : Fin s) : ∑ y, H i x y ≤ 2 := by rw [out]; split_ifs <;> decide
  have total (x : Fin s) : ∑ i, ∑ y, H i x y = ∑ i, ∑ y, H i y x := by
    simp only [out,inc,sum_add_distrib,balance]
  obtain ⟨M,small,net,symm,support⟩ := reversed_covers H cap total
  refine ⟨M,small,symm,?_,?_⟩
  · intro i x
    have e := net i x
    rw [out,inc] at e
    omega
  · intro i x y diff pos
    by_contra off
    have zero (j) : H j x y = 0 ∧ H j y x = 0 :=
      ⟨Nat.eq_zero_of_not_pos (fun p => off (Hpos p).1),Nat.eq_zero_of_not_pos (fun p => off (Hpos p).2)⟩
    exact pos.ne' (support x y diff zero i)

end Overfull.V69.Palette.Circulation
