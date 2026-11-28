import Overfull.CaoChenMarkedPotential

/-! Normalize overlaps with a prescribed set of colors on a bounded family
of vertices, using only Kempe components disjoint from the fixed center. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical
variable {V : Type} [Fintype V] {D : ℕ} {G : SimpleGraph V} (c : PEC G (Fin D))

theorem normalize_many_marks {x y : V} (hole : Hole c x y) (C B : Finset (Fin D))
    (T : Finset V) (k m : ℕ) (space : C.card+T.card*k<B.card)
    (degree : ∀ f : PEC G (Fin D), ∀ v∈T, m+k+C.card≤(missing f v).card) :
    ∃ f : PEC G (Fin D), Hole f x y ∧ Guard x C c f ∧
      (T.filter (fun v => (commonMarks f B v).card<k)).card*m≤2*D := by
  classical
  obtain ⟨f,fh,fg,opt⟩ := maximize_marks c hole C B T k
  refine ⟨f,fh,fg,?_⟩
  by_contra! many
  let U := T.filter fun v => (commonMarks f B v).card<k
  let A := fun v => (missing f v \ B) \ C
  have dense (v : V) (hv : v∈U) : m≤(A v).card := by
    obtain ⟨vT,low⟩ := mem_filter.mp hv
    have old := degree f v vT
    have one := card_sdiff_add_card_inter (missing f v) B
    have two := card_sdiff_add_card_inter (missing f v \ B) C
    have cut := card_le_card (inter_subset_right (s₁:=missing f v \ B) (s₂:=C))
    rw [inter_comm (missing f v) B] at one
    change (B ∩ missing f v).card<k at low
    dsimp only [A]
    omega
  obtain ⟨a,ha⟩ := abundant_column U A m 2 dense (by simpa using many)
  obtain ⟨E,spec⟩ := choose_marks f B k
  let F := C ∪ T.biUnion E
  have size : F.card<B.card := (card_union_le ..).trans_lt (by
    have bound := card_biUnion_le_card_mul T E k (fun v _ => (spec v).2.trans_le (min_le_left ..))
    omega)
  obtain ⟨b,bB,bF⟩ : ∃ b∈B, b∉F := by
    by_contra! no
    exact (Nat.not_le_of_gt size) (card_le_card no)
  have bC := fun hb => bF (mem_union_left _ hb)
  have outE (v) (hv : v∈T) (hb : b∈E v) : False :=
    bF (mem_union_right _ (mem_biUnion.mpr ⟨v,hv,hb⟩))
  let W := U.filter fun v => a∈A v
  have subset {v} (hv : v∈W) : v∈U ∧ a∈missing f v ∧ a∉B ∧ a∉C := by
    obtain ⟨vU,hv⟩ := mem_filter.mp hv
    obtain ⟨hv,aC⟩ := mem_sdiff.mp hv
    exact ⟨vU,(mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2,aC⟩
  obtain ⟨w,ww,off⟩ := avoid_marked_components f (b:=b) W {x}
    (fun v hv => (mem_missing ..).mp (subset hv).2.1) (by simpa [W] using ha)
  obtain ⟨wU,wa,aB,aC⟩ := subset ww
  obtain ⟨wT,poor⟩ := mem_filter.mp wU
  have guard := guard_swap f (off x (mem_singleton_self x)) aC bC
  have imp := swap_gains_mark f T B k E spec wT ((mem_missing ..).mp wa) aB bB poor (outE w wT)
    (fun v hv hb => (outE v hv hb).elim)
  exact (Nat.not_le_of_gt imp) (opt _ (fh.swap ..) (fg.trans guard))

theorem normalize_one_mark {x y : V} (hole : Hole c x y) (C : Finset (Fin D)) (b : Fin D) (bC : b∉C)
    (T : Finset V) (L m : ℕ) (space : (2*(L+1))*D<(T.card-L)*m)
    (degree : ∀ f : PEC G (Fin D), ∀ v∈T, m+C.card≤(missing f v).card) :
    ∃ f : PEC G (Fin D), Hole f x y ∧ Guard x C c f ∧ L≤(T.filter (fun v => b∈missing f v)).card := by
  classical
  let B : Finset (Fin D) := {b}
  obtain ⟨f,fh,fg,opt⟩ := maximize_marks c hole C B T 1
  refine ⟨f,fh,fg,?_⟩
  by_contra! few
  let S := T.filter (fun v => b∈missing f v)
  let U := T \ S
  let A := fun v => missing f v \ C
  have dense (v : V) (vU : v∈U) : m≤(A v).card := by
    have old := degree f v (mem_sdiff.mp vU).1
    have add := card_sdiff_add_card_inter (missing f v) C
    have drop := card_le_card (inter_subset_right (s₁:=missing f v) (s₂:=C))
    dsimp only [A]
    omega
  have ucard : T.card-L≤U.card := by
    have eq := card_sdiff_add_card_eq_card (filter_subset (fun v => b∈missing f v) T)
    change S.card<L at few
    change U.card+S.card=T.card at eq
    omega
  obtain ⟨a,ha⟩ := abundant_column U A m (2*(L+1)) dense
    (by simpa using space.trans_le (Nat.mul_le_mul_right m ucard))
  let W := U.filter fun v => a∈A v
  have data {v} (h : v∈W) : v∈T ∧ b∉missing f v ∧ a∈missing f v ∧ a∉C := by
    have u := mem_sdiff.mp (mem_filter.mp h).1
    have a := mem_sdiff.mp (mem_filter.mp h).2
    exact ⟨u.1,fun hb => u.2 (mem_filter.mpr ⟨u.1,hb⟩),a⟩
  obtain ⟨w,ww,off⟩ := avoid_marked_components f (b:=b) W (insert x S)
    (fun v hv => (mem_missing ..).mp (data hv).2.2.1) (by
      have bound := card_insert_le x S
      change S.card<L at few
      change 2*(L+1)<W.card at ha
      omega)
  obtain ⟨wT,bw,aw,aC⟩ := data ww
  have aB : a∉B := fun h => bw ((mem_singleton.mp h) ▸ aw)
  have empty : commonMarks f B w=∅ := by ext d; simp [commonMarks,B,bw]
  obtain ⟨E,spec⟩ := choose_marks f B 1
  have new : b∉E w := fun h => bw (mem_inter.mp ((spec w).1 h)).2
  have guard := guard_swap f (off x (mem_insert_self ..)) aC bC
  have imp := swap_gains_mark f T B 1 E spec wT ((mem_missing ..).mp aw) aB (mem_singleton_self b)
    (by simp [empty]) new (fun v hv hb => off v (mem_insert_of_mem
      (mem_filter.mpr ⟨hv,(mem_inter.mp ((spec v).1 hb)).2⟩)))
  exact (Nat.not_le_of_gt imp) (opt _ (fh.swap ..) (fg.trans guard))

end Overfull.CaoChen
