import Overfull.CaoChenColumnExclusion

/-! The high-degree incidence condition follows with an empty common
intersection once the number of selected rows exceeds a constant. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing CriticalDischarging
open scoped Classical

private theorem mark_predicate {I V : Type} [Fintype I] {G : SimpleGraph V} {D : ℕ}
    {c : PEC G (Fin D)} {x y : V} {b : Fin D} (R : ColumnRows I c x y b) (P : V → Prop)
    (side : ∀ i, P (R.side i)) (tip : ∀ i, P (R.tip i)) {v : V} (hv : v∈R.marks) : P v := by
  classical
  rcases mem_union.mp hv with sy|tz
  · obtain ⟨i,_,rfl⟩ := mem_image.mp sy
    exact side i
  · obtain ⟨i,_,rfl⟩ := mem_image.mp tz
    exact tip i

theorem deleted_row_bound : DeletedRowBound := by
  intro e ep _
  obtain ⟨p,pbound⟩ := exists_nat_gt (4/e)
  have pp : (0:ℝ)<p := (div_pos (by norm_num) ep).trans pbound
  have pe := (div_lt_iff₀ ep).mp pbound
  let n := 12*p+8
  obtain ⟨N,nbound⟩ := exists_nat_gt (2*((17*n+12:ℕ):ℝ)/e)
  refine ⟨n,0,N,by dsimp [n]; omega,?_⟩
  intro V _ _ G _ nd crit x y c hole _ small
  dsimp only
  intro Z sub size u all
  by_contra! nonempty
  obtain ⟨b,bu⟩ := card_pos.mp nonempty
  let D := G.maxDegree
  let m := ⌈(D:ℝ)/p⌉₊
  have nle : (N:ℝ)≤D := by dsimp only [D]; exact_mod_cast nd
  have grows := (div_lt_iff₀ ep).mp (nbound.trans_le nle)
  push_cast at grows
  have dp : (0:ℝ)<D := by nlinarith [Nat.cast_nonneg (α:=ℝ) n, Nat.cast_nonneg (α:=ℝ) D]
  have md : (D:ℝ)/p≤m := Nat.le_ceil _
  have mu : (m:ℝ)<(D:ℝ)/p+1 := Nat.ceil_lt_add_one (by positivity)
  have mp : 0<m := by exact_mod_cast (div_pos dp pp).trans_le md
  have ratio : D≤p*m := by
    have le := (div_le_iff₀ pp).mp md
    exact_mod_cast le.trans_eq (mul_comm ..)
  have quarter : (D:ℝ)/p≤e*D/4 := by
    apply (div_le_iff₀ pp).mpr
    nlinarith [mul_le_mul_of_nonneg_right pe.le dp.le]
  have enough : (m:ℝ)+8+(17*n+1)≤e*D := by linarith
  have lower (f : PEC G (Fin D)) (v : V) (lo : (G.degree v:ℝ)<(1-e)*D) :
      m+8+(17*n+1)≤(missing f v).card := by
    have raw := used_le_degree f v
    rw [card_compl,Fintype.card_fin] at raw
    have sum : D≤(missing f v).card+G.degree v := by omega
    have real : (D:ℝ)≤(missing f v).card+G.degree v := by exact_mod_cast sum
    exact_mod_cast (show (m:ℝ)+8+(17*n+1)≤(missing f v).card by linarith)
  obtain ⟨R,_,sides,tips⟩ := selected_column ((1-e)*D) Z sub (fun z hz => all z hz bu) small
  have count : Fintype.card (↥Z)=n := by simpa using size
  apply exclude_column R (hole.reverse c) (no_coloring G crit) le_rfl p m mp ratio
  · rw [count]
  · rw [count]
    have h := lower c x small
    omega
  · intro f v hv
    rw [count]
    exact lower f v (mark_predicate R (fun w => (G.degree w:ℝ)<(1-e)*D) sides tips hv)

theorem bounded_intersections : BoundedIntersections :=
  intersections_from_deleted_rows deleted_row_bound

end Overfull.CaoChen
