import Overfull.ExteriorLabels

/-! The exterior edge count and the resulting upper bound for each
balanced colour class. -/

namespace Overfull.GeneralAssembly
open Finset SimpleGraph Partition KempeSelection PaletteBounds
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {α η b : ℝ} {L M D : ℕ} (prep : Prepared G α η b L M D)

private theorem edge_count_originals (H : SimpleGraph V) [DecidableRel H.Adj] (a : V → ℕ) :
    (attachPrivateLeaves H a).edgeFinset.card ≤ ∑ v : V, (attachPrivateLeaves H a).degree (.inl v) := by
  let J := attachPrivateLeaves H a
  have cover : J.edgeFinset ⊆ univ.biUnion (fun v : V => J.incidenceFinset (.inl v)) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have adj : J.Adj x y := mem_edgeFinset.mp he
      cases x with
      | inl u => exact mem_biUnion.mpr ⟨u,mem_univ _,mem_incidenceFinset.mpr
          ⟨mem_edgeFinset.mp he,Sym2.mem_mk_left ..⟩⟩
      | inr _ =>
        cases y with
        | inl v => exact mem_biUnion.mpr ⟨v,mem_univ _,mem_incidenceFinset.mpr
            ⟨mem_edgeFinset.mp he,Sym2.mem_mk_right ..⟩⟩
        | inr _ => exact adj.elim
  simpa [J.card_incidenceFinset_eq_degree] using (card_le_card cover).trans card_biUnion_le

theorem native_edge_budget : ((nativeCompleted prep.partition).edgeFinset.card : ℝ) ≤ 6*prep.h*G.maxDegree := by
  let p := prep.partition
  have upper (v : V) : ((nativeCompleted p).degree (.inl v):ℝ) ≤
      (if v ∈ p.exceptional then (G.maxDegree:ℝ) else 0)+prep.h := by
    by_cases hv : v∈p.exceptional
    · rw [completed_degree_outside p ((tag_none p v).mpr hv)]
      simp only [hv,ite_true]
      linarith only [prep.nonnegative]
    · have notNone : part p v≠none := fun e => hv ((tag_none p v).mp e)
      obtain ⟨j,eq⟩ := Option.ne_none_iff_exists'.mp notNone
      obtain ⟨i,rfl⟩ := (Fintype.equivFin (Component p)).surjective j
      obtain ⟨x,rfl⟩ := tag_has_point p eq
      simp only [hv,ite_false,zero_add]
      exact small_native_degree p i x
  have deg := sum_le_sum (s := univ) (fun v _ => upper v)
  rw [sum_add_distrib,←sum_filter] at deg
  simp only [filter_mem_eq_inter,univ_inter,sum_const,card_univ,nsmul_eq_mul] at deg
  have count : ((nativeCompleted p).edgeFinset.card:ℝ) ≤
      ∑ v : V, ((nativeCompleted p).degree (.inl v):ℝ) := by
    exact_mod_cast edge_count_originals (nativeExterior p) (fun v => G.maxDegree-G.degree v)
  have u := mul_le_mul_of_nonneg_right p.exceptional_size (Nat.cast_nonneg G.maxDegree (α:=ℝ))
  have total : (Fintype.card V:ℝ) ≤ 5*G.maxDegree := by linarith only [prep.lower,prep.nonnegative]
  nlinarith only [count,deg,u,mul_le_mul_of_nonneg_right total prep.nonnegative]

theorem native_class_budget (g : (nativeCompleted prep.partition).lineGraph.Coloring (Fin G.maxDegree))
    (hd : 0<G.maxDegree) (spread : ∀ c j, (colorClass g c).card ≤ (colorClass g j).card+5)
    (c : Fin G.maxDegree) : ((colorClass g c).card:ℝ) ≤ 6*prep.h+5 := by
  let J := nativeCompleted prep.partition
  have classes : (∑ j, (colorClass g j).card) = J.edgeFinset.card := by
    have h := sum_fiberwise (univ : Finset J.edgeSet) (fun e => g e) (fun _ => (1:ℕ))
    simpa only [colorClass,sum_const,smul_eq_mul,mul_one,card_univ,card_edgeSet] using h
  have h := sum_le_sum (s := univ) (fun j _ => spread c j)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,classes] at h
  have bound : (G.maxDegree:ℝ)*(colorClass g c).card ≤ J.edgeFinset.card+(G.maxDegree:ℝ)*5 := by exact_mod_cast h
  have pos : (0:ℝ)<G.maxDegree := by exact_mod_cast hd
  apply le_of_mul_le_mul_left _ pos
  nlinarith only [native_edge_budget prep,bound]

end Overfull.GeneralAssembly
