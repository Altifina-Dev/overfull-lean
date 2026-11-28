import Overfull.FivePeeling

/-! The five-label alternative without a prescribed label type. Original
port colors and edge identifiers are retained. Repeated multiset
identifiers can be handled by indexing their individual occurrences. -/

namespace Overfull.FiveActual

open Finset ContractCircuit FiveCorners
open scoped Classical
open private reindex_slack from Overfull.FourLabel

noncomputable def coordinate {V : Type*} {T : Finset V} (order : L ≃ T) (v : V) : L :=
  if h : v∈T then order.symm ⟨v,h⟩ else 0

private theorem at_coordinate {V : Type*} {T : Finset V} (order : L ≃ T) (v : V) (h : v∈T) :
    (order (coordinate order v)).val=v := by simp [coordinate,h]

private theorem coordinate_at {V : Type*} {T : Finset V} (order : L ≃ T) (i : L) :
    coordinate order (order i).val=i := by simp [coordinate,(order i).property]

/-- A change of coordinates on the actual five labels gives the two
complementary Hamilton cycles with the original forbidden-part data. -/
def ExceptionalOn {V P E : Type*} (A : System V P E) (T : Finset V) (res : Finset E) : Prop :=
  ∃ order : L ≃ T, Nonempty (Exceptional (FourContract.rename (coordinate order) A) res)

theorem at_most_five_labels {V P E : Type} (A : System V P E) (es : Finset E) (T : Finset V)
    (small : T.card≤5) (good : FourContract.Instance A es T) :
    ∃ (circuits : List (Circuit A)) (residual : Finset E),
      (circuits.map Circuit.edges).sum+residual.val=es.val ∧ (residual=∅ ∨ ExceptionalOn A T residual) := by
  classical
  by_cases four : T.card≤4
  · obtain ⟨cs,h⟩ := FourContract.four_label_copies A es T four good
    exact ⟨cs,∅,by simpa using h,Or.inl rfl⟩
  have size : Fintype.card T=5 := by simp; omega
  let order : L ≃ T := (Fintype.equivFinOfCardEq size).symm
  let f := coordinate order
  let B := FourContract.rename f A
  have inject {v w : V} (hv : v∈T) (hw : w∈T) (eq : f v=f w) : v=w :=
    (at_coordinate order v hv).symm.trans ((congrArg (fun x => (order x).val) eq).trans (at_coordinate order w hw))
  have rl (e) (he : e∈es) : (B.left e).1 ≠ (B.right e).1 := fun eq =>
    good.loopless e he (inject (good.supported e he).1 (good.supported e he).2 eq)
  have even : EvenCuts B es.val := fun s => good.even (s ∘ f)
  have adm : Admissible B es.val := by
    intro s p
    let orig : Port V P := ((order p.1).val,p.2)
    have equal {x : Port V P} (hx : x.1∈T) : FourContract.movePort f x=p ↔ x=orig := by
      constructor
      · intro eq
        apply Prod.ext
        · exact (at_coordinate order x.1 hx).symm.trans (congrArg (fun i => (order i).val) (congrArg Prod.fst eq))
        · exact congrArg (fun w : Port L P => w.2) eq
      · rintro rfl
        exact Prod.ext (coordinate_at order p.1) rfl
    have eq : slack B es.val s (portMark B p)=slack A es.val (s ∘ f) (portMark A orig) := by
      unfold slack; apply congrArg Multiset.sum
      apply Multiset.map_congr rfl
      intro e he
      have mark : portMark B p e=portMark A orig e := by
        apply Bool.eq_iff_iff.mpr
        simp only [B,FourContract.rename,portMark,Bool.or_eq_true,decide_eq_true_eq,
          equal (good.supported e he).1,equal (good.supported e he).2]
      rw [mark]; rfl
    rw [eq]; exact good.admissible _ _
  obtain ⟨cs,R,all,exceptional⟩ := five_label_decomposition B es rl even adm
  let removed := (cs.map Circuit.edges).sum
  have subset (e : E) (he : e∈removed) : e∈es.val := all ▸ Multiset.mem_add.mpr (Or.inl he)
  have lifted : HasDecomposition A removed := by
    apply FourContract.move_decomposition B A (fun i => (order i).val) univ removed
    · exact (Subtype.val_injective.comp order.injective).injOn
    · exact fun _ _ => ⟨mem_univ _,mem_univ _⟩
    · intro e he
      obtain ⟨hl,hr⟩ := good.supported e (subset e he)
      exact ⟨Prod.ext (at_coordinate order _ hl).symm rfl,Prod.ext (at_coordinate order _ hr).symm rfl⟩
    · exact ⟨cs,rfl⟩
  obtain ⟨cs',hcs⟩ := lifted
  exact ⟨cs',R,hcs ▸ all,exceptional.imp_right (fun ex => ⟨order,ex⟩)⟩

/-- Multiset form of the five-label theorem. The residual retains the
occurrence tags in case the same original edge identifier occurs more
than once in the input multiset. Each resulting circuit is on the
original port system. -/
theorem five_label_occurrences {V P E : Type} (A : System V P E) (es : Multiset E) (T : Finset V)
    (small : T.card≤5) (supported : ∀ e∈es, (A.left e).1∈T ∧ (A.right e).1∈T)
    (loopless : ∀ e∈es, (A.left e).1≠(A.right e).1) (even : EvenCuts A es) (adm : Admissible A es) :
    ∃ (cs : List (Circuit A)) (n : ℕ) (ident : Fin n → E) (R : Finset (Fin n)),
      (cs.map Circuit.edges).sum + R.val.map ident = es ∧
        (R=∅ ∨ ExceptionalOn (FourLabel.reindex A ident) T R) := by
  let f := es.toList.get
  have map : univ.val.map f=es := by
    rw [Fin.univ_val_map]
    exact (congrArg (fun l : List E => (l : Multiset E)) (List.ofFn_get es.toList)).trans es.coe_toList
  have hits (i) : f i∈es := map ▸ Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
  let B := FourLabel.reindex A f
  have re : EvenCuts B univ.val := fun s => (reindex_slack A f univ.val s (fun _=>false)).symm ▸ (map.symm ▸ even s)
  have ra : Admissible B univ.val := by
    intro s p
    have eq := reindex_slack A f univ.val s (portMark A p)
    rw [map] at eq; exact eq.symm ▸ adm s p
  obtain ⟨cs,R,all,ex⟩ := at_most_five_labels B univ T small
    ⟨fun i _ => supported _ (hits i),fun i _ => loopless _ (hits i),re,ra⟩
  obtain ⟨ds,hd⟩ := FourLabel.forget_occurrences A f (cs.map Circuit.edges).sum ⟨cs,rfl⟩
  refine ⟨ds,_,f,R,?_,ex⟩
  rw [hd,←Multiset.map_add,all,map]

end Overfull.FiveActual
