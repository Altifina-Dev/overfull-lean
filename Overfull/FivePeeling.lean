import Overfull.FiveExceptional
import Overfull.FiveSparseBridge

/-! Complete the five-label peeling alternative on actual loopless
edge occurrences. The proof handles disconnected graphs, isolated
padding labels, and arbitrary parallel classes. -/

namespace Overfull.FiveActual

open Finset ContractCircuit FiveCorners FiveSparse
open scoped Classical
open private mem_bank Digon Triangle short_native actual_local_bound actual_foreign from Overfull.FiveActual

private theorem sparse_partial {P E : Type} (A : System L P E) (es : Finset E) (nonempty : es.Nonempty)
    (loopless : ∀ e∈es, (A.left e).1≠(A.right e).1) (even : EvenCuts A es.val)
    (adm : Admissible A es.val) (parts : FourLabel.Complemented A es.val) (irr : ¬Reducible A es) :
    Partial (actual A es) := by
  have tight := stars_of_irreducible A es nonempty loopless even adm irr
  have strict (v u : L) (p : P) (busy : ((actual A es).bank v u).Nonempty) :
      0<slack A es.val (atLabel v) (portMark A (u,p)) := by
    obtain ⟨e,he⟩ := busy
    have vu := ((mem_bank _ _ _ _ _).mp he).2.1
    have bound := adm (atLabel v) (u,p)
    by_contra! hn
    obtain ⟨t,form,agree⟩ := tight (atLabel v) (u,p) (mem_univ _) (le_antisymm hn bound)
    have third : ∀ v u : L, ∃ w : L, w≠v ∧ w≠u := by decide
    obtain ⟨w,wv,wu⟩ := third v u
    rcases form with (rfl|rfl)|(rfl|rfl)
    · simpa [atLabel] using agree v (mem_univ _)
    · simpa [atLabel,wv] using agree w (mem_univ _)
    · simpa [atLabel,vu] using agree v (mem_univ _)
    · simpa [atLabel,wu,wv] using agree w (mem_univ _)
  have noShort : ¬(Digon (actual A es) ∨ Triangle (actual A es)) := by
    intro bad
    obtain ⟨c,pos,small,inside⟩ := short_native A es bad
    have sub : c.edges≤es.val := (Multiset.le_iff_subset c.distinctEdges).mpr inside
    let rest := es.val-c.edges
    have eq : rest+c.edges=es.val := tsub_add_cancel_of_le sub
    rw [←eq] at adm even parts tight
    exact irr ⟨c,rest,eq,pos,FourLabel.admissible_removal_on A rest c univ
      (fun _ _ => ⟨mem_univ _,mem_univ _⟩) small adm even parts tight⟩
  refine ⟨actual_local_bound _ _ loopless adm,actual_foreign _ _ loopless strict,?_,?_⟩
  · intro v u e f he hf
    by_contra! ne; exact noShort (Or.inl ⟨v,u,e,f,he,hf,ne⟩)
  · intro v u w vu uw wv e he f hf g hg bad; exact noShort (Or.inr ⟨v,u,w,vu,uw,wv,e,he,f,hf,g,hg,bad⟩)

private theorem all_active {P E : Type} (A : System L P E) (es : Finset E) (ne : es.Nonempty)
    (loopless : ∀ e∈es, (A.left e).1≠(A.right e).1) (even : EvenCuts A es.val)
    (adm : Admissible A es.val) (irr : ¬Reducible A es) :
    ∀ v, ∃ u, busy (actual A es) v u := by
  intro v
  by_contra! empty
  apply irr
  apply reducible_of_decomposed A es ne
  apply FourContract.four_label_copies A es (univ.erase v) (by simp)
  refine ⟨?_,loopless,even,adm⟩
  intro e he
  have diff := loopless e he
  have l : (A.left e).1≠v := fun hl => empty (A.right e).1
    ⟨e,(mem_bank _ _ _ _ _).mpr ⟨he,hl ▸ diff,Or.inl ⟨hl,rfl⟩⟩⟩
  have r : (A.right e).1≠v := fun hr => empty (A.left e).1
    ⟨e,(mem_bank _ _ _ _ _).mpr ⟨he,hr ▸ diff.symm,Or.inr ⟨rfl,hr⟩⟩⟩
  exact ⟨mem_erase_of_ne_of_mem l (mem_univ _),mem_erase_of_ne_of_mem r (mem_univ _)⟩

/-- All five labels and all ten physical classes are forced in a nonempty
irreducible residual, without using the planar-decomposition theorem. -/
theorem complete_of_irreducible {P E : Type} (A : System L P E) (es : Finset E) (ne : es.Nonempty)
    (loopless : ∀ e∈es, (A.left e).1≠(A.right e).1) (even : EvenCuts A es.val)
    (adm : Admissible A es.val) (irr : ¬Reducible A es) :
    ∀ v u : L, v≠u → ∃ e∈es, joins A e v u := by
  let H := FourLabel.normalized A es.val
  have hadm : Admissible H es.val := FourLabel.normalized_admissible A es.val loopless adm
  have hirr : ¬Reducible H es := normalized_irreducible A es irr
  have hp := sparse_partial H es ne loopless even hadm (FourLabel.normalized_complemented A es.val loopless) hirr
  rcases complete_or_suppress _ hp (all_active H es ne loopless even hadm hirr) with full | ⟨star⟩
  · intro v u vu
    obtain ⟨e,he⟩ := full v u vu
    obtain ⟨inside,_,ends⟩ := (mem_bank H es _ _ _).mp he
    exact ⟨e,inside,ends⟩
  · obtain ⟨actualStar⟩ := star
    exact (hirr (reducible_of_decomposed H es ne (decompose_suppressor H es ne loopless even hadm actualStar))).elim

theorem irreducible_exceptional {P E : Type} (A : System L P E) (es : Finset E) (nonempty : es.Nonempty)
    (loopless : ∀ e∈es, (A.left e).1≠(A.right e).1) (even : EvenCuts A es.val)
    (adm : Admissible A es.val) (irr : ¬Reducible A es) : Nonempty (Exceptional A es) :=
  complete_exceptional A es loopless (complete_of_irreducible A es nonempty loopless even adm irr) adm even irr

/-- Section 4.1, the five-label decomposition lemma. Unused labels may be
isolated. Compatible physical circuits remove all edges except, possibly,
one exceptional simple ten-edge system with its original forbidden parts. -/
theorem five_label_decomposition {P E : Type} (A : System L P E) (es : Finset E)
    (loopless : ∀ e∈es, (A.left e).1≠(A.right e).1) (even : EvenCuts A es.val)
    (adm : Admissible A es.val) :
    ∃ (circuits : List (Circuit A)) (residual : Finset E),
      (circuits.map Circuit.edges).sum+residual.val=es.val ∧ (residual=∅ ∨ Nonempty (Exceptional A residual)) := by
  classical
  induction es using Finset.strongInductionOn with
  | _ es ih =>
    by_cases ne : es.Nonempty
    · by_cases active : Reducible A es
      · obtain ⟨c,rest,eq,pos,ra⟩ := active
        have nd := es.nodup
        rw [←eq] at nd
        let tail : Finset E := ⟨rest,(Multiset.nodup_add.mp nd).1⟩
        have subset : tail⊆es := by
          intro e he; change e∈es.val; rw [←eq]; exact Multiset.mem_add.mpr (Or.inl he)
        have less : tail.card<es.card := by
          have size := congrArg Multiset.card eq
          rw [Multiset.card_add] at size
          change rest.card<es.val.card
          omega
        have re : EvenCuts A rest := by
          intro s
          obtain ⟨x,hx⟩ := even s
          obtain ⟨y,hy⟩ := FourLabel.circuit_even A c s
          rw [←eq] at hx
          simp only [slack,Multiset.map_add,Multiset.sum_add] at hx hy ⊢
          exact ⟨x-y,by omega⟩
        obtain ⟨cs,R,covered,valid⟩ := ih tail (Finset.ssubset_iff_subset_ne.mpr ⟨subset,fun sub => (Nat.ne_of_lt less) (congrArg Finset.card sub)⟩)
          (fun e he => loopless e (subset he)) re ra
        exact ⟨c::cs,R,by simpa [tail,←eq,add_left_comm,add_comm,add_assoc] using congrArg (fun b => c.edges+b) covered,valid⟩
      · exact ⟨[],es,by simp,Or.inr (irreducible_exceptional A es ne loopless even adm active)⟩
    · exact ⟨[],es,by simp,Or.inl (not_nonempty_iff_eq_empty.mp ne)⟩

/-- The missing-pair case of the planar decomposition result, derived
by elementary suppression on at most five labels. -/
theorem missing_pair_decomposes {P E : Type} (A : System L P E) (es : Finset E)
    (loopless : ∀ e∈es, (A.left e).1≠(A.right e).1) (even : EvenCuts A es.val)
    (adm : Admissible A es.val) (hole : ∃ v u : L,v≠u ∧ ∀ f∈es, ¬joins A f v u) :
    HasDecomposition A es.val := by
  obtain ⟨cs,R,all,emp|⟨exception⟩⟩ := five_label_decomposition A es loopless even adm
  · exact ⟨cs,by simpa [emp] using all⟩
  · obtain ⟨v,u,vu,missing⟩ := hole
    obtain ⟨presentation⟩ := exception
    have count := presentation.single v u vu
    obtain ⟨f,hf⟩ := card_pos.mp (by rw [count]; decide)
    obtain ⟨inside,_,joined⟩ := (mem_bank A R v u f).mp hf
    have inWhole : f∈es.val := all ▸ Multiset.mem_add.mpr (Or.inr inside)
    exact (missing f inWhole joined).elim

end Overfull.FiveActual
