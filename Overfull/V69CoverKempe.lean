import LeanPool.Vizing.Endpoints
import Overfull.V64SwitchKempeSets

/-! The two-color path argument at the three vertices in Lemma 13.4.
Parallel edges retain separate labels. Reachability is taken in the
simple support of the two colors. -/

namespace Overfull.V69.Cover

open Finset Overfull.V64 Overfull.V64.Kempe
open scoped Classical

variable {V E C : Type*} {G : Multigraph V E} (f : Coloring G C) (a b : C)

def twoColors : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e, active f a b e ∧ G.Incident u e ∧ G.Incident v e
  symm := ⟨fun _ _ h => ⟨h.1.symm,by obtain ⟨e,act,hu,hv⟩ := h.2; exact ⟨e,act,hv,hu⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem adjacent_ends {e : E} (act : active f a b e) :
    (twoColors f a b).Adj (G.ends e).1 (G.ends e).2 :=
  ⟨G.loopless _,e,act,Or.inl rfl,Or.inr rfl⟩

variable [Fintype V]

theorem degree_colors (v : V) :
    (twoColors f a b).degree v ≤ (({a,b} : Finset C).filter (hit f v)).card := by
  let N := (twoColors f a b).neighborFinset v
  let H := ({a,b} : Finset C).filter (hit f v)
  have pick (w : N) : ∃ e, active f a b e ∧ G.Incident v e ∧ G.Incident w.val e :=
    (((twoColors f a b).mem_neighborFinset v w.val).mp w.property).2
  choose edge activeEdge atV atW using pick
  let code (w : N) : H := ⟨f (edge w),mem_filter.mpr
    ⟨by simpa only [mem_insert,mem_singleton,active] using activeEdge w,edge w,atV w,rfl⟩⟩
  have inj : Function.Injective code := by
    intro w u eq
    have same := edge_unique f (atV w) (atV u) (congrArg Subtype.val eq)
    have ne (w : N) : w.val ≠ v :=
      (((twoColors f a b).mem_neighborFinset v w.val).mp w.property).1.symm
    apply Subtype.ext
    have left := G.otherEnd_eq (atV w) (atW w) (ne w)
    have right := G.otherEnd_eq (atV u) (atW u) (ne u)
    exact left.symm.trans ((congrArg (G.otherEnd v) same).trans right)
  rw [←SimpleGraph.card_neighborFinset_eq_degree]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective code inj

theorem degree_two (v : V) : (twoColors f a b).degree v ≤ 2 :=
  (degree_colors f a b v).trans ((card_filter_le ..).trans card_le_two)

theorem degree_one (v : V) (miss : ¬hit f v a ∨ ¬hit f v b) :
    (twoColors f a b).degree v ≤ 1 := by
  apply (degree_colors f a b v).trans
  rcases miss with ha | hb
  · apply le_trans (card_le_card (t := {b}) ?_) (by simp)
    intro c hc
    obtain ⟨mem,h⟩ := mem_filter.mp hc
    rcases mem_insert.mp mem with rfl | other
    · exact (ha h).elim
    · exact other
  · apply le_trans (card_le_card (t := {a}) ?_) (by simp)
    intro c hc
    obtain ⟨mem,h⟩ := mem_filter.mp hc
    rcases mem_insert.mp mem with rfl | other
    · exact mem_singleton_self _
    · exact (hb (mem_singleton.mp other ▸ h)).elim

/-- Some component can be switched to free a color at one of two possible
fan leaves while keeping it free at the center. All other colors retain
their edge copies. -/
theorem switch_leaf {x v w : V} (xv : x ≠ v) (xw : x ≠ w) (vw : v ≠ w)
    (missX : ¬hit f x a) (missV : ¬hit f v b) (missW : ¬hit f w b) :
    ∃ g : Coloring G C, ¬hit g x a ∧ (¬hit g v a ∨ ¬hit g w a) ∧
      ∀ c, c ≠ a → c ≠ b → ∀ e, g e = c ↔ f e = c := by
  let T := twoColors f a b
  have two (y : V) : T.degree y ≤ 2 := degree_two f a b y
  have sep : ¬T.Reachable x v ∨ ¬T.Reachable x w := by
    by_contra! h
    exact LeanPool.Vizing.no_three_endpoints two xv xw vw (degree_one f a b x (.inl missX))
      (degree_one f a b v (.inr missV)) (degree_one f a b w (.inr missW)) h.1 h.2
  have chooseLeaf (t : V) (miss : ¬hit f t b) (far : ¬T.Reachable x t) :
      ∃ g : Coloring G C, ¬hit g x a ∧ ¬hit g t a ∧
        ∀ c, c ≠ a → c ≠ b → ∀ e, g e = c ↔ f e = c := by
    let S := univ.filter (T.Reachable t)
    have closed : Closed f a b S := by
      intro e he
      simp only [S,mem_filter,mem_univ,true_and]
      have path := (adjacent_ends f a b he).reachable
      exact ⟨fun h => h.trans path,fun h => h.trans path.symm⟩
    obtain ⟨g,values⟩ := switch_closed f a b S closed
    have outside : x ∉ S := fun h => far (mem_filter.mp h).2.symm
    have inside : t ∈ S := mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.refl _⟩
    refine ⟨g,?_,?_,fun _ ha hb => switched_other values ha hb⟩
    · simpa only [switched_hit values,outside,ite_false] using missX
    · simpa only [switched_hit values,inside,ite_true,Equiv.swap_apply_left] using miss
  rcases sep with left | right
  · obtain ⟨g,hx,hv,other⟩ := chooseLeaf _ missV left
    exact ⟨g,hx,.inl hv,other⟩
  · obtain ⟨g,hx,hw,other⟩ := chooseLeaf _ missW right
    exact ⟨g,hx,.inr hw,other⟩

end Overfull.V69.Cover
