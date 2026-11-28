import Overfull.PetersenReplacement
import Overfull.Saturation
import Overfull.Vizing

/-! Contracting all five odd pieces of the regular sharpness example.
A missing boundary colour would have to pair all vertices inside an odd
piece. This argument treats every parallel edge in the contraction separately. -/

namespace Overfull.PetersenReplacement
open Finset SimpleGraph Petersen

private theorem even_of_free_involution {X : Type*} [Fintype X]
    (g : X → X) (inv : Function.Involutive g) (free : ∀ x, g x ≠ x) : Even (Fintype.card X) := by
  classical
  let idx := Fintype.equivFin X
  let before := univ.filter fun x => idx x < idx (g x)
  have eq : before.image g = beforeᶜ := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_compl.mpr (fun hh => (not_lt_of_ge (mem_filter.mp hy).2.le)
        (by simpa [inv y] using (mem_filter.mp hh).2))
    · intro hx
      have notlt : ¬idx x < idx (g x) := fun h => mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,h⟩)
      have ne : idx (g x) ≠ idx x := fun he => free x (idx.injective he)
      have smaller : idx (g x) < idx x := lt_of_le_of_ne (le_of_not_gt notlt) ne
      exact mem_image.mpr ⟨g x,mem_filter.mpr ⟨mem_univ _,by simpa [inv x] using smaller⟩,inv x⟩
  have card := congrArg Finset.card eq
  rw [card_image_of_injective _ inv.injective,card_compl] at card
  have hle := card_le_univ before
  exact ⟨before.card,by omega⟩

variable {r : ℕ} (f : (regularGraph r).lineGraph.Coloring (Fin (r+3)))

noncomputable def paint (v : Node r) (s : Slot r) : Fin (r+3) :=
  f ⟨s(v,step v s),show (regularGraph r).Adj v _ from ⟨s,rfl⟩⟩

theorem paint_injective (v : Node r) : Function.Injective (paint f v) := by
  intro x y he
  by_contra hxy
  have nef : (⟨s(v,step v x),⟨x,rfl⟩⟩ : (regularGraph r).edgeSet) ≠ ⟨s(v,step v y),⟨y,rfl⟩⟩ := by
    intro same
    have h := congrArg Subtype.val same
    rcases Sym2.eq_iff.mp h with fst | snd
    · exact hxy (step_injective v fst.2)
    · exact hxy (step_injective v (snd.2.trans snd.1))
  exact f.valid (lineGraph_adj_iff_exists.mpr ⟨nef,v,Sym2.mem_mk_left ..,Sym2.mem_mk_left ..⟩) he

theorem paint_bijective (v : Node r) : Function.Bijective (paint f v) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨paint_injective f v,(slot_count r).trans (Fintype.card_fin _).symm⟩

theorem paint_symm {u v : Node r} {s t : Slot r} (uv : step u s = v) (vu : step v t = u) :
    paint f u s = paint f v t := by
  apply congrArg f
  apply Subtype.ext
  change s(u,step u s) = s(v,step v t)
  rw [uv,vu,Sym2.eq_swap]

noncomputable def outsideColor (i : Index) (s : Slot r) := paint f (i,some (port s)) s

/-- Every colour occurs exactly once on the r+3 edges leaving each odd core. -/
theorem outside_bijective (i : Index) : Function.Bijective (outsideColor f i) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,(slot_count r).trans (Fintype.card_fin _).symm⟩
  intro c
  by_contra! missing
  let s (x : Local r) := ((paint_bijective f (i,some x)).2 c).choose
  have hit (x : Local r) : paint f (i,some x) (s x) = c := ((paint_bijective f _).2 c).choose_spec
  have different (x : Local r) : x ≠ port (s x) := by
    intro eq
    apply missing (s x)
    unfold outsideColor
    simpa only [← eq] using hit x
  let g (x : Local r) := 2*port (s x)-x
  have free (x : Local r) : g x ≠ x := by
    have nh := ReplacementGadget.mate_ne (port (s x)) (some x)
    simpa [ReplacementGadget.mate,different x,g] using nh
  have inv : Function.Involutive g := by
    intro x
    have ne : g x ≠ port (s x) := by
      intro h
      apply different x
      dsimp [g] at h
      linear_combination -h
    have ret : 2*port (s x)-g x = x := by dsimp [g]; ring
    have hcol := paint_symm f (u := (i,some x)) (v := (i,some (g x)))
      (s := s x) (t := s x) (by simp [step,different x,g]) (by simp [step,ne,ret])
    have same := paint_injective f (i,some (g x)) (hcol.symm.trans ((hit x).trans (hit (g x)).symm))
    change 2*port (s (g x))-g x=x
    rw [← same,ret]
  have even := even_of_free_involution g inv free
  have order : Fintype.card (Local r) = 2*((r+3)/2)+1 := ReplacementGadget.punctured_order (r+3)
  obtain ⟨k,h⟩ := even
  omega

private noncomputable def quotientColor : Petersen.Coloring (r+1) (r+3) where
  outer i := outsideColor f i (.inl true)
  inner i := paint f (i,none) (.inl false)
  spoke i t := paint f (i,none) (.inr t)

private theorem outer_return (i : Index) :
    outsideColor f (i+4) (.inl true) = outsideColor f i (.inl false) := by
  have pos : ∀ i : Index, i+4+1=i := by decide
  apply paint_symm
  · simp [step,outerExit,pos]
  · simp [step,outerExit]

private theorem inner_return (i : Index) :
    paint f (i+3,none) (.inl false) = paint f (i,none) (.inl true) := by
  have pos : ∀ i : Index, i+3+2=i := by decide
  apply paint_symm
  · simp [step,innerExit,pos]
  · simp [step,innerExit]

private theorem spoke_return (i : Index) (t : Fin (r+1)) :
    paint f (i,none) (.inr t) = outsideColor f i (.inr t) := by
  apply paint_symm
  · simp [step,innerExit]
  · simp [step,outerExit]

private theorem slot_equation (p : Slot r → Fin (r+3)) (bij : Function.Bijective p) (c : Fin (r+3)) :
    (if p (.inl true) = c then 1 else 0) + (if p (.inl false) = c then 1 else 0) +
      (∑ t, if p (.inr t) = c then 1 else 0) = (1 : ℕ) := by
  have factor := (Equiv.ofBijective p bij).sum_comp (fun i => if i = c then (1 : ℕ) else 0)
  change (∑ s : Bool ⊕ Fin (r+1), if p s = c then (1 : ℕ) else 0) = _ at factor
  rw [Fintype.sum_sum_type,Fintype.sum_bool] at factor
  simpa [add_comm,add_left_comm] using factor

/-- Contracting the five odd sets gives a forbidden colouring of the
weighted Petersen graph with its degree many colours. -/
theorem not_colorable (r : ℕ) : ¬(regularGraph r).lineGraph.Colorable (r+3) := by
  rintro ⟨f⟩
  apply (quotientColor f).noFactorization
  intro c
  constructor
  · intro i
    change (if outsideColor f i (.inl true) = c then 1 else 0) +
      (if outsideColor f (i+4) (.inl true) = c then 1 else 0) +
      (∑ t, if paint f (i,none) (.inr t) = c then 1 else 0) = 1
    simp_rw [outer_return,spoke_return]
    exact slot_equation _ (outside_bijective f i) c
  · intro i
    change (if paint f (i,none) (.inl false) = c then 1 else 0) +
      (if paint f (i+3,none) (.inl false) = c then 1 else 0) +
      (∑ t, if paint f (i,none) (.inr t) = c then 1 else 0) = 1
    rw [inner_return]
    simpa [add_comm,add_left_comm] using slot_equation _ (paint_bijective f (i,none)) c

end Overfull.PetersenReplacement
