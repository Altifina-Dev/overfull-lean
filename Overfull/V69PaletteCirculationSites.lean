import Overfull.V69PaletteCirculationTriangles

/-! Counting the requests and routing sites that can touch one vertex in
the fixed triangle family. -/

namespace Overfull.V69.Palette.Circulation
open Finset
open scoped Classical

variable {E V : Type*} [Fintype E] [Fintype V] {k s r : ℕ} (T : Templates k s)

theorem neighbors_symmetric {x y : Fin s} (hit : y ∈ T.neighbors x) : x ∈ T.neighbors y := by
  obtain ⟨b,_,h⟩ := mem_biUnion.mp hit
  rcases mem_union.mp h with l | r
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp l
    exact (T.adjacent (mem_filter.mp hp).2).2
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp r
    exact (T.adjacent (mem_filter.mp hp).2).1

theorem pair_count (x : Fin s) :
    (univ.filter (fun p : pairs T => p.val.1=x ∨ p.val.2=x)).card ≤ 8*k := by
  have split : (univ.filter (fun p : pairs T => p.val.1=x ∨ p.val.2=x)) =
      univ.filter (fun p : pairs T => p.val.1=x) ∪ univ.filter (fun p : pairs T => p.val.2=x) := by
    ext; simp
  have lhs : (univ.filter (fun p : pairs T => p.val.1=x)).card ≤ (T.neighbors x).card := by
    apply card_le_card_of_injOn (fun p : pairs T => p.val.2)
    · intro p hp
      exact (mem_filter.mp hp).2 ▸ (mem_filter.mp p.property).2.2
    · intro p hp q hq eq
      exact Subtype.ext (Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq)
  have rhs : (univ.filter (fun p : pairs T => p.val.2=x)).card ≤ (T.neighbors x).card := by
    apply card_le_card_of_injOn (fun p : pairs T => p.val.1)
    · intro p hp
      exact (mem_filter.mp hp).2 ▸ neighbors_symmetric T (mem_filter.mp p.property).2.2
    · intro p hp q hq eq
      exact Subtype.ext (Prod.ext eq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
  rw [split]
  apply (card_union_le _ _).trans
  have bound := T.neighbors_card x
  omega

theorem total_pairs : (pairs T).card ≤ s*(4*k) := by
  have sub : pairs T ⊆ univ.biUnion (fun x : Fin s => (T.neighbors x).image (Prod.mk x)) := by
    intro p hp
    exact mem_biUnion.mpr ⟨p.1,mem_univ _,mem_image_of_mem _ (mem_filter.mp hp).2.2⟩
  apply (card_le_card sub).trans
  simpa only [card_univ,Fintype.card_fin] using card_biUnion_le_card_mul (univ : Finset (Fin s))
    (fun x => (T.neighbors x).image (Prod.mk x)) (4*k) (fun x _ => card_image_le.trans (T.neighbors_card x))

def reqSite (t h : E → V) (g : V → Fin s) (c : E → Fin r) : U V s r → E → Prop
  | .inl v,e => t e=v ∨ h e=v
  | .inr (.inl x),e => g (t e)=x ∨ g (h e)=x
  | .inr (.inr i),e => c e=i

def routeSite : U V s r → Fin r → pairs T → Prop
  | .inl _,_,_ => False
  | .inr (.inl x),_,p => p.val.1=x ∨ p.val.2=x
  | .inr (.inr i),j,_ => j=i

private theorem or_count {W : Type*} [Fintype W] (p q : W → Prop) :
    (univ.filter (fun w => p w ∨ q w)).card ≤ (univ.filter p).card + (univ.filter q).card := by
  rw [show (univ.filter (fun w => p w ∨ q w)) = univ.filter p ∪ univ.filter q by ext; simp]
  exact card_union_le ..

theorem request_sites (t h : E → V) (g : V → Fin s) (c : E → Fin r) {d : ℕ}
    (cap : ∀ v, deg t h v ≤ d)
    (grouped : ∀ x, ∑ v ∈ univ.filter (fun v => g v=x), deg t h v ≤ r)
    (proper : ∀ e f, c e=c f → (g (h e)=g (h f) ∨ g (t e)=g (t f)) → e=f) (z : U V s r) :
    (univ.filter (reqSite t h g c z)).card ≤ d+r+s := by
  rcases z with v | x | i
  · rw [show reqSite t h g c (Sum.inl v) = (fun e => t e=v ∨ h e=v) by funext e; rfl]
    convert! (or_count (fun e => t e=v) (fun e => h e=v)).trans
      ((cap v).trans (by omega : d ≤ d+r+s)) using 1
    apply congrArg Finset.card; ext e; simp
  · have eq (q : E → V) : (univ.filter (fun e => g (q e)=x)).card =
        ∑ v ∈ univ.filter (fun v => g v=x), (univ.filter (fun e => q e=v)).card := by
      simpa using (sum_card_fiberwise_eq_card_filter (univ : Finset E)
        (univ.filter (fun v => g v=x)) q).symm
    have H := grouped x
    simp only [deg,sum_add_distrib,←eq] at H
    rw [show reqSite t h g c (.inr (.inl x)) = (fun e => g (t e)=x ∨ g (h e)=x) by funext e; rfl]
    have H' := or_count (fun e => g (t e)=x) (fun e => g (h e)=x)
    apply le_trans _ (H.trans (by omega : r ≤ d+r+s))
    convert! H' using 1
    · apply congrArg Finset.card; ext e; simp
    · congr 1 <;> apply congrArg Finset.card <;> ext e <;> simp
  · have inject : (univ.filter (fun e => c e=i)).card ≤ (univ : Finset (Fin s)).card := by
      apply card_le_card_of_injOn (fun e => g (h e))
      · intro _ _; exact mem_univ _
      · intro e he f hf eq
        exact proper e f ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) (Or.inl eq)
    simp only [card_univ,Fintype.card_fin] at inject
    rw [show reqSite t h g c (.inr (.inr i)) = (fun e => c e=i) by funext e; rfl]
    convert! inject.trans (by omega : s ≤ d+r+s) using 1
    apply congrArg Finset.card; ext e; simp

omit [Fintype V] in
theorem routing_sites (z : U V s r) :
    ∑ i, (univ.filter (routeSite T z i)).card ≤ 8*k*r + 4*k*s := by
  rcases z with v | x | i
  · have one (i : Fin r) : routeSite T (.inl v) i = (fun _p => False) := by funext p; rfl
    simp only [one]
    simp
  · have H := pair_count T x
    have one (i : Fin r) : routeSite T (.inr (.inl x) : U V s r) i =
        (fun p => p.val.1=x ∨ p.val.2=x) := by funext p; rfl
    simp only [one]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact (Nat.mul_le_mul_left r H).trans (by nlinarith)
  · have one (j : Fin r) : (univ.filter (routeSite T (label (V := V) (G := Fin s) i) j)).card =
        if j=i then (pairs T).card else 0 := by
      rw [show routeSite T (label (V := V) (G := Fin s) i) j = (fun _p => j=i) by funext p; rfl]
      by_cases eq : j=i <;> simp [eq]
    change (∑ j, (univ.filter (routeSite T (label (V := V) (G := Fin s) i) j)).card) ≤ _
    simp only [one,sum_ite_eq',mem_univ,ite_true]
    exact (total_pairs T).trans (by nlinarith)

end Overfull.V69.Palette.Circulation
