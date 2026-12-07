import Overfull.V64CapacityAugmentation
import Overfull.V64Endpoint

/-! The exact deficiency reached by augmentation in the recovery of the four
old tight sets, and the deficiency bound forced by a large tight shore. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- At every augmentation the original labels survive with the same ends.
When the order parity agrees, the deficiency reaches the target exactly. -/
theorem augment_to_capacity {E : Type} [Fintype E] (G : Multigraph V E) {r D t : ℕ}
    (hr : 0 < r) (hd : 0 < D) (cap : G.MultiplicityLE r) (h : G.Feasible D)
    (room : D ≤ r*t) (start : t*D ≤ G.deficiency D) (parity : G.order%2=t%2) :
    ∃ (F : Type) (_ : Fintype F) (L : Multigraph V F) (j : E ↪ F),
      L.Feasible D ∧ L.MultiplicityLE r ∧ L.deficiency D = t*D ∧
        ∀ e, L.ends (j e) = G.ends e := by
  have total := deficiency_add_twice_edges h
  have mod : (G.order*D)%2 = (t*D)%2 := by simp [Nat.mul_mod,parity]
  have excess : G.deficiency D = t*D + 2*((G.deficiency D-t*D)/2) := by omega
  suffices run : ∀ k (E : Type) [Fintype E] (H : Multigraph V E),
      H.MultiplicityLE r → H.Feasible D → H.deficiency D = t*D+2*k →
      ∃ (F : Type) (_ : Fintype F) (L : Multigraph V F) (j : E ↪ F),
        L.Feasible D ∧ L.MultiplicityLE r ∧ L.deficiency D = t*D ∧
          ∀ e, L.ends (j e) = H.ends e from run _ E G cap h excess
  intro k
  induction k with
  | zero =>
    intro E inst H cap h atCap
    exact ⟨E,inst,H,Function.Embedding.refl E,h,cap,by simpa using atCap,fun _ => rfl⟩
  | succ k ih =>
    intro E inst H cap h old
    obtain ⟨u,v,ne,next,cap'⟩ := H.capacity_augmentation hr hd h cap room (by omega)
    let L := H.addCopy u v ne
    have oldTotal := deficiency_add_twice_edges h
    have newTotal := deficiency_add_twice_edges next
    simp only [order,Fintype.card_option] at oldTotal newTotal
    have deficit : L.deficiency D = t*D+2*k := by dsimp only [L]; omega
    obtain ⟨F,fi,J,j,feasible,capJ,size,labels⟩ := ih (Option E) L cap' next deficit
    exact ⟨F,fi,J,⟨fun e => j (some e),j.injective.comp (Option.some_injective E)⟩,
      feasible,capJ,size,fun e => labels (some e)⟩

omit [Fintype V] [DecidableEq V] in
theorem restrict_coloring_of_preserved_labels {E F : Type*} (G : Multigraph V E)
    (L : Multigraph V F) (j : E ↪ F) (labels : ∀ e, L.ends (j e) = G.ends e)
    {D : ℕ} (colorable : L.Colorable D) : G.Colorable D := by
  obtain ⟨c,hc⟩ := colorable
  refine ⟨c ∘ j,?_⟩
  intro v e f he hf same
  apply j.injective
  apply hc (v := v) (e := j e) (f := j f) _ _ same
  · simpa only [Incident,labels] using he
  · simpa only [Incident,labels] using hf

theorem deficiency_of_large_tight_shore {E : Type*} [Fintype E] (G : Multigraph V E)
    {D q : ℕ} (feasible : G.Feasible D) {U : Finset V} (tight : G.Tight D U)
    (size : 4*q+1 ≤ U.card) : G.deficiency D ≤ (G.order-4*q)*D := by
  classical
  have inside := G.deficiency_on_tight_le feasible tight
  have outside : ∑ v ∈ Uᶜ, (D-G.degree v) ≤ Uᶜ.card*D := by
    simpa using sum_le_sum (s := Uᶜ) (fun v _ => Nat.sub_le D (G.degree v))
  have all := sum_add_sum_compl U (fun v => D-G.degree v)
  have size' : Uᶜ.card+1 ≤ G.order-4*q := by
    rw [card_compl,order]
    have := card_le_univ U
    omega
  have cap := Nat.mul_le_mul_right D size'
  rw [Nat.add_mul,Nat.one_mul] at cap
  unfold deficiency
  omega

end Overfull.V64.Multigraph
