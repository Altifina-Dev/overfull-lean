import Overfull.FiveMatchAugment
import Overfull.FivePieceTypes

/-! Counts of circuits containing an actual auxiliary type. Each
selected color originally provides one named edge of each type, and
a compatible circuit never uses two edges of the same type. -/

namespace Overfull.BoundaryAugment

open Finset ContractCircuit ColorCircuits
open scoped Classical

variable {V P E T I : Type} [Fintype I] (A : System V P E) (pin : T→Bool→V) {d : ℕ}
    (cs : I→Circuit (system A pin d))

noncomputable def typeSet (t : T) : Finset I :=
  univ.filter fun i => ∃ c : Fin d, (.inr (t,c) : AuxEdge E T d)∈(cs i).edges

omit [Fintype I] in
theorem unique_copy (i : I) {t : T} {a b : Fin d}
    (ha : (.inr (t,a) : AuxEdge E T d)∈(cs i).edges) (hb : (.inr (t,b) : AuxEdge E T d)∈(cs i).edges) :
    a=b := by
  let p : Port V (AuxPort P T) := (pin t false,.inr (t,false))
  have eq := circuit_matching (system A pin d) (cs i) p ha hb (Or.inl rfl) (Or.inl rfl)
  exact congrArg Prod.snd (Sum.inr.inj eq)

/-- Matching the actual auxiliary copy of each originally selected
color to its unique containing circuit. -/
theorem bank_bijection (K : Finset (Fin d)) (t : T)
    (physical : ∀ c : Fin d, c∈K ↔ ∃! i, (.inr (t,c) : AuxEdge E T d)∈(cs i).edges)
    (belongs : ∀ i c, (.inr (t,c) : AuxEdge E T d)∈(cs i).edges → c∈K) :
    ∃ eqv : K ≃ typeSet A pin cs t, ∀ c : K, (.inr (t,c.val) : AuxEdge E T d)∈(cs (eqv c).val).edges := by
  classical
  have each (c : K) : ∃! i, (.inr (t,c.val) : AuxEdge E T d)∈(cs i).edges := (physical c).mp c.property
  let pick (c : K) := (each c).choose
  have hit (c : K) : (.inr (t,c.val) : AuxEdge E T d)∈(cs (pick c)).edges := (each c).choose_spec.1
  let named (c : K) : typeSet A pin cs t := ⟨pick c,mem_filter.mpr ⟨mem_univ _,c.val,hit c⟩⟩
  have inj : Function.Injective named := by
    intro a b same
    have eq : pick a=pick b := congrArg Subtype.val same
    exact Subtype.ext (unique_copy A pin cs _ (eq ▸ hit a) (hit b))
  have surj : Function.Surjective named := by
    intro i
    obtain ⟨c,hi⟩ := (mem_filter.mp i.property).2
    let k : K := ⟨c,belongs i.val c hi⟩
    exact ⟨k,Subtype.ext (((each k).choose_spec.2 i.val hi).symm)⟩
  exact ⟨Equiv.ofBijective named ⟨inj,surj⟩,hit⟩

/-- At most one of the two recorded circuits is chosen per retained
color and type. Removing whole classes therefore costs at most one
such circuit per removed color, even if types are joined elsewhere. -/
theorem intact_count {K R removed : Finset (Fin d)} (keep : R⊆K) {a b : T}
    (physical : ∀ c : Fin d,c∈K ↔ ∃! i,(.inr (a,c) : AuxEdge E T d)∈(cs i).edges)
    (belongs : ∀ i c,(.inr (a,c) : AuxEdge E T d)∈(cs i).edges → c∈K)
    (intact : ∀ c∈R\removed,∀ i,(.inr (a,c) : AuxEdge E T d)∈(cs i).edges →
      ∀ j : Fin d,(.inr (b,j) : AuxEdge E T d)∉(cs i).edges) :
    R.card≤(typeSet A pin cs a \ typeSet A pin cs b).card+removed.card := by
  classical
  obtain ⟨φ,hi⟩ := bank_bijection A pin cs K a physical belongs
  let inject (c : ↥(R\removed)) : I := (φ ⟨c.val,keep (mem_sdiff.mp c.property).1⟩).val
  have toOne (c : ↥(R\removed)) : inject c∈typeSet A pin cs a \ typeSet A pin cs b := by
    let k : K := ⟨c.val,keep (mem_sdiff.mp c.property).1⟩
    apply mem_sdiff.mpr
    refine ⟨(φ k).property,?_⟩
    intro bad
    obtain ⟨j,hj⟩ := (mem_filter.mp bad).2
    exact intact c.val c.property (inject c) (hi k) j hj
  have embed : Function.Injective inject := by
    intro c u eq
    apply Subtype.ext
    exact congrArg (fun k : K=>k.val) (φ.injective (Subtype.ext eq))
  have inequality := card_le_card_of_injOn (s:=univ) inject (fun c _=>toOne c) embed.injOn
  have drop := card_le_card (inter_subset_right (s₁:=R) (s₂:=removed))
  have total := card_sdiff_add_card_inter R removed
  simp only [card_univ,Fintype.card_coe] at inequality
  omega

end Overfull.BoundaryAugment
