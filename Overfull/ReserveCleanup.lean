import Overfull.IntegralReserve

namespace Overfull.Reserve
open Finset
open scoped Classical

private theorem final_room {b K κ α : ℝ} (hb : 0<b) (hK : 0<K)
    (ha : 0<α) (gap : 4*α<κ) (ha' : α≤1/4) :
    ∃ m₀ : ℕ, 1≤m₀ ∧ ∀ m : ℕ, m₀≤m → ∀ s r : ℕ,
      let p := (m:ℝ)^(-α)
      (s:ℝ)≤4*m*(K*(m:ℝ)^(1-κ)) → (r:ℝ)≤K*(m:ℝ)^(1-κ) →
      ∃ q : ℕ, 0<q ∧ ((s/q+2*(r+2*q):ℕ):ℝ)<b*p^2*m := by
  let A := 4*K+64*K/b
  have ap : 0<A := by dsimp only [A]; positivity
  obtain ⟨m₁,one,h₁⟩ := eventually_small_power (sub_pos.mpr gap) (show 0<b/(4*A) by positivity)
  obtain ⟨m₂,_,h₂⟩ := eventually_small_power (show 0<1-2*α by linarith) (show 0<b/32 by positivity)
  refine ⟨max m₁ m₂,one.trans (le_max_left _ _),?_⟩
  intro m hm s r p hs hr
  have big : (1:ℝ)≤m := by exact_mod_cast one.trans ((le_max_left _ _).trans hm)
  have mp : (0:ℝ)<m := by linarith
  let Z := (m:ℝ)^(1-2*α)
  let S := (m:ℝ)^(-(κ-4*α))
  have zp : 0<Z := Real.rpow_pos_of_pos mp _
  have sz : (m:ℝ)^(1-κ+2*α)=Z*S := by
    dsimp only [Z,S]; rw [← Real.rpow_add mp]; congr 1; ring
  have zdef : p^2*m=Z := by
    dsimp only [p,Z]
    rw [show 1-2*α=(-α)*(2:ℝ)+1 by ring,Real.rpow_add mp,Real.rpow_mul mp.le,Real.rpow_one]
    norm_num
  have KZ : K*(m:ℝ)^(1-κ)≤K*(Z*S) := by
    rw [← sz]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le big (by linarith)) hK.le
  have prod : (m:ℝ)*(m:ℝ)^(1-κ)=Z*(Z*S) := by
    rw [← sz]
    dsimp only [Z]
    calc
      _ = (m:ℝ)^((1:ℝ)+(1-κ)) := by rw [Real.rpow_add mp,Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add mp]; congr 1; ring
  have cap : 4*(4*(m:ℝ))*(K*(m:ℝ)^(1-κ))/(b*Z)=(16*K/b)*(Z*S) := by
    field_simp
    linear_combination 16*prod
  have t := (le_div_iff₀ (by positivity : 0<4*A)).mp (h₁ m ((le_max_left _ _).trans hm))
  have z := h₂ m ((le_max_right _ _).trans hm)
  rw [Real.rpow_neg mp.le,inv_eq_one_div,div_le_iff₀ zp] at z
  have t' : A*(Z*S) ≤ b*Z/4 := by
    change S*(4*A)≤b at t
    nlinarith only [mul_le_mul_of_nonneg_right t zp.le]
  have slack : 4*(K*(m:ℝ)^(1-κ))+4*(4*(4*(m:ℝ))*(K*(m:ℝ)^(1-κ))/(b*Z)+2)<3*(b*Z)/4 := by
    rw [cap]
    change (1:ℝ)≤(b/32)*Z at z
    calc
      _ ≤ 4*(K*(Z*S))+4*((16*K/b)*(Z*S)+2) := by linarith only [KZ]
      _ = A*(Z*S)+8 := by dsimp only [A]; ring
      _ < _ := by linarith only [t',z,mul_pos hb zp]
  obtain ⟨q,qp,_,room⟩ := tip_quota (by positivity) (by positivity) (mul_pos hb zp) hs hr slack
  refine ⟨q,qp,?_⟩
  rw [mul_assoc b,zdef]
  exact lt_of_le_of_lt (by exact_mod_cast (show s/q+2*(r+2*q)≤s/q+4*r+4*q by omega)) room

/-- Finish every uncovered edge using two actual reserve edges each. The
order threshold is uniform in the leftover graph and the reserve, including
when the leftover has no edges. -/
theorem clean_remainder {b K κ α : ℝ} (hb : 0<b) (hK : 0<K) (ha : 0<α)
    (gap : 4*α<κ) (ha' : α≤1/4) :
    ∃ m₀ : ℕ, 1≤m₀ ∧ ∀ m : ℕ, m₀≤m →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (J D : Finset (Sym2 V)) (tips : Sym2 V → Finset V),
      let p := (m:ℝ)^(-α)
      (Fintype.card V:ℝ)≤4*m → Disjoint J D → (∀ e∈J, ¬e.IsDiag) →
      (∀ v, ((atVertex J v).card:ℝ)≤K*(m:ℝ)^(1-κ)) →
      (∀ e∈J, b*p^2*m ≤ (tips e).card) →
      (∀ e∈J, ∀ z ∈ tips e, z∉e.toFinset ∧ sides Sym2.toFinset e z ⊆ D) →
      ∃ tip : Sym2 V → V, (∀ e∈J, tip e∈tips e ∧ (triangleAt tip e).card=3) ∧
        (J : Set (Sym2 V)).PairwiseDisjoint (triangleAt tip) ∧
        J⊆J.biUnion (triangleAt tip) ∧ J.biUnion (triangleAt tip)⊆J∪D := by
  classical
  obtain ⟨m₀,one,capacity⟩ := final_room hb hK ha gap ha'
  refine ⟨m₀,one,?_⟩
  intro m hm V _ _ J D tips p order apart simple deg many legal
  let r := ⌊K*(m:ℝ)^(1-κ)⌋₊
  have rp : (r:ℝ)≤K*(m:ℝ)^(1-κ) := Nat.floor_le (by positivity)
  have jdeg v : (atVertex J v).card≤r := Nat.le_floor (deg v)
  have size : (J.card:ℝ)≤4*m*(K*(m:ℝ)^(1-κ)) := by
    calc
      _ ≤ (Fintype.card V:ℝ)*r := by exact_mod_cast total_edges_le J r jdeg
      _ ≤ _ := mul_le_mul order rp (by positivity) (by positivity)
  obtain ⟨q,qp,room⟩ := capacity m hm _ _ size rp
  obtain ⟨tip,selected,_,disjoint⟩ := pack_from_reserve J D tips r q qp apart simple
    (fun v => by simpa [atVertex] using jdeg v) legal (by intro e he; exact_mod_cast room.trans_le (many e he))
  refine ⟨tip,fun e he => ⟨(selected e he).1,(selected e he).2.2.2⟩,disjoint,?_,?_⟩
  · intro e he
    exact mem_biUnion.mpr ⟨e,he,mem_insert_self _ _⟩
  · intro f hf
    obtain ⟨e,he,hit⟩ := mem_biUnion.mp hf
    rcases mem_insert.mp hit with rfl|side
    · exact mem_union_left _ he
    · exact mem_union_right _ ((selected e he).2.2.1 side)

end Overfull.Reserve
