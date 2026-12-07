import Overfull.V64KempeBalancing

/-! Lemma 2.1 of the multigraph manuscript: balancing the color classes of
an edge coloring while keeping coverage of `U` and every coverage parity.

The partition of the vertex set is given by its class function `part`:
the value `none` marks the set `U`, the values `some (.inl (i,true))` and
`some (.inl (i,false))` mark the two sides `A i` and `B i` of the `i`-th
signed set, and `some (.inr j)` marks the `j`-th further set. -/

namespace Overfull.V64

open Finset
open scoped Classical

variable {V E C : Type*} [Fintype V]

/-- The number of vertices with property `S` covered by color `i`. -/
noncomputable def Multigraph.coverCount (G : Multigraph V E) (c : E → C) (i : C)
    (S : V → Prop) : ℕ :=
  (univ.filter fun v => S v ∧ ∃ e, G.Incident v e ∧ c e = i).card

theorem Multigraph.coverCount_congr (G : Multigraph V E) (c : E → C) (i : C)
    {S T : V → Prop} (h : ∀ v, S v ↔ T v) : G.coverCount c i S = G.coverCount c i T := by
  unfold Multigraph.coverCount
  congr 1
  ext v
  simp only [mem_filter,mem_univ,true_and,h v]

theorem Multigraph.coverCount_false (G : Multigraph V E) (c : E → C) (i : C) :
    G.coverCount c i (fun _ => False) = 0 := by
  unfold Multigraph.coverCount
  simp

namespace Balance

variable {J : Multigraph V E}

private theorem signed_score {L : Type*} (f : Kempe.Coloring J C) (a : C) (lab : V → L) (l : L)
    (side : V → Bool) :
    Kempe.partScore f a lab l side =
      (J.coverCount f a (fun v => lab v = l ∧ side v = true) : ℤ) -
        J.coverCount f a (fun v => lab v = l ∧ side v = false) := by
  rw [Kempe.partScore_eq_cards]
  unfold Multigraph.coverCount
  congr 2 <;>
  · congr 1
    ext v
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨x,y⟩ => ⟨y,x⟩,fun ⟨x,y⟩ => ⟨y,x⟩⟩

private theorem plain_score {L : Type*} (f : Kempe.Coloring J C) (a : C) (lab : V → L) (l : L) :
    Kempe.partScore f a lab l (fun _ => true) = (J.coverCount f a (fun v => lab v = l) : ℤ) := by
  rw [signed_score]
  have none : J.coverCount f a (fun v => lab v = l ∧ (fun _ : V => true) v = false) = 0 := by
    rw [J.coverCount_congr f a (T := fun _ => False)
      (fun v => ⟨fun h => Bool.noConfusion h.2,False.elim⟩)]
    exact J.coverCount_false f a
  rw [none,Nat.cast_zero,sub_zero]
  exact congrArg Nat.cast (J.coverCount_congr f a (fun v => and_iff_left rfl))

variable {p h : ℕ}

/-- The label of a vertex: its set of the partition, forgetting the side. -/
private def lab (part : V → Option ((Fin p × Bool) ⊕ Fin h)) (v : V) : Option (Fin p ⊕ Fin h) :=
  (part v).map (Sum.map Prod.fst id)

/-- The side of a vertex of a signed set. Other vertices are placed on the positive side. -/
private def side (part : V → Option ((Fin p × Bool) ⊕ Fin h)) (v : V) : Bool :=
  match part v with
  | some (.inl (_,s)) => s
  | _ => true

omit [Fintype V] in
private theorem lab_none (part : V → Option ((Fin p × Bool) ⊕ Fin h)) (v : V) :
    lab part v = none ↔ part v = none := by
  unfold lab
  cases part v <;> simp

omit [Fintype V] in
private theorem lab_plain (part : V → Option ((Fin p × Bool) ⊕ Fin h)) (v : V) (j : Fin h) :
    lab part v = some (.inr j) ↔ part v = some (.inr j) := by
  unfold lab
  rcases part v with _ | ((⟨i,s⟩) | k) <;> simp

omit [Fintype V] in
private theorem lab_signed (part : V → Option ((Fin p × Bool) ⊕ Fin h)) (v : V) (i : Fin p) :
    lab part v = some (.inl i) ↔ ∃ s, part v = some (.inl (i,s)) := by
  unfold lab
  rcases part v with _ | ((⟨k,s⟩) | k) <;> simp

omit [Fintype V] in
private theorem lab_side (part : V → Option ((Fin p × Bool) ⊕ Fin h)) (v : V) (i : Fin p) (s : Bool) :
    (lab part v = some (.inl i) ∧ side part v = s) ↔ part v = some (.inl (i,s)) := by
  unfold lab side
  rcases part v with _ | ((⟨k,t⟩) | k) <;> simp

end Balance

open Balance in
/-- Lemma 2.1. Conditions (a)–(d) are `coversU`, the class function `part`,
the two parity hypotheses, and `congruent` together with `mean`. -/
theorem balance_color_classes [Fintype E] {Δ p h : ℕ} (J : Multigraph V E) (c : E → Fin Δ)
    (proper : J.Proper c) (part : V → Option ((Fin p × Bool) ⊕ Fin h))
    (coversU : ∀ v, part v = none → ∀ a, ∃ e, J.Incident v e ∧ c e = a)
    (paritySigned : ∀ i a b,
      J.coverCount c a (fun v => ∃ s, part v = some (.inl (i,s))) % 2 =
        J.coverCount c b (fun v => ∃ s, part v = some (.inl (i,s))) % 2)
    (parityPlain : ∀ j a b,
      J.coverCount c a (fun v => part v = some (.inr j)) % 2 =
        J.coverCount c b (fun v => part v = some (.inr j)) % 2)
    (d : Fin p → ℤ)
    (congruent : ∀ i a, Even ((J.coverCount c a (fun v => part v = some (.inl (i,true))) : ℤ) -
      J.coverCount c a (fun v => part v = some (.inl (i,false))) - d i))
    (mean : ∀ i, ∑ a, ((J.coverCount c a (fun v => part v = some (.inl (i,true))) : ℤ) -
      J.coverCount c a (fun v => part v = some (.inl (i,false)))) = (Δ : ℤ) * d i) :
    ∃ c' : E → Fin Δ, J.Proper c' ∧
      (∀ v, part v = none → ∀ a, ∃ e, J.Incident v e ∧ c' e = a) ∧
      (∀ i a, J.coverCount c' a (fun v => ∃ s, part v = some (.inl (i,s))) % 2 =
        J.coverCount c a (fun v => ∃ s, part v = some (.inl (i,s))) % 2) ∧
      (∀ j a, J.coverCount c' a (fun v => part v = some (.inr j)) % 2 =
        J.coverCount c a (fun v => part v = some (.inr j)) % 2) ∧
      (∀ i a, (J.coverCount c' a (fun v => part v = some (.inl (i,true))) : ℤ) -
        J.coverCount c' a (fun v => part v = some (.inl (i,false))) = d i) ∧
      ∀ a b, (univ.filter fun e => c' e = a).card ≤
        (univ.filter fun e => c' e = b).card + (2*p+h) := by
  let f : Kempe.Coloring J (Fin Δ) := ⟨c,proper⟩
  let U : Finset V := univ.filter fun v => part v = none
  let emb : Fin p ↪ Fin p ⊕ Fin h := ⟨Sum.inl,Sum.inl_injective⟩
  let signed : Finset (Fin p ⊕ Fin h) := univ.map emb
  let goal : Fin p ⊕ Fin h → ℤ := Sum.elim d (fun _ => 0)
  have plainSigned (g : Kempe.Coloring J (Fin Δ)) (a : Fin Δ) (i : Fin p) :
      Kempe.partScore g a (lab part) (some (.inl i)) (fun _ => true) =
        (J.coverCount g a (fun v => ∃ s, part v = some (.inl (i,s))) : ℤ) := by
    rw [plain_score]
    exact congrArg Nat.cast (J.coverCount_congr g a (fun v => lab_signed part v i))
  have plainOther (g : Kempe.Coloring J (Fin Δ)) (a : Fin Δ) (j : Fin h) :
      Kempe.partScore g a (lab part) (some (.inr j)) (fun _ => true) =
        (J.coverCount g a (fun v => part v = some (.inr j)) : ℤ) := by
    rw [plain_score]
    exact congrArg Nat.cast (J.coverCount_congr g a (fun v => lab_plain part v j))
  have signedScore (g : Kempe.Coloring J (Fin Δ)) (a : Fin Δ) (i : Fin p) :
      Kempe.partScore g a (lab part) (some (.inl i)) (side part) =
        (J.coverCount g a (fun v => part v = some (.inl (i,true))) : ℤ) -
          J.coverCount g a (fun v => part v = some (.inl (i,false))) := by
    rw [signed_score]
    rw [J.coverCount_congr g a (fun v => lab_side part v i true),
      J.coverCount_congr g a (fun v => lab_side part v i false)]
  have exceptional (v : V) : lab part v = none ↔ v ∈ U := by
    rw [lab_none]
    simp [U]
  have saturated (v : V) (hv : v ∈ U) (a : Fin Δ) : Kempe.hit f v a :=
    coversU v (mem_filter.mp hv).2 a
  have common (l : Fin p ⊕ Fin h) (a b : Fin Δ) :
      Even (Kempe.partScore f a (lab part) (some l) (fun _ => true) -
        Kempe.partScore f b (lab part) (some l) (fun _ => true)) := by
    cases l with
    | inl i =>
      rw [plainSigned,plainSigned]
      have par := paritySigned i a b
      exact ⟨((J.coverCount c a (fun v => ∃ s, part v = some (.inl (i,s))) : ℤ) -
        J.coverCount c b (fun v => ∃ s, part v = some (.inl (i,s))))/2,by
          change ((J.coverCount c a _ : ℕ) : ℤ) - ((J.coverCount c b _ : ℕ) : ℤ) = _
          omega⟩
    | inr j =>
      rw [plainOther,plainOther]
      have par := parityPlain j a b
      exact ⟨((J.coverCount c a (fun v => part v = some (.inr j)) : ℤ) -
        J.coverCount c b (fun v => part v = some (.inr j)))/2,by
          change ((J.coverCount c a _ : ℕ) : ℤ) - ((J.coverCount c b _ : ℕ) : ℤ) = _
          omega⟩
  have congr' (l : Fin p ⊕ Fin h) (hl : l ∈ signed) (a : Fin Δ) :
      Even (Kempe.partScore f a (lab part) (some l) (side part) - goal l) := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hl
    change Even (Kempe.partScore f a (lab part) (some (.inl i)) (side part) - d i)
    rw [signedScore]
    exact congruent i a
  have mean' (l : Fin p ⊕ Fin h) (hl : l ∈ signed) :
      ∑ a, Kempe.partScore f a (lab part) (some l) (side part) =
        (Fintype.card (Fin Δ) : ℤ) * goal l := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hl
    change ∑ a, Kempe.partScore f a (lab part) (some (.inl i)) (side part) =
      (Fintype.card (Fin Δ) : ℤ) * d i
    rw [Fintype.card_fin]
    simp only [signedScore]
    exact mean i
  obtain ⟨g,covers,parities,exact,sizes⟩ := Kempe.labeled_signed_balancing f U (lab part)
    exceptional (side part) signed goal saturated common congr' mean'
  refine ⟨g,g.proper,fun v hv a => covers v (mem_filter.mpr ⟨mem_univ _,hv⟩) a,?_,?_,?_,?_⟩
  · intro i a
    have par := parities (.inl i) a
    rw [plainSigned,plainSigned] at par
    obtain ⟨k,hk⟩ := par
    change ((J.coverCount g a _ : ℕ) : ℤ) - ((J.coverCount c a _ : ℕ) : ℤ) = _ at hk
    omega
  · intro j a
    have par := parities (.inr j) a
    rw [plainOther,plainOther] at par
    obtain ⟨k,hk⟩ := par
    change ((J.coverCount g a _ : ℕ) : ℤ) - ((J.coverCount c a _ : ℕ) : ℤ) = _ at hk
    omega
  · intro i a
    have ex := exact (.inl i) (mem_map.mpr ⟨i,mem_univ _,rfl⟩) a
    rw [signedScore] at ex
    exact ex
  · intro a b
    have bound := sizes a b
    have cards : Fintype.card (Fin p ⊕ Fin h) + signed.card = 2*p+h := by
      simp only [signed,card_map,card_univ,Fintype.card_sum,Fintype.card_fin]
      omega
    rw [cards] at bound
    have key (x : Fin Δ) : (univ.filter fun e => g e = x).card = (Kempe.colorClass g x).card := by
      unfold Kempe.colorClass
      congr
    rw [key a,key b]
    exact bound

end Overfull.V64
