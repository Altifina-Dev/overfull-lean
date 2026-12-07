import Overfull.V64SplitState

/-! The split of the vertex `u` in the proof of Lemma 7.2. The new vertices
are formed one at a time. At each step every end still at `u` has the share
`1/k`, where `k` vertices remain to be formed, and the flow network of the
manuscript rounds all the required counts together. The counts stay within
any integer bounds that hold on average: for every class of ends, for the
loops still at `u`, for the edges from `u` to a vertex already formed, and
for the edges between two formed vertices. -/

namespace Overfull.V64.Detachment

open Finset
open scoped Classical

section Occupants

variable {I G L P T N : Type*} [Fintype I] [DecidableEq G] [DecidableEq L] [DecidableEq P]
  [DecidableEq T] [DecidableEq N]

theorem mem_occupants_bundle (q : Classes I G L P T N) (p : P) (i : I) :
    i ∈ occupants q (bundleArc p) ↔ q.bundleOf i = p := by
  change i ∈ univ.filter _ ↔ _
  rw [mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩

theorem mem_occupants_kind (q : Classes I G L P T N) (t : T) (i : I) :
    i ∈ occupants q (kindArc t) ↔ q.kindOf (q.bundleOf i) = t := by
  change i ∈ univ.filter _ ↔ _
  rw [mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩

theorem mem_occupants_neighbor (q : Classes I G L P T N) (n : N) (i : I) :
    i ∈ occupants q (neighborArc n) ↔ q.neighborOf (q.kindOf (q.bundleOf i)) = n := by
  change i ∈ univ.filter _ ↔ _
  rw [mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩

end Occupants

theorem vertex_step_cast {M n k a b : ℕ} (low : a*(k+1) ≤ M) (hi : M ≤ b*(k+1))
    (pick : Rounds ((M:ℝ)/((k+1 : ℕ) : ℝ)) n) :
    a ≤ n ∧ n ≤ b ∧ n ≤ M ∧ a*k ≤ M-n ∧ M-n ≤ b*k := by
  rw [Nat.cast_add_one] at pick
  exact vertex_step low hi pick

theorem pair_step_cast {c n k a b : ℕ} (low : a*(k+2).choose 2 ≤ c)
    (hi : c ≤ b*(k+2).choose 2) (pick : Rounds (((2*c : ℕ) : ℝ)/((k+2 : ℕ) : ℝ)) n) :
    a*(k+1) ≤ n ∧ n ≤ b*(k+1) ∧ n ≤ c ∧
      a*(k+1).choose 2 ≤ c-n ∧ c-n ≤ b*(k+1).choose 2 := by
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at pick
  exact pair_step low hi pick

variable {Loop Single Lab Grp : Type} {m : ℕ}

theorem card_filter_not_touched (X : Finset Loop) (S : Finset (Ends Loop Single)) :
    (X.filter fun ℓ => ¬ touched S ℓ).card =
      X.card - (X.filter fun ℓ => touched S ℓ).card := by
  have dis : Disjoint (X.filter fun ℓ => touched S ℓ) (X.filter fun ℓ => ¬ touched S ℓ) := by
    rw [disjoint_left]
    intro ℓ h1 h2
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have union : (X.filter fun ℓ => touched S ℓ) ∪ (X.filter fun ℓ => ¬ touched S ℓ) = X := by
    ext ℓ
    rw [mem_union,mem_filter,mem_filter]
    tauto
  have h := card_union_of_disjoint dis
  rw [union] at h
  omega

theorem pos_of_ne_zero {x : Fin (m+1)} (h : x ≠ 0) : 1 ≤ x.val :=
  Nat.pos_of_ne_zero fun e => h (Fin.ext (by rw [e,Fin.val_zero]))

variable [Fintype Loop] [Fintype Single]

theorem inter_zero (f : Ends Loop Single → Fin (m+1)) (A : Finset (Ends Loop Single)) :
    A ∩ (univ.filter fun i => f i = 0) = A.filter fun i => f i = 0 := by
  ext i
  rw [mem_inter,mem_filter,mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,mem_univ _,h.2⟩⟩

/-- The classes of ends of which every new vertex receives a rounded equal
share: all ends, the ends with a given label, the ends in a given group of
labels, and the ends of the edges to `z`. -/
inductive Tracked (lab : Ends Loop Single → Lab) (grp : Lab → Grp) :
    Finset (Ends Loop Single) → Prop
  | all : Tracked lab grp univ
  | label (l : Lab) : Tracked lab grp (univ.filter fun i => lab i = l)
  | group (g : Grp) : Tracked lab grp (univ.filter fun i => grp (lab i) = g)
  | single : Tracked lab grp (univ.filter fun i => i.isRight = true)

/-- The classes of loops whose numbers between two new vertices are rounded:
all loops, and the loops of each of the two edge types. -/
inductive TrackedLoops (typ : Loop → Bool) : Finset Loop → Prop
  | all : TrackedLoops typ univ
  | kind (τ : Bool) : TrackedLoops typ (univ.filter fun ℓ => typ ℓ = τ)

/-- The route of an end through the sink side of the network: its edge type
with the position of its other end, and its bundle. The two ends of a loop
whose other end is still at `u` share the node of that loop; every other
end has a node of its own. -/
noncomputable def bnd (typ : Loop → Bool) (f : Ends Loop Single → Fin (m+1)) :
    Ends Loop Single → (Bool × Option (Fin (m+1))) × (Loop ⊕ Ends Loop Single)
  | .inl (ℓ,s) => ((typ ℓ,some (f (.inl (ℓ,!s)))),
      if f (.inl (ℓ,!s)) = 0 then .inl ℓ else .inr (.inl (ℓ,s)))
  | .inr x => ((false,none),.inr (.inr x))

/-- The network of one step: groups and labels on the source side; bundles,
edge types with current neighbors, and current neighbors on the sink side. -/
noncomputable def cls (typ : Loop → Bool) (lab : Ends Loop Single → Lab) (grp : Lab → Grp)
    (f : Ends Loop Single → Fin (m+1)) :
    Classes (Ends Loop Single) Grp Lab
      ((Bool × Option (Fin (m+1))) × (Loop ⊕ Ends Loop Single))
      (Bool × Option (Fin (m+1))) (Option (Fin (m+1))) where
  groupOf := grp
  labelOf := lab
  bundleOf := bnd typ f
  kindOf := Prod.fst
  neighborOf := Prod.snd

variable (typ : Loop → Bool) (lab : Ends Loop Single → Lab) (grp : Lab → Grp)
  (f : Ends Loop Single → Fin (m+1))

theorem tracked_occupants {A : Finset (Ends Loop Single)} (tr : Tracked lab grp A) :
    ∃ a, occupants (cls typ lab grp f) a = A := by
  cases tr with
  | all => exact ⟨returnArc (),rfl⟩
  | label l => exact ⟨labelArc l,rfl⟩
  | group g => exact ⟨groupArc g,rfl⟩
  | single =>
    refine ⟨neighborArc none,?_⟩
    ext i
    rw [mem_occupants_neighbor,mem_filter]
    rcases i with ⟨ℓ,s⟩ | x
    · constructor
      · intro h
        have h' : (some (f (.inl (ℓ,!s))) : Option (Fin (m+1))) = none := h
        exact (Option.some_ne_none _ h').elim
      · intro h
        have h' : false = true := h.2
        exact absurd h' (by decide)
    · exact ⟨fun _ => ⟨mem_univ _,rfl⟩,fun _ => rfl⟩

theorem trackedLoops_occupants {Λ : Finset Loop} (tr : TrackedLoops typ Λ) (ν : Fin (m+1)) :
    ∃ a, occupants (cls typ lab grp f) a = endsAt f Λ ν := by
  cases tr with
  | all =>
    refine ⟨neighborArc (some ν),?_⟩
    ext i
    rw [mem_occupants_neighbor]
    rcases i with ⟨ℓ,s⟩ | x
    · rw [loopEnd_mem_endsAt]
      constructor
      · intro h
        have h' : (some (f (.inl (ℓ,!s))) : Option (Fin (m+1))) = some ν := h
        exact ⟨mem_univ _,Option.some.inj h'⟩
      · intro h
        exact congrArg some h.2
    · constructor
      · intro h
        have h' : (none : Option (Fin (m+1))) = some ν := h
        exact (Option.some_ne_none _ h'.symm).elim
      · intro h
        obtain ⟨ℓ,s,eq,_⟩ := mem_endsAt.mp h
        exact (Sum.inr_ne_inl eq).elim
  | kind τ =>
    refine ⟨kindArc (τ,some ν),?_⟩
    ext i
    rw [mem_occupants_kind]
    rcases i with ⟨ℓ,s⟩ | x
    · rw [loopEnd_mem_endsAt,mem_filter]
      constructor
      · intro h
        have h' : (typ ℓ,(some (f (.inl (ℓ,!s))) : Option (Fin (m+1)))) = (τ,some ν) := h
        exact ⟨⟨mem_univ _,congrArg Prod.fst h'⟩,Option.some.inj (congrArg Prod.snd h')⟩
      · rintro ⟨⟨_,h1⟩,h2⟩
        exact Prod.ext h1 (congrArg some h2)
    · constructor
      · intro h
        have h' : ((false,none) : Bool × Option (Fin (m+1))) = (τ,some ν) := h
        have e : (none : Option (Fin (m+1))) = some ν := congrArg Prod.snd h'
        exact (Option.some_ne_none _ e.symm).elim
      · intro h
        obtain ⟨ℓ,s,eq,_⟩ := mem_endsAt.mp h
        exact (Sum.inr_ne_inl eq).elim

/-- The node of a loop that is still at `u` carries the share `2/K`. With
`K ≥ 2` the rounded flow selects at most one of its two ends. -/
theorem not_both_selected {S : Finset (Ends Loop Single)} {K : ℕ} (hK : 2 ≤ K) (ℓ : Loop)
    (round : Rounds (((occupants (cls typ lab grp f) (bundleArc ((typ ℓ,some 0),.inl ℓ)) ∩
      univ.filter fun i => f i = 0).card : ℝ)/(K : ℝ))
      (occupants (cls typ lab grp f) (bundleArc ((typ ℓ,some 0),.inl ℓ)) ∩ S).card)
    (h0 : f (.inl (ℓ,false)) = 0) (h1 : f (.inl (ℓ,true)) = 0) :
    ¬ ((.inl (ℓ,false) : Ends Loop Single) ∈ S ∧ (.inl (ℓ,true) : Ends Loop Single) ∈ S) := by
  rintro ⟨s0,s1⟩
  have ends (i : Ends Loop Single)
      (hi : i ∈ occupants (cls typ lab grp f) (bundleArc ((typ ℓ,some 0),.inl ℓ))) :
      i = .inl (ℓ,false) ∨ i = .inl (ℓ,true) := by
    rw [mem_occupants_bundle] at hi
    rcases i with ⟨ℓ',s⟩ | x
    · have second : (if f (.inl (ℓ',!s)) = 0 then (.inl ℓ' : Loop ⊕ Ends Loop Single)
          else .inr (.inl (ℓ',s))) = .inl ℓ := congrArg Prod.snd hi
      by_cases z : f (.inl (ℓ',!s)) = 0
      · rw [ite_eq_left z] at second
        have same : ℓ' = ℓ := Sum.inl.inj second
        subst same
        cases s
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rw [ite_eq_right z] at second
        exact (Sum.inr_ne_inl second).elim
    · have second : (.inr (.inr x) : Loop ⊕ Ends Loop Single) = .inl ℓ := congrArg Prod.snd hi
      exact (Sum.inr_ne_inl second).elim
  have in0 : (.inl (ℓ,false) : Ends Loop Single) ∈
      occupants (cls typ lab grp f) (bundleArc ((typ ℓ,some 0),.inl ℓ)) := by
    rw [mem_occupants_bundle]
    change ((typ ℓ,some (f (.inl (ℓ,true)))),
      if f (.inl (ℓ,true)) = 0 then (.inl ℓ : Loop ⊕ Ends Loop Single)
        else .inr (.inl (ℓ,false))) = _
    rw [h1,ite_eq_left rfl]
  have in1 : (.inl (ℓ,true) : Ends Loop Single) ∈
      occupants (cls typ lab grp f) (bundleArc ((typ ℓ,some 0),.inl ℓ)) := by
    rw [mem_occupants_bundle]
    change ((typ ℓ,some (f (.inl (ℓ,false)))),
      if f (.inl (ℓ,false)) = 0 then (.inl ℓ : Loop ⊕ Ends Loop Single)
        else .inr (.inl (ℓ,true))) = _
    rw [h0,ite_eq_left rfl]
  have distinct : (.inl (ℓ,false) : Ends Loop Single) ≠ .inl (ℓ,true) := fun e =>
    absurd (Prod.mk.inj (Sum.inl.inj e)).2 (by decide)
  have small : (occupants (cls typ lab grp f) (bundleArc ((typ ℓ,some 0),.inl ℓ)) ∩
      univ.filter fun i => f i = 0).card ≤ 2 := by
    rw [← card_pair distinct]
    apply card_le_card
    intro i hi
    rcases ends i (mem_inter.mp hi).1 with e | e
    · rw [e]
      exact mem_insert_self _ _
    · rw [e]
      exact mem_insert_of_mem (mem_singleton_self _)
  have large : 2 ≤ (occupants (cls typ lab grp f) (bundleArc ((typ ℓ,some 0),.inl ℓ)) ∩
      S).card := by
    rw [← card_pair distinct]
    apply card_le_card
    intro i hi
    rcases mem_insert.mp hi with e | e
    · rw [e]
      exact mem_inter.mpr ⟨in0,s0⟩
    · rw [mem_singleton.mp e]
      exact mem_inter.mpr ⟨in1,s1⟩
  have Kpos : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have ceil : ⌈((occupants (cls typ lab grp f) (bundleArc ((typ ℓ,some 0),.inl ℓ)) ∩
      univ.filter fun i => f i = 0).card : ℝ)/(K : ℝ)⌉ ≤ (1:ℤ) := by
    apply Int.ceil_le.mpr
    rw [div_le_iff₀ Kpos]
    have bound : ((occupants (cls typ lab grp f) (bundleArc ((typ ℓ,some 0),.inl ℓ)) ∩
        univ.filter fun i => f i = 0).card : ℝ) ≤ K := by
      exact_mod_cast small.trans hK
    simpa using bound
  have top := round.2.trans ceil
  omega

/-- The state when `k` vertices remain to be formed: position `0` stands
for them, and the positions from `k` on are the vertices already formed. -/
structure Stage (m k : ℕ) (f : Ends Loop Single → Fin (m+1)) : Prop where
  range : ∀ i, f i = 0 ∨ k ≤ (f i).val
  classes : ∀ A, Tracked lab grp A → ∀ a b : ℕ, a * (m+1) ≤ A.card → A.card ≤ b * (m+1) →
    (a * k ≤ (A.filter fun i => f i = 0).card ∧ (A.filter fun i => f i = 0).card ≤ b * k) ∧
    ∀ x : Fin (m+1), k ≤ x.val →
      a ≤ (A.filter fun i => f i = x).card ∧ (A.filter fun i => f i = x).card ≤ b
  loops : ∀ Λ, TrackedLoops typ Λ → ∀ a b : ℕ, a * (m+1).choose 2 ≤ Λ.card →
    Λ.card ≤ b * (m+1).choose 2 →
    (a * k.choose 2 ≤ (btw f Λ 0 0).card ∧ (btw f Λ 0 0).card ≤ b * k.choose 2) ∧
    (∀ x : Fin (m+1), k ≤ x.val →
      a * k ≤ (btw f Λ 0 x).card ∧ (btw f Λ 0 x).card ≤ b * k) ∧
    ∀ x y : Fin (m+1), k ≤ x.val → k ≤ y.val → x ≠ y →
      a ≤ (btw f Λ x y).card ∧ (btw f Λ x y).card ≤ b
  noLoop : ∀ ℓ, f (.inl (ℓ,false)) = f (.inl (ℓ,true)) → f (.inl (ℓ,false)) = 0

/-- Before the first step all ends are at `u`. -/
theorem Stage.init (m : ℕ) : Stage typ lab grp m (m+1) (fun _ : Ends Loop Single => 0) := by
  refine ⟨fun _ => Or.inl rfl,?_,?_,fun _ _ => rfl⟩
  · intro A _ a b low hi
    have all : (A.filter fun _ : Ends Loop Single => (0 : Fin (m+1)) = 0) = A :=
      filter_true_of_mem fun _ _ => rfl
    refine ⟨by rw [all]; exact ⟨low,hi⟩,fun x hx => ?_⟩
    have lt := x.isLt
    omega
  · intro Λ _ a b low hi
    have all : btw (fun _ : Ends Loop Single => (0 : Fin (m+1))) Λ 0 0 = Λ := by
      unfold btw
      exact filter_true_of_mem fun _ _ => Or.inl ⟨rfl,rfl⟩
    refine ⟨by rw [all]; exact ⟨low,hi⟩,fun x hx => ?_,fun x _ hx => ?_⟩
    · have lt := x.isLt
      omega
    · have lt := x.isLt
      omega

variable {typ lab grp f}

/-- One step of the split: the next vertex takes a rounded share `1/(k+2)`
of every class, and the bounds pass to the remaining `k+1` vertices. -/
theorem Stage.step [Fintype Lab] [Fintype Grp] {k : ℕ} (h : Stage typ lab grp m (k+2) f)
    (km : k + 1 ≤ m) : ∃ g : Ends Loop Single → Fin (m+1), Stage typ lab grp m (k+1) g := by
  obtain ⟨S,sub,round⟩ := select_on (cls typ lab grp f) (univ.filter fun i => f i = 0) (k+2)
    (by omega)
  have hS : ∀ i ∈ S, f i = 0 := fun i hi => (mem_filter.mp (sub hi)).2
  obtain ⟨pos,hpv⟩ : ∃ pos : Fin (m+1), pos.val = k+1 := ⟨⟨k+1,by omega⟩,rfl⟩
  have hpos : pos ≠ 0 := by
    intro e
    have v := congrArg Fin.val e
    rw [hpv,Fin.val_zero] at v
    omega
  have fresh : ∀ i, f i ≠ pos := by
    intro i e
    rcases h.range i with z | big
    · exact hpos (e.symm.trans z)
    · rw [e,hpv] at big
      omega
  have single : ∀ ℓ, ¬ ((.inl (ℓ,false) : Ends Loop Single) ∈ S ∧
      (.inl (ℓ,true) : Ends Loop Single) ∈ S) := by
    rintro ℓ ⟨s0,s1⟩
    exact not_both_selected typ lab grp f (by omega : 2 ≤ k+2) ℓ (round _) (hS _ s0) (hS _ s1)
      ⟨s0,s1⟩
  have classRound : ∀ A, Tracked lab grp A →
      Rounds (((A.filter fun i => f i = 0).card : ℝ)/((k+2 : ℕ) : ℝ)) (A ∩ S).card := by
    intro A tr
    obtain ⟨arc,harc⟩ := tracked_occupants typ lab grp f tr
    have r := round arc
    rw [harc,inter_zero f A] at r
    exact r
  have loopRound : ∀ Λ, TrackedLoops typ Λ → ∀ ν,
      Rounds (((endsAt f Λ ν ∩ univ.filter fun i => f i = 0).card : ℝ)/((k+2 : ℕ) : ℝ))
        (endsAt f Λ ν ∩ S).card := by
    intro Λ tr ν
    obtain ⟨arc,harc⟩ := trackedLoops_occupants typ lab grp f tr ν
    have r := round arc
    rw [harc] at r
    exact r
  have far {x : Fin (m+1)} (hx : k + 1 ≤ x.val) (xp : x ≠ pos) : k + 2 ≤ x.val ∧ x ≠ 0 := by
    have ne : x.val ≠ k+1 := fun e => xp (Fin.ext (e.trans hpv.symm))
    refine ⟨by omega,fun e => ?_⟩
    rw [e,Fin.val_zero] at hx
    omega
  refine ⟨move f S pos,⟨?_,?_,?_,fun ℓ eq => move_noLoop fresh single h.noLoop ℓ eq⟩⟩
  · intro i
    by_cases hi : i ∈ S
    · have e : (move f S pos i).val = k+1 := by rw [move_of_mem hi,hpv]
      exact Or.inr e.ge
    · rw [move_of_notMem hi]
      rcases h.range i with z | big
      · exact Or.inl z
      · exact Or.inr (by omega)
  · intro A tr a b low hi
    obtain ⟨⟨l0,h0⟩,old⟩ := h.classes A tr a b low hi
    obtain ⟨n1,n2,_,r1,r2⟩ := vertex_step_cast l0 h0 (classRound A tr)
    refine ⟨?_,?_⟩
    · rw [card_filter_move_zero A hpos hS]
      exact ⟨r1,r2⟩
    · intro x hx
      by_cases xp : x = pos
      · rw [xp,filter_move_pos A fresh]
        exact ⟨n1,n2⟩
      · obtain ⟨big,x0⟩ := far hx xp
        rw [filter_move_other A xp x0 hS]
        exact old x big
  · intro Λ tr a b low hi
    obtain ⟨⟨c0,c1⟩,opn,prs⟩ := h.loops Λ tr a b low hi
    have r0 := loopRound Λ tr 0
    rw [card_endsAt_zero] at r0
    obtain ⟨o1,o2,_,z1,z2⟩ := pair_step_cast c0 c1 r0
    have sel (ν : Fin (m+1)) := card_endsAt_inter (f := f) (S := S) Λ ν hS (fun ℓ _ => single ℓ)
    have openStep : ∀ x : Fin (m+1), k + 2 ≤ x.val → x ≠ 0 →
        (a ≤ ((btw f Λ 0 x).filter fun ℓ => touched S ℓ).card ∧
          ((btw f Λ 0 x).filter fun ℓ => touched S ℓ).card ≤ b) ∧
        (a * (k+1) ≤ ((btw f Λ 0 x).filter fun ℓ => ¬ touched S ℓ).card ∧
          ((btw f Λ 0 x).filter fun ℓ => ¬ touched S ℓ).card ≤ b * (k+1)) := by
      intro x big x0
      obtain ⟨m0,m1⟩ := opn x big
      have rx := loopRound Λ tr x
      rw [card_endsAt_open Λ x0,sel x] at rx
      obtain ⟨p1,p2,_,q1,q2⟩ := vertex_step_cast m0 m1 rx
      rw [card_filter_not_touched]
      exact ⟨⟨p1,p2⟩,q1,q2⟩
    rw [sel 0] at o1 o2 z1 z2
    refine ⟨?_,?_,?_⟩
    · rw [btw_move_zero_zero Λ hpos,card_filter_not_touched]
      exact ⟨z1,z2⟩
    · intro x hx
      by_cases xp : x = pos
      · rw [xp,btw_move_zero_pos Λ hpos fresh hS single]
        exact ⟨o1,o2⟩
      · obtain ⟨big,x0⟩ := far hx xp
        rw [btw_move_zero_other Λ xp hpos]
        exact (openStep x big x0).2
    · intro x y hx hy xy
      by_cases xp : x = pos
      · have yp : y ≠ pos := fun e => xy (xp.trans e.symm)
        obtain ⟨big,y0⟩ := far hy yp
        rw [xp,btw_move_pos_other Λ yp y0 fresh hS]
        exact (openStep y big y0).1
      · obtain ⟨bigx,x0⟩ := far hx xp
        by_cases yp : y = pos
        · rw [yp,btw_comm,btw_move_pos_other Λ xp x0 fresh hS]
          exact (openStep x bigx x0).1
        · obtain ⟨bigy,y0⟩ := far hy yp
          rw [btw_move_others Λ xp yp x0 y0 hS]
          exact prs x y bigx bigy xy

variable (typ lab grp)

theorem exists_stage [Fintype Lab] [Fintype Grp] (m : ℕ) :
    ∀ j, j ≤ m → ∃ f : Ends Loop Single → Fin (m+1), Stage typ lab grp m (m+1-j) f
  | 0, _ => ⟨fun _ => 0,Stage.init typ lab grp m⟩
  | j+1, hj => by
    obtain ⟨f,hf⟩ := exists_stage m j (by omega)
    obtain ⟨k,hk⟩ : ∃ k, m + 1 - j = k + 2 := ⟨m - j - 1,by omega⟩
    rw [hk] at hf
    obtain ⟨g,hg⟩ := hf.step (by omega)
    refine ⟨g,?_⟩
    have next : m + 1 - (j+1) = k + 1 := by omega
    rw [next]
    exact hg

/-- The balanced split of the vertex `u` into `m+1 ≥ 2` vertices. Every
class of ends, and every class of loops between two of the new vertices, is
divided within any integer bounds that hold on average, and no loop keeps
both ends at one vertex. -/
theorem balanced_split [Fintype Lab] [Fintype Grp] {m : ℕ} (hm : 1 ≤ m) :
    ∃ f : Ends Loop Single → Fin (m+1),
      (∀ A, Tracked lab grp A → ∀ a b : ℕ, a * (m+1) ≤ A.card → A.card ≤ b * (m+1) →
        ∀ x, a ≤ (A.filter fun i => f i = x).card ∧ (A.filter fun i => f i = x).card ≤ b) ∧
      (∀ Λ, TrackedLoops typ Λ → ∀ a b : ℕ, a * (m+1).choose 2 ≤ Λ.card →
        Λ.card ≤ b * (m+1).choose 2 →
        ∀ x y, x ≠ y → a ≤ (btw f Λ x y).card ∧ (btw f Λ x y).card ≤ b) ∧
      ∀ ℓ, f (.inl (ℓ,false)) ≠ f (.inl (ℓ,true)) := by
  obtain ⟨f,hf⟩ := exists_stage typ lab grp m m le_rfl
  have one : m + 1 - m = 1 := by omega
  rw [one] at hf
  refine ⟨f,?_,?_,?_⟩
  · intro A tr a b low hi x
    obtain ⟨⟨l0,h0⟩,rest⟩ := hf.classes A tr a b low hi
    by_cases x0 : x = 0
    · rw [x0]
      exact ⟨by omega,by omega⟩
    · exact rest x (pos_of_ne_zero x0)
  · intro Λ tr a b low hi x y xy
    obtain ⟨_,opn,prs⟩ := hf.loops Λ tr a b low hi
    by_cases x0 : x = 0
    · have y0 : y ≠ 0 := fun e => xy (x0.trans e.symm)
      have bound := opn y (pos_of_ne_zero y0)
      rw [x0]
      exact ⟨by omega,by omega⟩
    · by_cases y0 : y = 0
      · have bound := opn x (pos_of_ne_zero x0)
        rw [y0,btw_comm]
        exact ⟨by omega,by omega⟩
      · exact prs x y (pos_of_ne_zero x0) (pos_of_ne_zero y0) xy
  · intro ℓ eq
    have z := hf.noLoop ℓ eq
    have z' : f (.inl (ℓ,true)) = 0 := eq.symm.trans z
    have choose : 1 ≤ (m+1).choose 2 := Nat.choose_pos (by omega)
    obtain ⟨⟨_,top⟩,_,_⟩ := hf.loops univ TrackedLoops.all 0 (Fintype.card Loop)
      (by rw [Nat.zero_mul]; exact Nat.zero_le _)
      (by rw [card_univ]; exact Nat.le_mul_of_pos_right _ choose)
    have mem : ℓ ∈ btw f univ 0 0 := mem_btw.mpr ⟨mem_univ _,Or.inl ⟨z,z'⟩⟩
    have positive := card_pos.mpr ⟨ℓ,mem⟩
    have none : (1:ℕ).choose 2 = 0 := by decide
    rw [none,Nat.mul_zero] at top
    omega

end Overfull.V64.Detachment
