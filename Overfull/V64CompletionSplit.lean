import Overfull.V64BalancedSplit
import Overfull.V64CompletionPairGraph

/-! The distribution of the missing incidences in the proof of Lemma 7.2.
The vertex `u` of the auxiliary graph `Q` carries the two ends of every
ordinary loop, the two ends of the loop of every pair of missing
incidences, and one end for every single missing incidence. Its ends are
labelled by the ordinary label or by the old vertex of the incidence, and
the labels are grouped. The balanced split of `u` gives the new vertex of
every missing incidence and the two new vertices of every ordinary edge.
This file translates the bounds of the split into counts of missing
incidences and of ordinary edges. -/

namespace Overfull.V64

open Finset Detachment
open scoped Classical

/-- Counting a class of a disjoint union that lies in the left part. -/
theorem card_filter_inl {α β : Type*} [Fintype α] [Fintype β] (P : α ⊕ β → Prop)
    (Q : α → Prop) (right : ∀ b, ¬ P (.inr b)) (left : ∀ a, P (.inl a) ↔ Q a)
    {d : DecidablePred P} {d' : DecidablePred Q} :
    (univ.filter P).card = (univ.filter Q).card := by
  have eq : univ.filter P = (univ.filter Q).map ⟨Sum.inl,Sum.inl_injective⟩ := by
    ext x
    rw [mem_filter,mem_map]
    constructor
    · rintro ⟨_,hP⟩
      rcases x with a | b
      · exact ⟨a,mem_filter.mpr ⟨mem_univ _,(left a).mp hP⟩,rfl⟩
      · exact (right b hP).elim
    · rintro ⟨a,ha,eq⟩
      have same : Sum.inl a = x := eq
      rw [← same]
      exact ⟨mem_univ _,(left a).mpr (mem_filter.mp ha).2⟩
  rw [eq,card_map]

/-- Counting a class of a disjoint union that lies in the right part. -/
theorem card_filter_inr {α β : Type*} [Fintype α] [Fintype β] (P : α ⊕ β → Prop)
    (Q : β → Prop) (left : ∀ a, ¬ P (.inl a)) (right : ∀ b, P (.inr b) ↔ Q b)
    {d : DecidablePred P} {d' : DecidablePred Q} :
    (univ.filter P).card = (univ.filter Q).card := by
  have eq : univ.filter P = (univ.filter Q).map ⟨Sum.inr,Sum.inr_injective⟩ := by
    ext x
    rw [mem_filter,mem_map]
    constructor
    · rintro ⟨_,hP⟩
      rcases x with a | b
      · exact (left a hP).elim
      · exact ⟨b,mem_filter.mpr ⟨mem_univ _,(right b).mp hP⟩,rfl⟩
    · rintro ⟨b,hb,eq⟩
      have same : Sum.inr b = x := eq
      rw [← same]
      exact ⟨mem_univ _,(right b).mpr (mem_filter.mp hb).2⟩
  rw [eq,card_map]

theorem card_filter_isLeft {α β : Type*} [Fintype α] [Fintype β]
    {d : DecidablePred fun x : α ⊕ β => x.isLeft = true} :
    (univ.filter fun x : α ⊕ β => x.isLeft = true).card = Fintype.card α := by
  have eq : (univ.filter fun x : α ⊕ β => x.isLeft = true) =
      (univ : Finset α).map ⟨Sum.inl,Sum.inl_injective⟩ := by
    ext x
    rw [mem_filter,mem_map]
    rcases x with a | b
    · exact ⟨fun _ => ⟨a,mem_univ _,rfl⟩,fun _ => ⟨mem_univ _,rfl⟩⟩
    · constructor
      · intro h
        exact (Bool.false_ne_true h.2).elim
      · rintro ⟨a,_,eq⟩
        exact (Sum.inl_ne_inr eq).elim
  rw [eq,card_map,card_univ]

theorem card_filter_isRight {α β : Type*} [Fintype α] [Fintype β]
    {d : DecidablePred fun x : α ⊕ β => x.isRight = true} :
    (univ.filter fun x : α ⊕ β => x.isRight = true).card = Fintype.card β := by
  have eq : (univ.filter fun x : α ⊕ β => x.isRight = true) =
      (univ : Finset β).map ⟨Sum.inr,Sum.inr_injective⟩ := by
    ext x
    rw [mem_filter,mem_map]
    rcases x with a | b
    · constructor
      · intro h
        exact (Bool.false_ne_true h.2).elim
      · rintro ⟨b,_,eq⟩
        exact (Sum.inr_ne_inl eq).elim
    · exact ⟨fun _ => ⟨b,mem_univ _,rfl⟩,fun _ => ⟨mem_univ _,rfl⟩⟩
  rw [eq,card_map,card_univ]

/-- A count that lies within every pair of integer bounds valid on average
is the floor or the ceiling of the average. -/
theorem Detachment.rounds_of_window {M t n : ℕ} (ht : 0 < t)
    (h : ∀ a b : ℕ, a * t ≤ M → M ≤ b * t → a ≤ n ∧ n ≤ b) :
    Rounds ((M : ℝ) / (t : ℝ)) n := by
  have tpos : (0:ℝ) < (t:ℝ) := by exact_mod_cast ht
  unfold Rounds
  constructor
  · have succ := Nat.lt_mul_div_succ M ht
    have lowN : M / t ≤ n :=
      (h (M / t) (M / t + 1) (Nat.div_mul_le_self M t) (by
        rw [Nat.mul_comm]
        exact succ.le)).1
    have lt : M < (n + 1) * t := by
      calc M < t * (M / t + 1) := succ
        _ ≤ t * (n + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = (n + 1) * t := Nat.mul_comm _ _
    have real : (M : ℝ) / (t : ℝ) < ((n : ℝ) + 1) := by
      rw [div_lt_iff₀ tpos]
      exact_mod_cast lt
    have fl : ⌊(M : ℝ) / (t : ℝ)⌋ < (n : ℤ) + 1 := Int.floor_lt.mpr (by
      push_cast
      exact real)
    omega
  · rcases Nat.eq_zero_or_pos n with zero | pos
    · subst zero
      exact_mod_cast Int.ceil_nonneg (div_nonneg (Nat.cast_nonneg M) tpos.le)
    · have gt : (n - 1) * t < M := by
        by_contra not
        have top := (h 0 (n - 1) (by
          rw [Nat.zero_mul]
          exact Nat.zero_le _) (Nat.le_of_not_lt not)).2
        omega
      have real : ((n : ℝ) - 1) < (M : ℝ) / (t : ℝ) := by
        rw [lt_div_iff₀ tpos]
        have c : (((n - 1) * t : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast gt
        rw [Nat.cast_mul,Nat.cast_sub pos,Nat.cast_one] at c
        exact c
      have ce : (n : ℤ) - 1 < ⌈(M : ℝ) / (t : ℝ)⌉ := Int.lt_ceil.mpr (by
        push_cast
        exact real)
      omega

/-- The labels of the ends at `u`: the common label of the ends of the
ordinary loops, and the old vertex of a missing incidence. -/
inductive EndLabel (V : Type)
  | ordinary : EndLabel V
  | old (v : V) : EndLabel V

/-- The groups of labels: the ordinary label, the marked labels, the
unmarked labels of deficiency at most three, and the remaining old labels. -/
inductive EndGroup
  | ordinary
  | marked
  | low
  | rest

noncomputable instance (V : Type) [Fintype V] : Fintype (EndLabel V) :=
  Fintype.ofSurjective (fun o : Option V => match o with
    | none => EndLabel.ordinary
    | some v => EndLabel.old v) (by
      rintro (_ | v)
      · exact ⟨none,rfl⟩
      · exact ⟨some v,rfl⟩)

noncomputable instance : Fintype EndGroup :=
  Fintype.ofSurjective (fun b : Bool × Bool => match b with
    | (false,false) => EndGroup.ordinary
    | (false,true) => EndGroup.marked
    | (true,false) => EndGroup.low
    | (true,true) => EndGroup.rest) (by
      rintro (_ | _ | _ | _)
      · exact ⟨(false,false),rfl⟩
      · exact ⟨(false,true),rfl⟩
      · exact ⟨(true,false),rfl⟩
      · exact ⟨(true,true),rfl⟩)

section Labels

variable {V E : Type} [Fintype V] [Fintype E] (L : Multigraph V E) (D : ℕ)

/-- The group of a label. A vertex is marked if it lies in a set `X` of old
vertices with `p(X) ≤ 64`. -/
noncomputable def groupOf : EndLabel V → EndGroup
  | .ordinary => .ordinary
  | .old v => if v ∈ L.markedVertices D then .marked
      else if D - L.degree v ≤ 3 then .low else .rest

theorem groupOf_old_marked (v : V) :
    groupOf L D (.old v) = .marked ↔ v ∈ L.markedVertices D := by
  change (if v ∈ L.markedVertices D then EndGroup.marked
    else if D - L.degree v ≤ 3 then EndGroup.low else EndGroup.rest) = EndGroup.marked ↔ _
  by_cases h : v ∈ L.markedVertices D
  · rw [ite_eq_left h]
    exact ⟨fun _ => h,fun _ => rfl⟩
  · rw [ite_eq_right h]
    by_cases h3 : D - L.degree v ≤ 3
    · rw [ite_eq_left h3]
      exact ⟨fun eq => (by cases eq),fun m => (h m).elim⟩
    · rw [ite_eq_right h3]
      exact ⟨fun eq => (by cases eq),fun m => (h m).elim⟩

theorem groupOf_old_low (v : V) :
    groupOf L D (.old v) = .low ↔
      v ∈ univ.filter (fun v => v ∉ L.markedVertices D ∧ D - L.degree v ≤ 3) := by
  rw [mem_filter]
  change (if v ∈ L.markedVertices D then EndGroup.marked
    else if D - L.degree v ≤ 3 then EndGroup.low else EndGroup.rest) = EndGroup.low ↔ _
  by_cases h : v ∈ L.markedVertices D
  · rw [ite_eq_left h]
    exact ⟨fun eq => (by cases eq),fun m => (m.2.1 h).elim⟩
  · rw [ite_eq_right h]
    by_cases h3 : D - L.degree v ≤ 3
    · rw [ite_eq_left h3]
      exact ⟨fun _ => ⟨mem_univ _,h,h3⟩,fun _ => rfl⟩
    · rw [ite_eq_right h3]
      exact ⟨fun eq => (by cases eq),fun m => (h3 m.2.2).elim⟩

end Labels

section Ends

variable {V E Pair Single : Type} [Fintype E] {L : Multigraph V E} {D : ℕ}
  (O : Type) (e : (Pair × Bool) ⊕ Single ≃ Missing L D)

/-- The end at `u` that carries a missing incidence: an end of the loop of
its pair, or the end at `u` of its edge to `z`. -/
def endOf (ms : Missing L D) : Ends (O ⊕ Pair) Single :=
  Sum.elim (fun pb : Pair × Bool => .inl (.inr pb.1,pb.2)) (fun x : Single => .inr x)
    (e.symm ms)

theorem endOf_pair (p : Pair) (s : Bool) :
    endOf O e (e (.inl (p,s))) = .inl (.inr p,s) := by
  unfold endOf
  rw [Equiv.symm_apply_apply]
  rfl

theorem endOf_single (x : Single) : endOf O e (e (.inr x)) = .inr x := by
  unfold endOf
  rw [Equiv.symm_apply_apply]
  rfl

/-- The label of an end. -/
def labelOf : Ends (O ⊕ Pair) Single → EndLabel V
  | .inl (.inl _,_) => .ordinary
  | .inl (.inr p,s) => .old (e (.inl (p,s))).1
  | .inr x => .old (e (.inr x)).1

theorem labelOf_endOf (ms : Missing L D) : labelOf O e (endOf O e ms) = .old ms.1 := by
  obtain ⟨u,rfl⟩ := e.surjective ms
  rcases u with ⟨p,s⟩ | x
  · rw [endOf_pair]
    rfl
  · rw [endOf_single]
    rfl

/-- An end as an end of an ordinary loop or as a missing incidence. -/
def ofEnd : Ends (O ⊕ Pair) Single → (O × Bool) ⊕ Missing L D
  | .inl (.inl o,s) => .inl (o,s)
  | .inl (.inr p,s) => .inr (e (.inl (p,s)))
  | .inr x => .inr (e (.inr x))

theorem ofEnd_endOf (ms : Missing L D) : ofEnd O e (endOf O e ms) = .inr ms := by
  obtain ⟨u,rfl⟩ := e.surjective ms
  rcases u with ⟨p,s⟩ | x
  · rw [endOf_pair]
    rfl
  · rw [endOf_single]
    rfl

theorem endOf_injective : Function.Injective (endOf O e) := by
  intro a b h
  have h' := congrArg (ofEnd O e) h
  rw [ofEnd_endOf,ofEnd_endOf] at h'
  exact Sum.inr.inj h'

/-- The ends at `u` are the ends of the ordinary loops and the missing
incidences. -/
def endsEquiv : (O × Bool) ⊕ Missing L D ≃ Ends (O ⊕ Pair) Single where
  toFun := Sum.elim (fun ob : O × Bool => .inl (.inl ob.1,ob.2)) (endOf O e)
  invFun := ofEnd O e
  left_inv := by
    rintro (⟨o,s⟩ | ms)
    · rfl
    · exact ofEnd_endOf O e ms
  right_inv := by
    rintro (⟨o | p,s⟩ | x)
    · rfl
    · exact endOf_pair O e p s
    · exact endOf_single O e x

variable [Fintype V] [Fintype O] [Fintype Pair] [Fintype Single]

/-- Counting a class of ends: the two ends of the ordinary loops and the
missing incidences. -/
theorem card_ends_filter (q : Ends (O ⊕ Pair) Single → Prop) {d : DecidablePred q} :
    (univ.filter q).card =
      (univ.filter fun o : O => q (.inl (.inl o,false))).card +
      (univ.filter fun o : O => q (.inl (.inl o,true))).card +
      (univ.filter fun ms : Missing L D => q (endOf O e ms)).card := by
  have whole : (univ.filter q).card =
      (univ.filter fun ob : O × Bool => q (endsEquiv O e (.inl ob))).card +
      (univ.filter fun ms : Missing L D => q (endsEquiv O e (.inr ms))).card :=
    card_filter_equiv_sum (endsEquiv O e) q
  have marks : (univ.filter fun ob : O × Bool => q (endsEquiv O e (.inl ob))).card =
      (univ.filter fun o : O => q (endsEquiv O e (.inl (o,false)))).card +
      (univ.filter fun o : O => q (endsEquiv O e (.inl (o,true)))).card :=
    card_filter_prod_bool _
  rw [whole,marks]
  rfl

include e in
/-- The degree of `u` in `Q`. -/
theorem card_ends :
    Fintype.card (Ends (O ⊕ Pair) Single) = 2 * Fintype.card O + L.deficiency D := by
  rw [← Fintype.card_congr (endsEquiv O e),Fintype.card_sum,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_sigma]
  unfold Multigraph.deficiency
  rw [sum_congr rfl fun v _ => Fintype.card_fin _,Nat.mul_comm]

/-- Counting a class of ends that carries only old labels. -/
theorem card_filter_old (P : Ends (O ⊕ Pair) Single → Prop) (Q : Missing L D → Prop)
    (ordinary : ∀ o s, ¬ P (.inl (.inl o,s))) (old : ∀ ms, P (endOf O e ms) ↔ Q ms)
    {d : DecidablePred P} {d' : DecidablePred Q} :
    (univ.filter P).card = (univ.filter Q).card := by
  have eq : univ.filter P = (univ.filter Q).map ⟨endOf O e,endOf_injective O e⟩ := by
    ext i
    rw [mem_filter,mem_map]
    constructor
    · rintro ⟨_,hP⟩
      rcases i with ⟨o | p,s⟩ | x
      · exact (ordinary o s hP).elim
      · refine ⟨e (.inl (p,s)),mem_filter.mpr ⟨mem_univ _,(old _).mp ?_⟩,endOf_pair O e p s⟩
        rw [endOf_pair]
        exact hP
      · refine ⟨e (.inr x),mem_filter.mpr ⟨mem_univ _,(old _).mp ?_⟩,endOf_single O e x⟩
        rw [endOf_single]
        exact hP
    · rintro ⟨ms,hms,eq⟩
      have same : endOf O e ms = i := eq
      rw [← same]
      exact ⟨mem_univ _,(old ms).mpr (mem_filter.mp hms).2⟩
  rw [eq,card_map]

variable {m : ℕ}

/-- The properties of the split of the vertex `u` into `m+1` new vertices:
every class of ends and every class of loops is divided within any integer
bounds that hold on average, and no loop keeps both ends at one vertex. -/
structure Split (f : Ends (O ⊕ Pair) Single → Fin (m+1)) : Prop where
  classes : ∀ A, Tracked (labelOf O e) (groupOf L D) A → ∀ a b : ℕ, a * (m+1) ≤ A.card →
    A.card ≤ b * (m+1) →
    ∀ x, a ≤ (A.filter fun i => f i = x).card ∧ (A.filter fun i => f i = x).card ≤ b
  loops : ∀ Λ, TrackedLoops (Sum.isLeft : O ⊕ Pair → Bool) Λ → ∀ a b : ℕ,
    a * (m+1).choose 2 ≤ Λ.card → Λ.card ≤ b * (m+1).choose 2 →
    ∀ x y, x ≠ y → a ≤ (btw f Λ x y).card ∧ (btw f Λ x y).card ≤ b
  noLoop : ∀ ℓ, f (.inl (ℓ,false)) ≠ f (.inl (ℓ,true))

/-- The split exists. -/
theorem exists_split (hm : 1 ≤ m) :
    ∃ f : Ends (O ⊕ Pair) Single → Fin (m+1), Split O e f := by
  obtain ⟨f,h1,h2,h3⟩ := balanced_split (Sum.isLeft : O ⊕ Pair → Bool) (labelOf O e)
    (groupOf L D) hm
  exact ⟨f,h1,h2,h3⟩

variable {W : Type} (f : Ends (O ⊕ Pair) Single → Fin (m+1)) (σ : Fin (m+1) ≃ W)

/-- The new vertex that receives a missing incidence. -/
def splitAtt (ms : Missing L D) : W := σ (f (endOf O e ms))

/-- The two new vertices joined by an ordinary edge. -/
def splitOrd (o : O) : W × W := (σ (f (.inl (.inl o,false))),σ (f (.inl (.inl o,true))))

variable {O} {e} {f}

omit [Fintype V] [Fintype O] [Fintype Pair] [Fintype Single] in
theorem splitAtt_eq (ms : Missing L D) (w : W) :
    splitAtt O e f σ ms = w ↔ f (endOf O e ms) = σ.symm w := by
  unfold splitAtt
  exact σ.eq_symm_apply.symm

omit [Fintype E] [Fintype V] [Fintype O] [Fintype Pair] [Fintype Single] in
theorem splitOrd_fst (o : O) (w : W) :
    (splitOrd O f σ o).1 = w ↔ f (.inl (.inl o,false)) = σ.symm w := by
  unfold splitOrd
  exact σ.eq_symm_apply.symm

omit [Fintype E] [Fintype V] [Fintype O] [Fintype Pair] [Fintype Single] in
theorem splitOrd_snd (o : O) (w : W) :
    (splitOrd O f σ o).2 = w ↔ f (.inl (.inl o,true)) = σ.symm w := by
  unfold splitOrd
  exact σ.eq_symm_apply.symm

omit [Fintype E] [Fintype V] [Fintype O] [Fintype Pair] [Fintype Single] in
theorem splitOrd_eq (o : O) (w w' : W) :
    splitOrd O f σ o = (w,w') ↔
      f (.inl (.inl o,false)) = σ.symm w ∧ f (.inl (.inl o,true)) = σ.symm w' := by
  rw [Prod.ext_iff]
  exact and_congr (splitOrd_fst σ o w) (splitOrd_snd σ o w')

omit [Fintype V] [Fintype O] [Fintype Pair] [Fintype Single] in
theorem label_ne (v : V) (o : O) (s : Bool) :
    labelOf O e (.inl (.inl o,s)) ≠ .old v := by
  intro h
  have h' : (EndLabel.ordinary : EndLabel V) = .old v := h
  cases h'

namespace Split

/-- The two ends of an ordinary edge are distinct new vertices. -/
theorem distinct (h : Split O e f) (o : O) :
    (splitOrd O f σ o).1 ≠ (splitOrd O f σ o).2 :=
  fun eq => h.noLoop (.inl o) (σ.injective eq)

/-- The two incidences of a pair go to distinct new vertices. -/
theorem apart (h : Split O e f) (p : Pair) :
    splitAtt O e f σ (e (.inl (p,false))) ≠ splitAtt O e f σ (e (.inl (p,true))) := by
  unfold splitAtt
  rw [endOf_pair,endOf_pair]
  exact fun eq => h.noLoop (.inr p) (σ.injective eq)

/-- Every new vertex receives `Δ` ends. -/
theorem card_at (h : Split O e f)
    (total : 2 * Fintype.card O + L.deficiency D = (m+1) * D) (x : Fin (m+1)) :
    (univ.filter fun i : Ends (O ⊕ Pair) Single => f i = x).card = D := by
  have size : (univ : Finset (Ends (O ⊕ Pair) Single)).card = D * (m+1) := by
    rw [card_univ,card_ends O e,total,Nat.mul_comm]
  have window := h.classes univ Tracked.all D D size.ge size.le x
  omega

/-- The degree of a new vertex. -/
theorem degree (h : Split O e f)
    (total : 2 * Fintype.card O + L.deficiency D = (m+1) * D) (w : W) :
    (univ.filter fun o : O => (splitOrd O f σ o).1 = w).card +
      (univ.filter fun o : O => (splitOrd O f σ o).2 = w).card +
      (univ.filter fun ms : Missing L D => splitAtt O e f σ ms = w).card = D := by
  have count := h.card_at total (σ.symm w)
  rw [card_ends_filter O e] at count
  have e1 : (univ.filter fun o : O => (splitOrd O f σ o).1 = w).card =
      (univ.filter fun o : O => f (.inl (.inl o,false)) = σ.symm w).card :=
    congrArg card (filter_congr fun o _ => splitOrd_fst σ o w)
  have e2 : (univ.filter fun o : O => (splitOrd O f σ o).2 = w).card =
      (univ.filter fun o : O => f (.inl (.inl o,true)) = σ.symm w).card :=
    congrArg card (filter_congr fun o _ => splitOrd_snd σ o w)
  have e3 : (univ.filter fun ms : Missing L D => splitAtt O e f σ ms = w).card =
      (univ.filter fun ms : Missing L D => f (endOf O e ms) = σ.symm w).card :=
    congrArg card (filter_congr fun ms _ => splitAtt_eq σ ms w)
  rw [e1,e2,e3]
  exact count

/-- The missing incidences of one old vertex at a new vertex, within any
bounds valid on average. -/
theorem label_window (h : Split O e f) (v : V) (x : Fin (m+1)) (a b : ℕ)
    (low : a * (m+1) ≤ D - L.degree v) (hi : D - L.degree v ≤ b * (m+1)) :
    a ≤ (univ.filter fun ms : Missing L D => ms.1 = v ∧ f (endOf O e ms) = x).card ∧
      (univ.filter fun ms : Missing L D => ms.1 = v ∧ f (endOf O e ms) = x).card ≤ b := by
  have size : (univ.filter fun i : Ends (O ⊕ Pair) Single =>
      labelOf O e i = .old v).card = D - L.degree v := by
    rw [← card_missing_at L D v]
    exact card_filter_old O e (fun i => labelOf O e i = .old v) (fun ms => ms.1 = v)
      (fun o s => label_ne v o s) (fun ms => by
        rw [labelOf_endOf]
        exact ⟨fun eq => EndLabel.old.inj eq,fun eq => by rw [eq]⟩)
  have here : ((univ.filter fun i : Ends (O ⊕ Pair) Single =>
      labelOf O e i = .old v).filter fun i => f i = x).card =
      (univ.filter fun ms : Missing L D => ms.1 = v ∧ f (endOf O e ms) = x).card := by
    rw [filter_filter]
    exact card_filter_old O e (fun i => labelOf O e i = .old v ∧ f i = x)
      (fun ms => ms.1 = v ∧ f (endOf O e ms) = x)
      (fun o s both => label_ne v o s both.1) (fun ms => by
        rw [labelOf_endOf]
        exact ⟨fun both => ⟨EndLabel.old.inj both.1,both.2⟩,
          fun both => ⟨by rw [both.1],both.2⟩⟩)
  have window := h.classes _ (Tracked.label (.old v)) a b (by
    rw [size]
    exact low) (by
    rw [size]
    exact hi) x
  rw [here] at window
  exact window

/-- The missing incidences of a group of old vertices at a new vertex,
within any bounds valid on average. -/
theorem group_window (h : Split O e f) (g : EndGroup) (B : Finset V)
    (ordinary : g ≠ .ordinary) (hg : ∀ v, groupOf L D (.old v) = g ↔ v ∈ B)
    (x : Fin (m+1)) (a b : ℕ) (low : a * (m+1) ≤ ∑ v ∈ B, (D - L.degree v))
    (hi : ∑ v ∈ B, (D - L.degree v) ≤ b * (m+1)) :
    a ≤ (univ.filter fun ms : Missing L D => ms.1 ∈ B ∧ f (endOf O e ms) = x).card ∧
      (univ.filter fun ms : Missing L D => ms.1 ∈ B ∧ f (endOf O e ms) = x).card ≤ b := by
  have size : (univ.filter fun i : Ends (O ⊕ Pair) Single =>
      groupOf L D (labelOf O e i) = g).card = ∑ v ∈ B, (D - L.degree v) := by
    rw [← card_missing_in L D B]
    exact card_filter_old O e (fun i => groupOf L D (labelOf O e i) = g) (fun ms => ms.1 ∈ B)
      (fun o s eq => ordinary eq.symm) (fun ms => by
        rw [labelOf_endOf]
        exact hg ms.1)
  have here : ((univ.filter fun i : Ends (O ⊕ Pair) Single =>
      groupOf L D (labelOf O e i) = g).filter fun i => f i = x).card =
      (univ.filter fun ms : Missing L D => ms.1 ∈ B ∧ f (endOf O e ms) = x).card := by
    rw [filter_filter]
    exact card_filter_old O e (fun i => groupOf L D (labelOf O e i) = g ∧ f i = x)
      (fun ms => ms.1 ∈ B ∧ f (endOf O e ms) = x)
      (fun o s both => ordinary both.1.symm) (fun ms => by
        rw [labelOf_endOf]
        exact ⟨fun both => ⟨(hg ms.1).mp both.1,both.2⟩,
          fun both => ⟨(hg ms.1).mpr both.1,both.2⟩⟩)
  have window := h.classes _ (Tracked.group g) a b (by
    rw [size]
    exact low) (by
    rw [size]
    exact hi) x
  rw [here] at window
  exact window

/-- At most one edge joins a new vertex to `z`. -/
theorem single_le (h : Split O e f) (few : Fintype.card Single ≤ m+1) (x : Fin (m+1)) :
    (univ.filter fun s : Single => f (.inr s) = x).card ≤ 1 := by
  have size : (univ.filter fun i : Ends (O ⊕ Pair) Single => i.isRight = true).card =
      Fintype.card Single := card_filter_isRight
  have here : ((univ.filter fun i : Ends (O ⊕ Pair) Single => i.isRight = true).filter
      fun i => f i = x).card = (univ.filter fun s : Single => f (.inr s) = x).card := by
    rw [filter_filter]
    exact card_filter_inr (fun i : Ends (O ⊕ Pair) Single => i.isRight = true ∧ f i = x)
      (fun s : Single => f (.inr s) = x) (fun a both => Bool.false_ne_true both.1)
      (fun s => ⟨fun both => both.2,fun eq => ⟨rfl,eq⟩⟩)
  have window := h.classes _ Tracked.single 0 1 (by
    rw [Nat.zero_mul]
    exact Nat.zero_le _) (by
    rw [size,Nat.one_mul]
    exact few) x
  rw [here] at window
  exact window.2

/-- The ordinary edges between two new vertices. -/
theorem ordinary_le (h : Split O e f) {r : ℕ}
    (ordCap : Fintype.card O ≤ r * (m+1).choose 2) (x y : Fin (m+1)) (ne : x ≠ y) :
    (univ.filter fun o : O =>
      (f (.inl (.inl o,false)) = x ∧ f (.inl (.inl o,true)) = y) ∨
      (f (.inl (.inl o,false)) = y ∧ f (.inl (.inl o,true)) = x)).card ≤ r := by
  have size : (univ.filter fun ℓ : O ⊕ Pair => ℓ.isLeft = true).card = Fintype.card O :=
    card_filter_isLeft
  have here : (btw f (univ.filter fun ℓ : O ⊕ Pair => ℓ.isLeft = true) x y).card =
      (univ.filter fun o : O =>
        (f (.inl (.inl o,false)) = x ∧ f (.inl (.inl o,true)) = y) ∨
        (f (.inl (.inl o,false)) = y ∧ f (.inl (.inl o,true)) = x)).card := by
    unfold btw
    rw [filter_filter]
    exact card_filter_inl (fun ℓ : O ⊕ Pair => ℓ.isLeft = true ∧
        ((f (.inl (ℓ,false)) = x ∧ f (.inl (ℓ,true)) = y) ∨
          (f (.inl (ℓ,false)) = y ∧ f (.inl (ℓ,true)) = x)))
      (fun o : O => (f (.inl (.inl o,false)) = x ∧ f (.inl (.inl o,true)) = y) ∨
        (f (.inl (.inl o,false)) = y ∧ f (.inl (.inl o,true)) = x))
      (fun b both => Bool.false_ne_true both.1) (fun a => ⟨fun both => both.2,fun c => ⟨rfl,c⟩⟩)
  have window := h.loops _ (TrackedLoops.kind true) 0 r (by
    rw [Nat.zero_mul]
    exact Nat.zero_le _) (by
    rw [size]
    exact ordCap) x y ne
  rw [here] at window
  exact window.2

/-- Between an old vertex and a new vertex there are at most `r` copies. -/
theorem oldNew (h : Split O e f) {r : ℕ} (allCap : D ≤ r * (m+1)) (v : V) (w : W) :
    (univ.filter fun ms : Missing L D => ms.1 = v ∧ splitAtt O e f σ ms = w).card ≤ r := by
  have eq : (univ.filter fun ms : Missing L D => ms.1 = v ∧ splitAtt O e f σ ms = w).card =
      (univ.filter fun ms : Missing L D => ms.1 = v ∧ f (endOf O e ms) = σ.symm w).card :=
    congrArg card (filter_congr fun ms _ => and_congr Iff.rfl (splitAtt_eq σ ms w))
  rw [eq]
  exact (h.label_window v (σ.symm w) 0 r (by
    rw [Nat.zero_mul]
    exact Nat.zero_le _) ((Nat.sub_le _ _).trans allCap)).2

/-- The missing incidences of one old vertex at a new vertex round the
average. -/
theorem labels (h : Split O e f) (v : V) (w : W) :
    Rounds (((D - L.degree v : ℕ) : ℝ) / ((m+1 : ℕ) : ℝ))
      (univ.filter fun ms : Missing L D => ms.1 = v ∧ splitAtt O e f σ ms = w).card := by
  have eq : (univ.filter fun ms : Missing L D => ms.1 = v ∧ splitAtt O e f σ ms = w).card =
      (univ.filter fun ms : Missing L D => ms.1 = v ∧ f (endOf O e ms) = σ.symm w).card :=
    congrArg card (filter_congr fun ms _ => and_congr Iff.rfl (splitAtt_eq σ ms w))
  rw [eq]
  exact rounds_of_window (Nat.succ_pos m) fun a b low hi =>
    h.label_window v (σ.symm w) a b low hi

/-- The missing incidences of a group of old vertices at a new vertex round
the average. -/
theorem group_rounds (h : Split O e f) (g : EndGroup) (B : Finset V)
    (ordinary : g ≠ .ordinary) (hg : ∀ v, groupOf L D (.old v) = g ↔ v ∈ B) (w : W) :
    Rounds (((∑ v ∈ B, (D - L.degree v) : ℕ) : ℝ) / ((m+1 : ℕ) : ℝ))
      (univ.filter fun ms : Missing L D => ms.1 ∈ B ∧ splitAtt O e f σ ms = w).card := by
  have eq : (univ.filter fun ms : Missing L D => ms.1 ∈ B ∧ splitAtt O e f σ ms = w).card =
      (univ.filter fun ms : Missing L D => ms.1 ∈ B ∧ f (endOf O e ms) = σ.symm w).card :=
    congrArg card (filter_congr fun ms _ => and_congr Iff.rfl (splitAtt_eq σ ms w))
  rw [eq]
  exact rounds_of_window (Nat.succ_pos m) fun a b low hi =>
    h.group_window g B ordinary hg (σ.symm w) a b low hi

/-- At most one single missing incidence goes to a new vertex. -/
theorem single (h : Split O e f) (few : Fintype.card Single ≤ m+1) (w : W) :
    (univ.filter fun x : Single => splitAtt O e f σ (e (.inr x)) = w).card ≤ 1 := by
  have eq : (univ.filter fun x : Single => splitAtt O e f σ (e (.inr x)) = w).card =
      (univ.filter fun x : Single => f (.inr x) = σ.symm w).card :=
    congrArg card (filter_congr fun x _ => by
      rw [splitAtt_eq,endOf_single])
  rw [eq]
  exact h.single_le few (σ.symm w)

/-- Between two new vertices there are at most `r` ordinary edges. -/
theorem newNew (h : Split O e f) {r : ℕ} (ordCap : Fintype.card O ≤ r * (m+1).choose 2)
    (w w' : W) :
    (univ.filter fun o : O =>
      splitOrd O f σ o = (w,w') ∨ splitOrd O f σ o = (w',w)).card ≤ r := by
  by_cases same : w = w'
  · have none : (univ.filter fun o : O =>
        splitOrd O f σ o = (w,w') ∨ splitOrd O f σ o = (w',w)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro o ho
      rcases (mem_filter.mp ho).2 with eq | eq
      · exact h.distinct σ o
          ((congrArg Prod.fst eq).trans (same.trans (congrArg Prod.snd eq).symm))
      · exact h.distinct σ o
          ((congrArg Prod.fst eq).trans (same.symm.trans (congrArg Prod.snd eq).symm))
    rw [none,card_empty]
    exact Nat.zero_le _
  · have ne : σ.symm w ≠ σ.symm w' := fun eq => same (σ.symm.injective eq)
    have eq : (univ.filter fun o : O =>
        splitOrd O f σ o = (w,w') ∨ splitOrd O f σ o = (w',w)).card =
        (univ.filter fun o : O =>
          (f (.inl (.inl o,false)) = σ.symm w ∧ f (.inl (.inl o,true)) = σ.symm w') ∨
          (f (.inl (.inl o,false)) = σ.symm w' ∧ f (.inl (.inl o,true)) = σ.symm w)).card :=
      congrArg card (filter_congr fun o _ =>
        or_congr (splitOrd_eq σ o w w') (splitOrd_eq σ o w' w))
    rw [eq]
    exact h.ordinary_le ordCap (σ.symm w) (σ.symm w') ne

/-- The ends of an edge of `Q'[W]`. -/
theorem pairGraph_ends (h : Split O e f) (ℓ : O ⊕ Pair) :
    (pairGraph L D (splitAtt O e f σ) (splitOrd O f σ) (h.distinct σ) e (h.apart σ)).ends ℓ =
      (σ (f (.inl (ℓ,false))),σ (f (.inl (ℓ,true)))) := by
  rcases ℓ with o | p
  · rfl
  · change (splitAtt O e f σ (e (.inl (p,false))),splitAtt O e f σ (e (.inl (p,true)))) = _
    unfold splitAtt
    rw [endOf_pair,endOf_pair]

/-- The multiplicities of `Q'[W]` are the numbers of loops opened between
two new vertices. -/
theorem pairGraph_multiplicity (h : Split O e f) (w w' : W) :
    (pairGraph L D (splitAtt O e f σ) (splitOrd O f σ) (h.distinct σ) e
      (h.apart σ)).multiplicity w w' = (btw f univ (σ.symm w) (σ.symm w')).card := by
  unfold Multigraph.multiplicity Multigraph.parallelEdges btw
  refine congrArg card (Finset.ext fun ℓ => ?_)
  rw [mem_filter,mem_filter]
  refine and_congr Iff.rfl ?_
  unfold Multigraph.Joins
  rw [h.pairGraph_ends σ ℓ,Prod.ext_iff,Prod.ext_iff]
  exact or_congr
    (and_congr σ.eq_symm_apply.symm σ.eq_symm_apply.symm)
    (and_congr σ.eq_symm_apply.symm σ.eq_symm_apply.symm)

/-- The pair multiplicities of `Q'[W]` differ by at most one: they are all
at most `r`, or all at least `r`. -/
theorem balanced (h : Split O e f) (hm : 1 ≤ m) (r : ℕ) :
    (pairGraph L D (splitAtt O e f σ) (splitOrd O f σ) (h.distinct σ) e
      (h.apart σ)).MultiplicityLE r ∨
    ∀ x y, x ≠ y → r ≤ (pairGraph L D (splitAtt O e f σ) (splitOrd O f σ) (h.distinct σ) e
      (h.apart σ)).multiplicity x y := by
  obtain ⟨a,ha⟩ : ∃ a, a = Fintype.card (O ⊕ Pair) / (m+1).choose 2 := ⟨_,rfl⟩
  have pos : 0 < (m+1).choose 2 := Nat.choose_pos (by omega)
  have low : a * (m+1).choose 2 ≤ (univ : Finset (O ⊕ Pair)).card := by
    rw [ha,card_univ]
    exact Nat.div_mul_le_self _ _
  have hi : (univ : Finset (O ⊕ Pair)).card ≤ (a+1) * (m+1).choose 2 := by
    rw [ha,card_univ,Nat.mul_comm]
    exact (Nat.lt_mul_div_succ _ pos).le
  have window := h.loops univ TrackedLoops.all a (a+1) low hi
  by_cases small : a + 1 ≤ r
  · left
    intro w w'
    rw [h.pairGraph_multiplicity σ]
    by_cases same : w = w'
    · have none : btw f univ (σ.symm w) (σ.symm w') = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro ℓ hℓ
        rw [same] at hℓ
        rcases (mem_btw.mp hℓ).2 with ⟨c,d⟩ | ⟨c,d⟩
        · exact h.noLoop ℓ (c.trans d.symm)
        · exact h.noLoop ℓ (c.trans d.symm)
      rw [none,card_empty]
      exact Nat.zero_le _
    · exact (window _ _ (fun eq => same (σ.symm.injective eq))).2.trans small
  · right
    intro w w' ne
    rw [h.pairGraph_multiplicity σ]
    exact (by omega : r ≤ a).trans (window _ _ (fun eq => ne (σ.symm.injective eq))).1

end Split

end Ends

end Overfull.V64
