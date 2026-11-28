import Overfull.BipartiteWeights
import Overfull.OrdinaryWeights
import Overfull.WeightConstants
import Overfull.Walks

/-! From palette row and column omissions to fractional triangle weights. -/

namespace Overfull.SparsePaletteWeights
open Finset
open BipartiteWeights (Edge star)

private theorem card_complement_add {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X) :
    ((Sᶜ.card : ℕ) : ℝ) + S.card = Fintype.card X := by
  exact_mod_cast (by rw [card_compl]; exact Nat.sub_add_cancel (card_le_univ S) :
    Sᶜ.card + S.card = Fintype.card X)

private theorem common_bounds {C : Type*} [Fintype C] [DecidableEq C] (P Q : Finset C) (t : ℝ)
    (hp : (Pᶜ.card : ℝ) ≤ t) (hq : (Qᶜ.card : ℝ) ≤ t) :
    (Fintype.card C : ℝ)-2*t ≤ ((P ∩ Q).card : ℝ) ∧
      ((P ∩ Q).card : ℝ) ≤ Fintype.card C ∧ (((P ∩ Q)ᶜ).card : ℝ) ≤ 2*t := by
  classical
  have comp : (P ∩ Q)ᶜ = Pᶜ ∪ Qᶜ := by ext c; simp
  have raw : ((((P ∩ Q)ᶜ).card : ℕ) : ℝ) ≤ (Pᶜ.card : ℝ) + Qᶜ.card := by
    rw [comp]
    exact_mod_cast card_union_le Pᶜ Qᶜ
  have sum := card_complement_add (P ∩ Q)
  exact ⟨by linarith, by exact_mod_cast card_le_univ (P ∩ Q), by linarith⟩

/-- At a vertex, the missing far-end colors inject into the vertices omitting
that color, since a simple crossing graph has at most one edge between any
given original endpoints. -/
private theorem missing_opposite {E X Y C : Type*} [Fintype E] [Fintype Y] [DecidableEq X]
    [DecidableEq C] (near : E → X) (far : E → Y) (P : X → Finset C) (Q : Y → Finset C)
    (simple : ∀ e f, near e = near f → far e = far f → e = f) (x : X) (c : C) (hc : c ∈ P x) :
    ((star near x).filter (fun e => c ∉ P (near e) ∩ Q (far e))).card ≤
      (univ.filter (fun y => c ∉ Q y)).card := by
  classical
  apply card_le_card_of_injOn far
  · intro e he
    have hx : near e = x := (mem_filter.mp (mem_filter.mp he).1).2
    exact mem_filter.mpr ⟨mem_univ _, fun h => (mem_filter.mp he).2 (mem_inter.mpr ⟨hx ▸ hc, h⟩)⟩
  · intro e he f hf h
    have ue : near e = x := (mem_filter.mp (mem_filter.mp he).1).2
    have uf : near f = x := (mem_filter.mp (mem_filter.mp hf).1).2
    exact simple e f (ue.trans uf.symm) h

private theorem incidence_bounds {E C : Type*} [Fintype C] [DecidableEq C]
    (S : Finset E) (row : Finset C) (legal : E → Finset C) (c : C) (t : ℝ)
    (size : row.card = S.card) (holes : (rowᶜ.card : ℝ) ≤ t)
    (missing : ((S.filter (fun e => c ∉ legal e)).card : ℝ) ≤ t) (ht : 0 ≤ t) :
    (Fintype.card C : ℝ)-2*t ≤ ((S.filter (fun e => c ∈ legal e)).card : ℝ) ∧
      ((S.filter (fun e => c ∉ legal e)).card : ℝ) ≤ 2*t := by
  have split : ((S.filter (fun e => c ∈ legal e)).card : ℝ) +
      ((S.filter (fun e => c ∉ legal e)).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) (fun e => c ∈ legal e)
  have total := card_complement_add row
  rw [size] at total
  exact ⟨by linarith, missing.trans (by linarith only [ht])⟩

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]

def edgesAt (adj : A → B → Prop) [DecidableRel adj] : A ⊕ B → Finset (Edge adj) :=
  Sum.elim (star (fun e : Edge adj => e.val.1)) (star (fun e : Edge adj => e.val.2))

def common (adj : A → B → Prop) (P : A ⊕ B → Finset C) (e : Edge adj) : Finset C :=
  P (.inl e.val.1) ∩ P (.inr e.val.2)

def degree (adj : A → B → Prop) [DecidableRel adj] : A ⊕ B → ℕ :=
  Sum.elim (fun a => (univ.filter (adj a)).card) (fun b => (univ.filter (fun a => adj a b)).card)

omit [Fintype C] [DecidableEq C] in
theorem card_edgesAt (adj : A → B → Prop) [DecidableRel adj] (v : A ⊕ B) :
    (edgesAt adj v).card = degree adj v := by
  classical
  cases v with
  | inl a =>
    apply card_bij (fun e _ => e.val.2)
    · intro e he
      exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp he).2 : e.val.1 = a) ▸ e.property⟩
    · intro e he f hf h
      exact Subtype.ext (Prod.ext (((mem_filter.mp he).2 : e.val.1 = a).trans
        ((mem_filter.mp hf).2 : f.val.1 = a).symm) h)
    · intro b hb
      exact ⟨⟨(a,b),(mem_filter.mp hb).2⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  | inr b =>
    apply card_bij (fun e _ => e.val.1)
    · intro e he
      exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp he).2 : e.val.2 = b) ▸ e.property⟩
    · intro e he f hf h
      exact Subtype.ext (Prod.ext h (((mem_filter.mp he).2 : e.val.2 = b).trans
        ((mem_filter.mp hf).2 : f.val.2 = b).symm))
    · intro a ha
      exact ⟨⟨(a,b),(mem_filter.mp ha).2⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

/-- The count used in the projection estimate follows purely from omissions
and the original equality between degree and palette size. -/
theorem incident (adj : A → B → Prop) [DecidableRel adj] (P : A ⊕ B → Finset C)
    (t : ℝ) (ht : 0 ≤ t) (sizes : ∀ v, (P v).card = degree adj v)
    (holes : ∀ v, ((P v)ᶜ.card : ℝ) ≤ t)
    (leftMissing : ∀ c : C, ((univ.filter (fun a : A => c ∉ P (.inl a))).card : ℝ) ≤ t)
    (rightMissing : ∀ c : C, ((univ.filter (fun b : B => c ∉ P (.inr b))).card : ℝ) ≤ t)
    (v : A ⊕ B) (c : C) (hv : c ∈ P v) :
    (Fintype.card C : ℝ)-2*t ≤ (((edgesAt adj v).filter (fun e => c ∈ common adj P e)).card : ℝ) ∧
      (((edgesAt adj v).filter (fun e => c ∉ common adj P e)).card : ℝ) ≤ 2*t := by
  apply incidence_bounds _ (P v) _ c t ((sizes v).trans (card_edgesAt adj v).symm) (holes v) _ ht
  cases v with
  | inl x =>
    apply le_trans _ (rightMissing c)
    exact_mod_cast missing_opposite (fun e : Edge adj => e.val.1) (fun e => e.val.2)
      (fun a => P (.inl a)) (fun b => P (.inr b))
      (fun _ _ h h' => Subtype.ext (Prod.ext h h')) x c hv
  | inr y =>
    apply le_trans _ (leftMissing c)
    have h := missing_opposite (fun e : Edge adj => e.val.2) (fun e => e.val.1)
      (fun b => P (.inr b)) (fun a => P (.inl a))
      (fun _ _ h h' => Subtype.ext (Prod.ext h' h)) y c hv
    have aligned : ((edgesAt adj (.inr y)).filter (fun e => c ∉ common adj P e)).card ≤
        (univ.filter (fun a : A => c ∉ P (.inl a))).card := by
      have eq : (edgesAt adj (.inr y)).filter (fun e => c ∉ common adj P e) =
          (star (fun e : Edge adj => e.val.2) y).filter
            (fun e => c ∉ P (.inr e.val.2) ∩ P (.inl e.val.1)) := by
        ext e
        simp [edgesAt, common, inter_comm]
      rw [eq]
      exact h
    exact_mod_cast aligned

/-- Coefficient of the residual amplitude in the walk transport bound. -/
noncomputable def transportConstant (A B : Type*) [Fintype A] [Fintype B] (j : ℕ) (N : ℝ) : ℝ :=
  (2 / (Fintype.card B : ℝ) + 1 / (Fintype.card A : ℝ)) *
    (((2*j+1 : ℝ)*((Fintype.card A : ℝ)*Fintype.card B)^j)/N)

/-- Fractional triangle decomposition of the augmented bipartite graph.
Triangles are indexed by an actual graph edge and a common palette color. -/
def BipartiteFractional (adj : A → B → Prop) [DecidableRel adj] (P : A ⊕ B → Finset C) : Prop :=
  ∃ w : Edge adj → C → ℝ,
    (∀ e, (∑ c, w e c) = 1 ∧ ∀ c ∉ common adj P e, w e c = 0) ∧
    (∀ v c, c ∈ P v → ∑ e ∈ edgesAt adj v, w e c = 1) ∧
    ∀ e c, c ∈ common adj P e → 0 ≤ w e c ∧ w e c ≤ 2/(Fintype.card C : ℝ)

/-- Finite bipartite version from row and column omissions on the graph. -/
theorem bipartite [Nonempty A] [Nonempty B] [Nonempty C]
    (adj : A → B → Prop) [DecidableRel adj] (P : A ⊕ B → Finset C) (j : ℕ) (t N : ℝ)
    (ht : 0 ≤ t) (hN : 0 < N) (many : ∀ a b, N ≤ ((PaletteTransport.walks adj j a b).card : ℝ))
    (sizes : ∀ v, (P v).card = degree adj v) (holes : ∀ v, ((P v)ᶜ.card : ℝ) ≤ t)
    (leftMissing : ∀ c : C, ((univ.filter (fun a : A => c ∉ P (.inl a))).card : ℝ) ≤ t)
    (rightMissing : ∀ c : C, ((univ.filter (fun b : B => c ∉ P (.inr b))).card : ℝ) ≤ t)
    (equal : ∀ c : C, (univ.filter (fun a : A => c ∈ P (.inl a))).card =
      (univ.filter (fun b : B => c ∈ P (.inr b))).card)
    (small : 2*t ≤ (Fintype.card C : ℝ)/4) (contract : 2*t*transportConstant A B j N ≤ 1/32) :
    BipartiteFractional adj P := by
  have hK : 0 ≤ transportConstant A B j N := by unfold transportConstant; positivity
  have hd : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  obtain ⟨pos, con, low, high⟩ := WeightConstants.margins hd (show 0 ≤ 2*t by positivity) hK small contract
  apply BipartiteWeights.fractional_weights adj P (Fintype.card C) (2*t) N j (by positivity) pos hN many equal
  · intro v
    have eq := (sizes v).trans (card_edgesAt adj v).symm
    exact ⟨eq, by exact_mod_cast eq.symm.le.trans (card_le_univ (P v))⟩
  · intro e
    exact common_bounds _ _ t (holes (.inl e.val.1)) (holes (.inr e.val.2))
  · exact incident adj P t ht sizes holes leftMissing rightMissing
  · exact con
  · exact low
  · exact high

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordinary version on genuine unordered graph edges. -/
def OrdinaryFractional (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Finset C) : Prop :=
  ∃ w : G.edgeSet → C → ℝ,
    (∀ e, (∑ c, w e c) = 1 ∧ ∀ c ∉ OrdinaryWeights.allowed G P e, w e c = 0) ∧
    (∀ v c, c ∈ P v → ∑ e ∈ OrdinaryWeights.star G v, w e c = 1) ∧
    ∀ e c, c ∈ OrdinaryWeights.allowed G P e → 0 ≤ w e c ∧ w e c ≤ 2/(Fintype.card C : ℝ)

/-- After duplicating the palettes on the bipartite double cover, equal color
counts on the two shores are automatic. The walk lower bound is imposed on
the original graph, including pairs with identical endpoints. -/
theorem ordinary [Nonempty V] [Nonempty C] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : V → Finset C) (j : ℕ) (t N : ℝ) (ht : 0 ≤ t) (hN : 0 < N)
    (many : ∀ u v, N ≤ ((G.finsetWalkLength (2*j+1) u v).card : ℝ))
    (sizes : ∀ v, (P v).card = G.degree v) (holes : ∀ v, ((P v)ᶜ.card : ℝ) ≤ t)
    (missing : ∀ c : C, ((univ.filter (fun v => c ∉ P v)).card : ℝ) ≤ t)
    (small : 2*t ≤ (Fintype.card C : ℝ)/4) (contract : 2*t*transportConstant V V j N ≤ 1/32) :
    OrdinaryFractional G P := by
  let Q : V ⊕ V → Finset C := Sum.elim P P
  have deg (v : V ⊕ V) : (Q v).card = degree G.Adj v := by
    cases v with
    | inl a =>
      have eq : G.neighborFinset a = univ.filter (G.Adj a) := by ext x; simp
      exact (sizes a).trans ((G.card_neighborFinset_eq_degree a).symm.trans (congrArg Finset.card eq))
    | inr b =>
      have eq : G.neighborFinset b = univ.filter (fun x => G.Adj x b) := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and]
        exact G.adj_comm _ _
      exact (sizes b).trans ((G.card_neighborFinset_eq_degree b).symm.trans (congrArg Finset.card eq))
  obtain ⟨w, rows, columns, bounds⟩ := bipartite G.Adj Q j t N ht hN
    (fun u v => by rw [OrdinaryWeights.lifted_walk_count]; exact many u v)
    deg (fun v => by cases v with | inl v => exact holes v | inr v => exact holes v)
    missing missing (fun _ => rfl) small contract
  exact ⟨OrdinaryWeights.descend G w, OrdinaryWeights.fractional_weights G P 0 (2/(Fintype.card C : ℝ)) w
    (fun e => (rows e).1) (fun e => (rows e).2)
    (fun v => columns (.inl v)) (fun v => columns (.inr v)) bounds⟩

universe u₁ u₂ u₃

/-- Uniform tolerance selected before the graph, its order, or its palettes.
The bipartite walk hypotheses use mathlib's walks in the input graph. -/
theorem uniform_bipartite (j : ℕ) {s σ β : ℝ} (hs : 0 < s) (hσ : 0 < σ) (hβ : 0 < β) :
    ∃ η : ℝ, 0 < η ∧
    ∀ (L : Type u₁) (R : Type u₂) (Color : Type u₃)
      [Fintype L] [Fintype R] [Fintype Color] [DecidableEq L] [DecidableEq R] [DecidableEq Color]
      [Nonempty L] [Nonempty R] [Nonempty Color]
      (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj] (P : L ⊕ R → Finset Color) (m : ℝ),
      0 < m → s*m ≤ Fintype.card Color →
      (σ*m ≤ Fintype.card L ∧ (Fintype.card L : ℝ) ≤ m) →
      (σ*m ≤ Fintype.card R ∧ (Fintype.card R : ℝ) ≤ m) →
      (∀ x y : L, ¬G.Adj (.inl x) (.inl y)) → (∀ x y : R, ¬G.Adj (.inr x) (.inr y)) →
      (∀ a b, β*m^(2*j) ≤ ((G.finsetWalkLength (2*j+1) (.inl a) (.inr b)).card : ℝ)) →
      (∀ v, (P v).card = degree (fun a b => G.Adj (.inl a) (.inr b)) v) →
      (∀ v, ((P v)ᶜ.card : ℝ) ≤ η*m) →
      (∀ c : Color, ((univ.filter (fun a : L => c ∉ P (.inl a))).card : ℝ) ≤ η*m) →
      (∀ c : Color, ((univ.filter (fun b : R => c ∉ P (.inr b))).card : ℝ) ≤ η*m) →
      (∀ c : Color, (univ.filter (fun a : L => c ∈ P (.inl a))).card =
        (univ.filter (fun b : R => c ∈ P (.inr b))).card) →
      BipartiteFractional (fun a b => G.Adj (.inl a) (.inr b)) P := by
  obtain ⟨η, pos, uniform⟩ := WeightConstants.uniform_tolerance j hs hσ hβ
  refine ⟨η,pos,?_⟩
  intro L R Color _ _ _ _ _ _ _ _ _ G _ P m hm hd hL hR independentL independentR many sizes holes lackL lackR equal
  have limits := uniform m (Fintype.card Color) (Fintype.card L) (Fintype.card R) hm hd hL hR
  exact bipartite _ P j (η*m) (β*m^(2*j)) (by positivity) (by positivity)
    (fun a b => by rw [← PaletteTransport.native_walk_count G independentL independentR]; exact many a b)
    sizes holes lackL lackR equal limits.1 limits.2

/-- Uniform ordinary version. Here the order itself is the walk scale, and
the only degree-scale requirement is the lower bound for the palette universe.
No parity assumption is needed to obtain fractional weights. -/
theorem uniform_ordinary (j : ℕ) {s β : ℝ} (hs : 0 < s) (hβ : 0 < β) :
    ∃ η : ℝ, 0 < η ∧
    ∀ (X : Type u₁) (Color : Type u₂) [Fintype X] [Fintype Color] [DecidableEq X]
      [DecidableEq Color] [Nonempty X] [Nonempty Color]
      (G : SimpleGraph X) [DecidableRel G.Adj] (P : X → Finset Color),
      let m : ℝ := Fintype.card X
      s*m ≤ Fintype.card Color →
      (∀ x y, β*m^(2*j) ≤ ((G.finsetWalkLength (2*j+1) x y).card : ℝ)) →
      (∀ x, (P x).card = G.degree x) → (∀ x, ((P x)ᶜ.card : ℝ) ≤ η*m) →
      (∀ c : Color, ((univ.filter (fun x : X => c ∉ P x)).card : ℝ) ≤ η*m) →
      OrdinaryFractional G P := by
  obtain ⟨η, pos, uniform⟩ := WeightConstants.uniform_tolerance j hs (show (0:ℝ) < 1 by norm_num) hβ
  refine ⟨η,pos,?_⟩
  intro X Color _ _ _ _ _ _ G _ P m hd many sizes holes missing
  have hm : 0 < m := by dsimp [m]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X)
  have bound : 1*m ≤ m ∧ m ≤ m := by simp
  have limits := uniform m (Fintype.card Color) m m hm hd bound bound
  exact ordinary G P j (η*m) (β*m^(2*j)) (by positivity) (by positivity)
    many sizes holes missing limits.1 limits.2

private theorem degree_from_odd_walks {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) [DecidableRel G.Adj] {m j : ℕ} (hm : 0 < m) (hj : 1 ≤ j)
    (maxdeg : ∀ v, G.degree v ≤ m) (β : ℝ)
    (many : ∀ u, ∃ v, β*(m : ℝ)^(2*j) ≤ ((G.finsetWalkLength (2*j+1) u v).card : ℝ)) (u : X) :
    β*m ≤ G.degree u := by
  let k := 2*j-1
  have p : k+1 = 2*j := by dsimp [k]; omega
  have q : k+2 = 2*j+1 := by omega
  apply Overfull.degree_ge_of_many_walks G m hm maxdeg k β _ u
  simpa only [p,q] using many

private theorem reversed_count {X : Type*} [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) [DecidableRel G.Adj] (n : ℕ) (u v : X) :
    (G.finsetWalkLength n u v).card = (G.finsetWalkLength n v u).card := by
  rw [← G.card_set_walk_length_eq, ← G.card_set_walk_length_eq]
  apply Fintype.card_congr
  exact {
    toFun := fun p => ⟨p.val.reverse, p.val.length_reverse.trans p.property⟩
    invFun := fun p => ⟨p.val.reverse, p.val.length_reverse.trans p.property⟩
    left_inv := fun p => Subtype.ext p.val.reverse_reverse
    right_inv := fun p => Subtype.ext p.val.reverse_reverse }

omit [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem degree_native (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj]
    (ha : ∀ x y : A, ¬G.Adj (.inl x) (.inl y)) (hb : ∀ x y : B, ¬G.Adj (.inr x) (.inr y))
    (v : A ⊕ B) : G.degree v = degree (fun a b => G.Adj (.inl a) (.inr b)) v := by
  have neighbors : G.neighborFinset v = univ.filter (G.Adj v) := by ext; simp
  rw [← G.card_neighborFinset_eq_degree, neighbors, card_filter, Fintype.sum_sum_type]
  cases v with
  | inl a => simp only [ha, ite_false, sum_const_zero, zero_add, degree, Sum.elim_inl, card_filter]
  | inr b =>
    simp only [hb, ite_false, sum_const_zero, add_zero, degree, Sum.elim_inr, card_filter]
    apply sum_congr rfl
    intro a _
    by_cases h : G.Adj (.inl a) (.inr b)
    · simp [h,h.symm]
    · have hh : ¬G.Adj (.inr b) (.inl a) := fun h' => h h'.symm
      simp [h,hh]

/-- The ordinary fractional step with only the walk and omission parameters.
A first-edge count supplies the required lower bound on the number of colors. -/
theorem ordinary_of_walks (j : ℕ) (hj : 1 ≤ j) {β : ℝ} (hβ : 0 < β) :
    ∃ η : ℝ, 0 < η ∧
    ∀ (X : Type u₁) (Color : Type u₂) [Fintype X] [Fintype Color] [DecidableEq X]
      [DecidableEq Color] [Nonempty X] [Nonempty Color]
      (G : SimpleGraph X) [DecidableRel G.Adj] (P : X → Finset Color),
      let m : ℝ := Fintype.card X
      (∀ x y, β*m^(2*j) ≤ ((G.finsetWalkLength (2*j+1) x y).card : ℝ)) →
      (∀ x, (P x).card = G.degree x) → (∀ x, ((P x)ᶜ.card : ℝ) ≤ η*m) →
      (∀ c : Color, ((univ.filter (fun x : X => c ∉ P x)).card : ℝ) ≤ η*m) →
      OrdinaryFractional G P := by
  obtain ⟨η,pos,use⟩ := uniform_ordinary.{u₁,u₂} j hβ hβ
  refine ⟨η,pos,?_⟩
  intro X Color _ _ _ _ _ _ G _ P m many sizes holes missing
  have maxdeg (x : X) : G.degree x ≤ Fintype.card X := by
    rw [← G.card_neighborFinset_eq_degree]; exact card_le_univ _
  let u : X := Classical.choice inferInstance
  have lower := degree_from_odd_walks G Fintype.card_pos hj maxdeg β
    (fun x => ⟨x,many x x⟩) u
  have large : β*m ≤ Fintype.card Color :=
    lower.trans (by rw [← sizes u]; exact_mod_cast card_le_univ (P u))
  exact use X Color G P large many sizes holes missing

/-- Bipartite fractional step with the order of the larger shore as the walk
scale. Lower bounds for the two shores and for the palette universe follow
from walk multiplicity, even for unequal shore sizes. -/
theorem bipartite_of_walks (j : ℕ) (hj : 1 ≤ j) {β : ℝ} (hβ : 0 < β) :
    ∃ η : ℝ, 0 < η ∧
    ∀ (L : Type u₁) (R : Type u₂) (Color : Type u₃)
      [Fintype L] [Fintype R] [Fintype Color] [DecidableEq L] [DecidableEq R] [DecidableEq Color]
      [Nonempty L] [Nonempty R] [Nonempty Color]
      (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj] (P : L ⊕ R → Finset Color),
      let m : ℝ := max (Fintype.card L) (Fintype.card R)
      (∀ x y : L, ¬G.Adj (.inl x) (.inl y)) → (∀ x y : R, ¬G.Adj (.inr x) (.inr y)) →
      (∀ a b, β*m^(2*j) ≤ ((G.finsetWalkLength (2*j+1) (.inl a) (.inr b)).card : ℝ)) →
      (∀ v, (P v).card = G.degree v) → (∀ v, ((P v)ᶜ.card : ℝ) ≤ η*m) →
      (∀ c : Color, ((univ.filter (fun a : L => c ∉ P (.inl a))).card : ℝ) ≤ η*m) →
      (∀ c : Color, ((univ.filter (fun b : R => c ∉ P (.inr b))).card : ℝ) ≤ η*m) →
      (∀ c : Color, (univ.filter (fun a : L => c ∈ P (.inl a))).card =
        (univ.filter (fun b : R => c ∈ P (.inr b))).card) →
      BipartiteFractional (fun a b => G.Adj (.inl a) (.inr b)) P := by
  obtain ⟨η,pos,use⟩ := uniform_bipartite.{u₁,u₂,u₃} j hβ hβ hβ
  refine ⟨η,pos,?_⟩
  intro L R Color _ _ _ _ _ _ _ _ _ G _ P m left right many sizes holes lackL lackR equal
  let n := max (Fintype.card L) (Fintype.card R)
  have castN : (n : ℝ) = m := by simp [m,n, Nat.cast_max]
  have hmN : 0 < n := (Fintype.card_pos (α := L)).trans_le (le_max_left _ _)
  have hm : 0 < m := by dsimp [m]; exact_mod_cast hmN
  let a : L := Classical.choice inferInstance
  let b : R := Classical.choice inferInstance
  have du (x : L) : G.degree (.inl x) ≤ Fintype.card R := by
    rw [degree_native G left right]; exact card_le_univ _
  have dv (y : R) : G.degree (.inr y) ≤ Fintype.card L := by
    rw [degree_native G left right]; exact card_le_univ _
  have maxdeg (v : L ⊕ R) : G.degree v ≤ n := by
    cases v with
    | inl x => exact (du x).trans (le_max_right _ _)
    | inr y => exact (dv y).trans (le_max_left _ _)
  have all (u : L ⊕ R) : ∃ v, β*(n : ℝ)^(2*j) ≤ ((G.finsetWalkLength (2*j+1) u v).card : ℝ) := by
    rw [castN]
    cases u with
    | inl x => exact ⟨_,many x b⟩
    | inr y => exact ⟨_,(many a y).trans_eq (by rw [reversed_count G _ (.inl a) (.inr y)])⟩
  have lower (v : L ⊕ R) : β*m ≤ G.degree v := by
    rw [← castN]; exact degree_from_odd_walks G hmN hj maxdeg β all v
  have hL : β*m ≤ Fintype.card L := (lower (.inr b)).trans (by exact_mod_cast dv b)
  have hR : β*m ≤ Fintype.card R := (lower (.inl a)).trans (by exact_mod_cast du a)
  have highL : (Fintype.card L : ℝ) ≤ m := by dsimp [m]; exact_mod_cast le_max_left (Fintype.card L) (Fintype.card R)
  have highR : (Fintype.card R : ℝ) ≤ m := by dsimp [m]; exact_mod_cast le_max_right (Fintype.card L) (Fintype.card R)
  have large : β*m ≤ Fintype.card Color :=
    (lower (.inl a)).trans (by rw [← sizes]; exact_mod_cast card_le_univ (P (.inl a)))
  exact use L R Color G P m hm large ⟨hL,highL⟩ ⟨hR,highR⟩ left right many
    (fun v => (sizes v).trans (degree_native G left right v)) holes lackL lackR equal

end Overfull.SparsePaletteWeights
