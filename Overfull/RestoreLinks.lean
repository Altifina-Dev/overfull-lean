import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Restoring detached stars in Step 7 of the boundary recoloring proof.
The incidences at the exceptional endpoints keep their reserved colors. -/

namespace Overfull.RestoreLinks

open Finset

/-- Hall's criterion for equal shores. Only the numbers of forbidden neighbors
are needed. Both inequalities allow exactly half the shore size. -/
theorem half_matching {U W : Type*} [Fintype U] [Fintype W] [DecidableEq W]
    (forbid : U → W → Prop) [DecidableRel forbid]
    (eqSize : Fintype.card U = Fintype.card W)
    (atU : ∀ u, 2 * (univ.filter (forbid u)).card ≤ Fintype.card W)
    (atW : ∀ w, 2 * (univ.filter (fun u => forbid u w)).card ≤ Fintype.card U) :
    ∃ f : U ≃ W, ∀ u, ¬ forbid u (f u) := by
  classical
  let nbr (u : U) := univ.filter (fun w => ¬ forbid u w)
  have hall (A : Finset U) : A.card ≤ (A.biUnion nbr).card := by
    by_cases empty : A = ∅
    · simp [empty]
    obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr empty
    by_cases small : 2 * A.card ≤ Fintype.card W
    · have hsplit := card_filter_add_card_filter_not (s := (univ : Finset W)) (forbid u)
      have hi : nbr u ⊆ A.biUnion nbr := fun w hw => mem_biUnion.mpr ⟨u, hu, hw⟩
      have hcard := card_le_card hi
      have hrow := atU u
      simp only [card_univ] at hsplit
      change (univ.filter (fun w => ¬ forbid u w)).card ≤ (A.biUnion nbr).card at hcard
      omega
    have all : A.biUnion nbr = univ := by
      apply eq_univ_of_forall
      intro w
      by_contra absent
      have hsub : A ⊆ univ.filter (fun u => forbid u w) := by
        intro u hu
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        by_contra hf
        exact absent (mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨mem_univ _, hf⟩⟩)
      have hcol := atW w
      have hsize := card_le_card hsub
      omega
    rw [all, card_univ, ← eqSize]
    exact card_le_univ A
  obtain ⟨f, hi, allowed⟩ := (all_card_le_biUnion_card_iff_existsInjective' nbr).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, eqSize⟩),
    fun u => (mem_filter.mp (allowed u)).2⟩

structure Link (V C : Type*) where
  neighbors : Finset V
  colors : Finset C
  equal_size : neighbors.card = colors.card

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

/-- Colors already used at a physical nonexceptional vertex. Each detached
link arrives with its set of original neighbors and its reserved hub colors. -/
abbrev Occupied (V C : Type*) := V → Finset C

def users (s : Occupied V C) (c : C) : Finset V := univ.filter (fun v => c ∈ s v)

def install (s : Occupied V C) (l : Link V C) (f : l.neighbors ≃ l.colors) :
    Occupied V C :=
  fun v => if hv : v ∈ l.neighbors then insert (f ⟨v,hv⟩).val (s v) else s v

/-- The two row and column bounds are measured on all physical vertices and
all already-used colors, so they also bound the forbidden pairs in this link. -/
theorem choose_link (s : Occupied V C) (l : Link V C)
    (row : ∀ v ∈ l.neighbors, 2 * (s v).card ≤ l.neighbors.card)
    (col : ∀ c ∈ l.colors, 2 * (users s c).card ≤ l.neighbors.card) :
    ∃ f : l.neighbors ≃ l.colors, ∀ v, (f v).val ∉ s v.val := by
  classical
  apply half_matching (fun (v : l.neighbors) (c : l.colors) => c.val ∈ s v.val)
  · simpa using l.equal_size
  · intro v
    let bad := (univ : Finset l.colors).filter (fun c => c.val ∈ s v.val)
    have sub : bad.image Subtype.val ⊆ s v.val := by
      intro c hc
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
      exact (mem_filter.mp hz).2
    have hb := card_le_card sub
    rw [card_image_of_injective _ Subtype.val_injective] at hb
    have hr := row v.val v.property
    rw [Fintype.card_coe, ← l.equal_size]
    change 2*bad.card ≤ _
    omega
  · intro c
    let bad := (univ : Finset l.neighbors).filter (fun v => c.val ∈ s v.val)
    have sub : bad.image Subtype.val ⊆ users s c.val := by
      intro v hv
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
    have hb := card_le_card sub
    rw [card_image_of_injective _ Subtype.val_injective] at hb
    have hc := col c.val c.property
    rw [Fintype.card_coe]
    change 2*bad.card ≤ _
    omega

theorem users_install (s : Occupied V C) (l : Link V C) (f : l.neighbors ≃ l.colors) (c : C) :
    users (install s l f) c =
      if hc : c ∈ l.colors then insert (f.symm ⟨c,hc⟩).val (users s c) else users s c := by
  classical
  ext v
  have hmem (t : Occupied V C) : v ∈ users t c ↔ c ∈ t v := by
    exact mem_filter.trans (and_iff_right (mem_univ _))
  rw [hmem]
  by_cases hc : c ∈ l.colors
  · let dest := f.symm ⟨c,hc⟩
    have hd : (f dest).val = c := congrArg Subtype.val (f.apply_symm_apply ⟨c,hc⟩)
    by_cases hv : v ∈ l.neighbors
    · have iffDest : c = (f ⟨v,hv⟩).val ↔ v = dest.val := by
        constructor
        · intro he
          exact congrArg Subtype.val (f.injective (Subtype.ext (he.symm.trans hd.symm)))
        · intro he
          have hvd : (⟨v,hv⟩ : l.neighbors) = dest := Subtype.ext he
          rw [hvd, hd]
      simp only [install, dite_eq_left hv, dite_eq_left hc, mem_insert, hmem, iffDest, dest]
    · have hdv : v ≠ dest.val := fun he => hv (he ▸ dest.property)
      simp only [install, dite_eq_right hv, dite_eq_left hc, mem_insert, hmem]
      exact (or_iff_right hdv).symm
  · by_cases hv : v ∈ l.neighbors
    · have he : c ≠ (f ⟨v,hv⟩).val := fun h => hc (h ▸ (f ⟨v,hv⟩).property)
      simp only [install, dite_eq_left hv, dite_eq_right hc, mem_insert, hmem, or_iff_right he]
    · simp only [install, dite_eq_right hv, dite_eq_right hc, hmem]

/-- Remaining incidences of a given old vertex. -/
def rowNeed (v : V) : List (Link V C) → ℕ
  | [] => 0
  | l :: tail => (if v ∈ l.neighbors then 1 else 0) + rowNeed v tail

/-- Remaining distinct links carrying a given reserved color. -/
def colNeed (c : C) : List (Link V C) → ℕ
  | [] => 0
  | l :: tail => (if c ∈ l.colors then 1 else 0) + colNeed c tail

omit [Fintype V] in
theorem row_install (s : Occupied V C) (l : Link V C) (f : l.neighbors ≃ l.colors)
    (fresh : ∀ v, (f v).val ∉ s v.val) (v : V) :
    (install s l f v).card = (s v).card + (if v ∈ l.neighbors then 1 else 0) := by
  by_cases hv : v ∈ l.neighbors
  · simp [install, hv, fresh ⟨v,hv⟩]
  · simp [install, hv]

omit [DecidableEq V] in
theorem destination_fresh (s : Occupied V C) (l : Link V C) (f : l.neighbors ≃ l.colors)
    (fresh : ∀ v, (f v).val ∉ s v.val) (c : l.colors) :
    (f.symm c).val ∉ users s c.val := by
  intro hv
  have h := (mem_filter.mp hv).2
  exact fresh (f.symm c) (by simpa only [Equiv.apply_symm_apply] using h)

theorem col_install (s : Occupied V C) (l : Link V C) (f : l.neighbors ≃ l.colors)
    (fresh : ∀ v, (f v).val ∉ s v.val) (c : C) :
    (users (install s l f) c).card =
      (users s c).card + (if c ∈ l.colors then 1 else 0) := by
  rw [users_install]
  by_cases hc : c ∈ l.colors
  · simp [hc, destination_fresh s l f fresh ⟨c,hc⟩]
  · simp [hc]

/-- Each step records a bijection of the old neighbors with the colors of
the detached star. Freshness at every actual destination is checked against
all earlier steps. Bijection implies properness at the exceptional hub. -/
inductive Restoration : Occupied V C → List (Link V C) → Occupied V C → Prop where
  | stop (s : Occupied V C) : Restoration s [] s
  | step {s t : Occupied V C} {l : Link V C} {ls : List (Link V C)}
      (f : l.neighbors ≃ l.colors) (fresh : ∀ v, (f v).val ∉ s v.val)
      (tail : Restoration (install s l f) ls t) : Restoration s (l :: ls) t

/-- Assign all physical endpoints in their prescribed order, from total
vertex-degree and color-incidence budgets and lower bounds on star size. -/
theorem restore_links (s : Occupied V C) (ls : List (Link V C)) (r b : ℕ)
    (row : ∀ v, (s v).card + rowNeed v ls ≤ r)
    (col : ∀ c, (users s c).card + colNeed c ls ≤ b)
    (large : ∀ l ∈ ls, 2*r ≤ l.neighbors.card ∧ 2*b ≤ l.neighbors.card) :
    ∃ t, Restoration s ls t := by
  induction ls generalizing s with
  | nil => exact ⟨s, .stop s⟩
  | cons l ls ih =>
    obtain ⟨hr, hb⟩ := large l (by simp)
    obtain ⟨f, hf⟩ := choose_link s l (fun v _ => by have := row v; omega)
      (fun c _ => by have := col c; omega)
    apply (ih (install s l f) ?_ ?_ (fun k hk => large k (List.mem_cons_of_mem _ hk))).imp
    · exact fun t ht => .step f hf ht
    · intro v
      rw [row_install s l f hf v]
      simpa only [rowNeed, Nat.add_assoc] using row v
    · intro c
      rw [col_install s l f hf c]
      simpa only [colNeed, Nat.add_assoc] using col c

/-- The number of detached leaf incidences of color `c` in original part `p`. -/
def partNeed {P : Type*} [DecidableEq P] (tag : Link V C → P) (p : P) (c : C) :
    List (Link V C) → ℕ
  | [] => 0
  | l :: ls => (if c ∈ l.colors ∧ tag l = p then 1 else 0) + partNeed tag p c ls

def partUsers {P : Type*} [DecidableEq P] (part : V → P) (p : P) (s : Occupied V C)
    (c : C) : Finset V :=
  (users s c).filter (fun v => part v = p)

theorem part_install {P : Type*} [DecidableEq P] (part : V → P) (p q : P)
    (s : Occupied V C) (l : Link V C) (f : l.neighbors ≃ l.colors)
    (fresh : ∀ v, (f v).val ∉ s v.val) (same : ∀ v ∈ l.neighbors, part v = q) (c : C) :
    (partUsers part p (install s l f) c).card =
      (partUsers part p s c).card + (if c ∈ l.colors ∧ q = p then 1 else 0) := by
  unfold partUsers
  rw [users_install]
  by_cases hc : c ∈ l.colors
  · let v := f.symm ⟨c,hc⟩
    have hv : v.val ∉ (users s c).filter (fun w => part w = p) :=
      fun h => destination_fresh s l f fresh ⟨c,hc⟩ (mem_filter.mp h).1
    have label := same v.val v.property
    by_cases eq : q = p
    · have hp : part v.val = p := label.trans eq
      simp only [dite_eq_left hc]
      rw [filter_insert, ite_eq_left hp, card_insert_of_notMem hv]
      simp [hc, eq]
    · have hp : part v.val ≠ p := fun h => eq (label.symm.trans h)
      simp only [dite_eq_left hc]
      rw [filter_insert, ite_eq_right hp]
      simp [eq]
  · simp [hc]

/-- Each restored color covers just as many vertices in each original part
as before its detached leaves were removed. The rightmost summand counts
one leaf for each reserved color of each detached star in that part. -/
theorem part_incidences {P : Type*} [DecidableEq P] (part : V → P) (tag : Link V C → P)
    {s t : Occupied V C} {ls : List (Link V C)} (restored : Restoration s ls t)
    (same : ∀ l ∈ ls, ∀ v ∈ l.neighbors, part v = tag l) (p : P) (c : C) :
    (partUsers part p t c).card = (partUsers part p s c).card + partNeed tag p c ls := by
  induction restored with
  | stop => simp [partNeed]
  | @step s t l ls f fresh _ ih =>
    have later := ih (fun k hk => same k (List.mem_cons_of_mem l hk))
    rw [later, part_install part p (tag l) s l f fresh (same l (by simp)) c]
    simp only [partNeed, Nat.add_assoc]

/-- Proper edge coloring in incidence notation, allowing any type for the
existing edges. An instance of this condition applies directly to a graph
by taking `inc z e` to mean that `z` is an endpoint of `e`. -/
def Proper {Z E : Type*} (inc : Z → E → Prop) (color : E → C) : Prop :=
  ∀ z e d, inc z e → inc z d → color e = color d → e = d

/-- Insert all the actual edges from a fixed exceptional vertex to the old
neighbors of one link, leaving colors on all existing edges unchanged. -/
def starIncidence {H E : Type*} (inc : H ⊕ V → E → Prop) (h : H) (l : Link V C)
    (z : H ⊕ V) : E ⊕ l.neighbors → Prop :=
  Sum.elim (inc z) (fun v => z = Sum.inl h ∨ z = Sum.inr v.val)

omit [Fintype V] [DecidableEq V] [DecidableEq C] in
theorem extend_proper {H E : Type*} (inc : H ⊕ V → E → Prop) (paint : E → C)
    (old : Proper inc paint) (s : Occupied V C) (h : H) (l : Link V C)
    (f : l.neighbors ≃ l.colors) (fresh : ∀ v, (f v).val ∉ s v.val)
    (recorded : ∀ v e, inc (.inr v) e → paint e ∈ s v)
    (hubFree : ∀ e, inc (.inl h) e → paint e ∉ l.colors) :
    Proper (starIncidence inc h l) (Sum.elim paint (fun v => (f v).val)) := by
  have different (z : H ⊕ V) (e : E) (v : l.neighbors) (he : inc z e)
      (hv : z = Sum.inl h ∨ z = Sum.inr v.val) : paint e ≠ (f v).val := by
    intro equal
    rcases hv with rfl | rfl
    · exact hubFree e he (equal ▸ (f v).property)
    · exact fresh v (equal ▸ recorded v.val e he)
  intro z e d he hd equal
  cases e with
  | inl e =>
    cases d with
    | inl d => exact congrArg Sum.inl (old z e d he hd equal)
    | inr v => exact (different z e v he hd equal).elim
  | inr v =>
    cases d with
    | inl d => exact (different z d v hd he equal.symm).elim
    | inr w => exact congrArg Sum.inr (f.injective (Subtype.ext equal))

/-- The occupied table is precisely the nonexceptional endpoint incidences. -/
def Records {H E : Type*} (inc : H ⊕ V → E → Prop) (paint : E → C)
    (s : Occupied V C) : Prop :=
  ∀ v c, c ∈ s v ↔ ∃ e, inc (.inr v) e ∧ paint e = c

omit [Fintype V] in
theorem extend_records {H E : Type*} (inc : H ⊕ V → E → Prop) (paint : E → C)
    (s : Occupied V C) (h : H) (l : Link V C) (f : l.neighbors ≃ l.colors)
    (recorded : Records inc paint s) :
    Records (starIncidence inc h l) (Sum.elim paint (fun v => (f v).val)) (install s l f) := by
  intro v c
  have old (hc : c ∈ s v) : ∃ e : E ⊕ l.neighbors,
      starIncidence inc h l (.inr v) e ∧ Sum.elim paint (fun w => (f w).val) e = c := by
    obtain ⟨e, he, eq⟩ := (recorded v c).mp hc
    exact ⟨.inl e, he, eq⟩
  constructor
  · intro hc
    by_cases hv : v ∈ l.neighbors
    · have hc' : c = (f ⟨v,hv⟩).val ∨ c ∈ s v := by simpa [install, hv] using hc
      rcases hc' with rfl | hc'
      · exact ⟨.inr ⟨v,hv⟩, Or.inr rfl, rfl⟩
      · exact old hc'
    · exact old (by simpa [install, hv] using hc)
  · rintro ⟨e, he, eq⟩
    cases e with
    | inl e =>
      have oldc := (recorded v c).mpr ⟨e, he, eq⟩
      by_cases hv : v ∈ l.neighbors <;> simp [install, hv, oldc]
    | inr w =>
      have vw : v = w.val := by simpa [starIncidence] using he
      subst v
      have value : (f w).val = c := eq
      rw [← value]
      simp [install, w.property]

universe u

/-- The actual edge type after inserting the stars in order. A star indexed
by a pair contains an edge to each of its specified physical neighbors. -/
def afterEdges {H X Y : Type u} : List (H × Link X Y) → Type u → Type u
  | [], E => E
  | a :: ls, E => afterEdges ls (E ⊕ a.2.neighbors)

def afterInc {H X Y : Type u} : (ls : List (H × Link X Y)) → {E : Type u} →
    (H ⊕ X → E → Prop) → H ⊕ X → afterEdges ls E → Prop
  | [], _, inc => inc
  | a :: ls, _, inc => afterInc ls (starIncidence inc a.1 a.2)

def keepEdge {H X Y : Type u} : (ls : List (H × Link X Y)) → {E : Type u} → E → afterEdges ls E
  | [], _, e => e
  | _ :: ls, _, e => keepEdge ls (.inl e)

/-- The final color on every star edge belongs to exactly its hub's reserved
palette, and each reserved color is used once on that star. -/
def UsesReserved {H X Y : Type u} : (ls : List (H × Link X Y)) → {E : Type u} →
    (afterEdges ls E → Y) → Prop
  | [], _, _ => True
  | a :: ls, _, paint =>
    (∃ f : a.2.neighbors ≃ a.2.colors, ∀ v, paint (keepEdge ls (.inr v)) = (f v).val) ∧
      UsesReserved ls paint

/-- Changing the neighbor to which each reserved color is attached induces
a color-preserving bijection on the entire edge set. -/
theorem edge_bijection {H X Y : Type u} (ls : List (H × Link X Y)) {E D : Type u}
    (g : afterEdges ls E → Y) (h : afterEdges ls D → Y)
    (hg : UsesReserved ls g) (hh : UsesReserved ls h) (base : E ≃ D)
    (fixed : ∀ e, h (keepEdge ls (base e)) = g (keepEdge ls e)) :
    ∃ π : afterEdges ls E ≃ afterEdges ls D, ∀ e, h (π e) = g e := by
  induction ls generalizing E D with
  | nil => exact ⟨base, fixed⟩
  | cons a ls ih =>
    obtain ⟨⟨f, hf⟩, hg⟩ := hg
    obtain ⟨⟨k, hk⟩, hh⟩ := hh
    apply ih g h hg hh (Equiv.sumCongr base (f.trans k.symm))
    rintro (e | v)
    · exact fixed e
    · change h (keepEdge ls (.inr (k.symm (f v)))) = g (keepEdge ls (.inr v))
      rw [hk, hf, Equiv.apply_symm_apply]

/-- Each color class has precisely the same cardinality after restoration
as in a coloring of the detached stars with those reserved colors. -/
theorem class_bijection {H X Y : Type u} (ls : List (H × Link X Y)) {E : Type u}
    (g h : afterEdges ls E → Y) (hg : UsesReserved ls g) (hh : UsesReserved ls h)
    (fixed : ∀ e : E, h (keepEdge ls e) = g (keepEdge ls e)) (c : Y) :
    Nonempty ({e // g e = c} ≃ {e // h e = c}) := by
  obtain ⟨π, ok⟩ := edge_bijection ls g h hg hh (Equiv.refl E) fixed
  exact ⟨{ toFun := fun x => ⟨π x.val, (ok x.val).trans x.property⟩
           invFun := fun x => ⟨π.symm x.val, (ok (π.symm x.val)).symm.trans
             (by simpa only [Equiv.apply_symm_apply] using x.property)⟩
           left_inv := fun x => Subtype.ext (π.symm_apply_apply x.val)
           right_inv := fun x => Subtype.ext (π.apply_symm_apply x.val) }⟩

section Graph

variable {H X Y : Type u} [DecidableEq X] [DecidableEq Y]

/-- A physical degree bound and an edge count per color give the two Hall
budgets. Each old base edge has at most two nonexceptional endpoints.
Each detached star still contributes one edge of every reserved color. -/
theorem budgets_of_edge_counts [Fintype X] {E : Type u} [Fintype E]
    (ls : List (Link X Y)) (inc : H ⊕ X → E → Prop) (paint : E → Y)
    (s : Occupied X Y) (recorded : Records inc paint s)
    (ends : E → Finset X) (incident : ∀ v e, v ∈ ends e ↔ inc (.inr v) e)
    (two : ∀ e, (ends e).card ≤ 2) (r b : ℕ)
    (degree : ∀ v, (univ.filter (fun e => v ∈ ends e)).card + rowNeed v ls ≤ r)
    (size : ∀ c, (univ.filter (fun e => paint e = c)).card + colNeed c ls ≤ b) :
    (∀ v, (s v).card + rowNeed v ls ≤ r) ∧
      (∀ c, (users s c).card + colNeed c ls ≤ 2*b) := by
  classical
  constructor
  · intro v
    let atVertex := univ.filter (fun e => v ∈ ends e)
    have sub : s v ⊆ atVertex.image paint := by
      intro c hc
      obtain ⟨e, he, eq⟩ := (recorded v c).mp hc
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, (incident v e).mpr he⟩, eq⟩
    have hh : (s v).card ≤ atVertex.card := (card_le_card sub).trans card_image_le
    exact (Nat.add_le_add_right hh _).trans (degree v)
  · intro c
    let classEdges := univ.filter (fun e => paint e = c)
    have sub : users s c ⊆ classEdges.biUnion ends := by
      intro v hv
      obtain ⟨e, he, eq⟩ := (recorded v c).mp (mem_filter.mp hv).2
      exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, eq⟩, (incident v e).mpr he⟩
    have hh := (card_le_card sub).trans
      (card_biUnion_le_card_mul classEdges ends 2 fun e _ => two e)
    have hs : classEdges.card + colNeed c ls ≤ b := size c
    omega

/-- Realize the entire sequence as a proper coloring of the undetached edge
set. At each hub the prescribed palettes for the detached stars were already
disjoint in the pre-restoration coloring. Every existing edge keeps its color. -/
theorem realize (ls : List (H × Link X Y)) {E : Type u} (inc : H ⊕ X → E → Prop)
    (paint : E → Y) {s t : Occupied X Y} (restored : Restoration s (ls.map Prod.snd) t)
    (old : Proper inc paint) (recorded : Records inc paint s)
    (hubFree : ∀ a ∈ ls, ∀ e, inc (.inl a.1) e → paint e ∉ a.2.colors)
    (separate : ls.Pairwise (fun a b => a.1 = b.1 → Disjoint a.2.colors b.2.colors)) :
    ∃ final : afterEdges ls E → Y, UsesReserved ls final ∧ Proper (afterInc ls inc) final ∧
      Records (afterInc ls inc) final t ∧ ∀ e, final (keepEdge ls e) = paint e := by
  induction ls generalizing E s with
  | nil =>
    cases restored
    exact ⟨paint, trivial, old, recorded, fun _ => rfl⟩
  | cons a ls ih =>
    cases restored with
    | step f fresh later =>
      let next := Sum.elim paint (fun v => (f v).val)
      have proper := extend_proper inc paint old s a.1 a.2 f fresh
        (fun v e he => (recorded v (paint e)).mpr ⟨e, he, rfl⟩) (hubFree a (by simp))
      have available (b : H × Link X Y) (hb : b ∈ ls) (e : E ⊕ a.2.neighbors)
          (he : starIncidence inc a.1 a.2 (.inl b.1) e) : next e ∉ b.2.colors := by
        cases e with
        | inl e => exact hubFree b (List.mem_cons_of_mem a hb) e he
        | inr v =>
          have eq : b.1 = a.1 := by simpa [starIncidence] using he
          have hd := (List.pairwise_cons.mp separate).1 b hb eq.symm
          exact disjoint_left.mp hd (f v).property
      obtain ⟨final, reserved, hf, ht, keep⟩ := ih (starIncidence inc a.1 a.2) next later proper
        (extend_records inc paint s a.1 a.2 f recorded) available
        (List.pairwise_cons.mp separate).2
      exact ⟨final, ⟨⟨f, fun v => keep (.inr v)⟩, reserved⟩, hf, ht, fun e => keep (.inl e)⟩

/-- The sequential Hall construction on an existing proper edge coloring.
The result is a coloring on the original endpoints that realizes the
per-star incidences and keeps all other edge colors. -/
theorem restore_coloring [Fintype X] (ls : List (H × Link X Y)) {E : Type u}
    (inc : H ⊕ X → E → Prop) (paint : E → Y) (s : Occupied X Y) (r b : ℕ)
    (old : Proper inc paint) (recorded : Records inc paint s)
    (hubFree : ∀ a ∈ ls, ∀ e, inc (.inl a.1) e → paint e ∉ a.2.colors)
    (separate : ls.Pairwise (fun a b => a.1 = b.1 → Disjoint a.2.colors b.2.colors))
    (row : ∀ v, (s v).card + rowNeed v (ls.map Prod.snd) ≤ r)
    (col : ∀ c, (users s c).card + colNeed c (ls.map Prod.snd) ≤ b)
    (large : ∀ l ∈ ls.map Prod.snd, 2*r ≤ l.neighbors.card ∧ 2*b ≤ l.neighbors.card) :
    ∃ (t : Occupied X Y) (final : afterEdges ls E → Y),
      Restoration s (ls.map Prod.snd) t ∧ UsesReserved ls final ∧ Proper (afterInc ls inc) final ∧
      Records (afterInc ls inc) final t ∧ ∀ e, final (keepEdge ls e) = paint e := by
  obtain ⟨t, restored⟩ := restore_links s _ r b row col large
  obtain ⟨final, hf⟩ := realize ls inc paint restored old recorded hubFree separate
  exact ⟨t, final, restored, hf⟩

end Graph

end Overfull.RestoreLinks
