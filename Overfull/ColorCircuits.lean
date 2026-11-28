import Overfull.RestoreLinks
import Overfull.FourLabel
import Mathlib.Data.Fintype.Sum

/-! Assigning selected colors to whole compatible circuits in §4.2, Step 5. -/

namespace Overfull.ColorCircuits

open Finset
open scoped Classical

variable {T V C : Type*}

/-- The footprint consists of the physical vertices covered by the piece
after the auxiliary edges have been erased. -/
def ProperOn (foot : T → Finset V) (S : Finset T) (paint : T → C) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → paint i = paint j → Disjoint (foot i) (foot j)

private theorem count_conflicts [Fintype T] (foot : T → Finset V) (vs : Finset V) (d : ℕ)
    (degree : ∀ v, (univ.filter (fun i => v ∈ foot i)).card ≤ d) :
    (univ.filter (fun i => ¬Disjoint vs (foot i))).card ≤ vs.card*d := by
  classical
  let family (v : V) := univ.filter (fun i => v ∈ foot i)
  have sub : univ.filter (fun i => ¬Disjoint vs (foot i)) ⊆ vs.biUnion family := by
    intro i hi
    obtain ⟨v,hv'⟩ := Finset.not_disjoint_iff_nonempty_inter.mp (mem_filter.mp hi).2
    obtain ⟨hv,hi'⟩ := Finset.mem_inter.mp hv'
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,hi'⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (by simpa [family] using
    (sum_le_sum (s := vs) (fun v _ => degree v))))

/-- Insert whole remaining pieces greedily, preserving a prescribed proper
coloring on the seed. No assignment to the new pieces is assumed. -/
theorem extend [Fintype T] [Fintype C] (foot : T → Finset V) (seed : Finset T)
    (base : T → C) (proper : ProperOn foot seed base) (d : ℕ)
    (degree : ∀ v, (univ.filter (fun i => v ∈ foot i)).card ≤ d)
    (room : ∀ i ∉ seed, (foot i).card*d < Fintype.card C) :
    ∃ paint : T → C, (∀ i ∈ seed, paint i = base i) ∧ ProperOn foot univ paint := by
  classical
  have extendSubset (s : Finset T) : ∃ paint : T → C, (∀ i ∈ seed, paint i = base i) ∧
      ProperOn foot (s ∪ seed) paint := by
    induction s using Finset.induction_on with
    | empty => exact ⟨base,fun _ _ => rfl,by simpa using proper⟩
    | @insert x s xs ih =>
      obtain ⟨old,fixed,valid⟩ := ih
      by_cases inSeed : x ∈ seed
      · exact ⟨old,fixed,by simpa [insert_union,insert_eq_of_mem (mem_union_right _ inSeed)] using valid⟩
      let bad := (univ.filter (fun i => ¬Disjoint (foot x) (foot i))).image old
      have small : bad.card < Fintype.card C :=
        ((card_image_le).trans (count_conflicts foot (foot x) d degree)).trans_lt (room x inSeed)
      obtain ⟨c,hc⟩ : ∃ c : C, c ∉ bad := by
        by_contra! h
        rw [eq_univ_of_forall h,card_univ] at small
        omega
      let paint (i : T) := if i = x then c else old i
      have separate (j : T) (same : old j = c) : Disjoint (foot x) (foot j) := by
        by_contra clash
        exact hc (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,clash⟩,same⟩)
      refine ⟨paint,fun i hi => by
        have ne : i ≠ x := fun eq => inSeed (eq ▸ hi)
        simpa [paint,ne] using fixed i hi,?_⟩
      intro i hi j hj ne same
      rw [insert_union] at hi hj
      by_cases ix : i = x
      · subst i
        exact separate j (by simpa [paint,ne.symm] using same.symm)
      by_cases jx : j = x
      · subst j
        exact (separate i (by simpa [paint,ix] using same)).symm
      exact valid i ((mem_insert.mp hi).resolve_left ix) j ((mem_insert.mp hj).resolve_left jx)
        ne (by simpa [paint,ix,jx] using same)
  obtain ⟨paint,h,p⟩ := extendSubset univ
  exact ⟨paint,h,fun i hi j hj => p i (mem_union_left _ hi) j (mem_union_left _ hj)⟩

/-- Both one-type families have size t. If each footprint covers at most
eight vertices and each vertex occurs in at most d pieces of either
family, the two families can be paired into disjoint matchings. -/
theorem pair_one_type {L R : Type*} [Fintype L] [Fintype R] (left : L → Finset V)
    (right : R → Finset V) (d : ℕ) (equal : Fintype.card L = Fintype.card R)
    (room : 16*d ≤ Fintype.card L) (sizeL : ∀ i, (left i).card ≤ 8)
    (sizeR : ∀ j, (right j).card ≤ 8)
    (degL : ∀ v, (univ.filter (fun i => v ∈ left i)).card ≤ d)
    (degR : ∀ v, (univ.filter (fun j => v ∈ right j)).card ≤ d) :
    ∃ pair : L ≃ R, ∀ i, Disjoint (left i) (right (pair i)) := by
  classical
  obtain ⟨pair,h⟩ := RestoreLinks.half_matching (fun i j => ¬Disjoint (left i) (right j)) equal
    (fun i => by
      have h := (count_conflicts right (left i) d degR).trans (Nat.mul_le_mul_right d (sizeL i))
      omega)
    (fun j => by
      have h := (count_conflicts left (right j) d degL).trans (Nat.mul_le_mul_right d (sizeR j))
      have eq : univ.filter (fun i => ¬Disjoint (left i) (right j)) =
          univ.filter (fun i => ¬Disjoint (right j) (left i)) := filter_congr (fun _ _ => not_congr disjoint_comm)
      rw [eq]
      omega)
  exact ⟨pair,fun i => not_not.mp (h i)⟩

private theorem restrict_degree {S : Type*} [Fintype S] [Fintype T]
    (foot : T → Finset V) (d : ℕ) (degree : ∀ v, (univ.filter (fun i => v ∈ foot i)).card ≤ d)
    (f : S ↪ T) (v : V) : (univ.filter (fun i => v ∈ foot (f i))).card ≤ d := by
  classical
  let sub := univ.filter (fun i => v ∈ foot (f i))
  have inc : sub.map f ⊆ univ.filter (fun i => v ∈ foot i) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  have bound := (card_le_card inc).trans (degree v)
  simpa [sub] using bound

private theorem fill {S N : Type*} [Fintype S] [Fintype N] [Fintype C]
    (foot : S ⊕ N → Finset V) (start : S → C)
    (compatible : ∀ i j, i ≠ j → start i = start j → Disjoint (foot (.inl i)) (foot (.inl j)))
    (d : ℕ) (degree : ∀ v, (univ.filter (fun i => v ∈ foot i)).card ≤ d)
    (small : ∀ n, (foot (.inr n)).card ≤ 10) (room : 10*d < Fintype.card C) :
    ∃ paint : S ⊕ N → C, (∀ s, paint (.inl s) = start s) ∧ ProperOn foot univ paint := by
  classical
  have inhabited : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  let seed : Finset (S ⊕ N) := univ.image Sum.inl
  let base : S ⊕ N → C := Sum.elim start (fun _ => Classical.choice inhabited)
  have ok : ProperOn foot seed base := by
    intro x hx y hy ne same
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact compatible i j (fun h => ne (congrArg Sum.inl h)) same
  obtain ⟨paint,fixed,proper⟩ := extend foot seed base ok d degree (fun x hx => by
    cases x with
    | inl i => exact (hx (mem_image.mpr ⟨i,mem_univ _,rfl⟩)).elim
    | inr n => exact (Nat.mul_le_mul_right d (small n)).trans_lt room)
  exact ⟨paint,fun i => fixed (.inl i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩),proper⟩

/-- The zero-type case starts with empty colors. The one-type case gives
each piece containing the auxiliary type a different color before filling. -/
theorem color_single {S N : Type*} [Fintype S] [Fintype N] [Fintype C]
    (foot : S ⊕ N → Finset V) (presets : S ↪ C) (d : ℕ)
    (degree : ∀ v, (univ.filter (fun i => v ∈ foot i)).card ≤ d)
    (small : ∀ n, (foot (.inr n)).card ≤ 10) (room : 10*d < Fintype.card C) :
    ∃ paint : S ⊕ N → C, (∀ s, paint (.inl s) = presets s) ∧ ProperOn foot univ paint :=
  fill foot presets (fun _ _ ne same => (ne (presets.injective same)).elim) d degree small room

abbrev Pieces (B L R N : Type*) := ((B ⊕ L) ⊕ R) ⊕ N

def firstType {B L R N : Type*} (i : B ⊕ L) : Pieces B L R N := .inl (.inl i)
def secondType {B L R N : Type*} : B ⊕ R → Pieces B L R N
  | .inl b => firstType (.inl b)
  | .inr r => .inl (.inr r)

/-- B denotes the pieces carrying both auxiliary types, L and R the two
one-type families, and N those carrying neither. The resulting coloring
is proper on physical vertices and bijective on the pieces of each type. -/
theorem color_two {B L R N : Type*} [Fintype B] [Fintype L] [Fintype R] [Fintype N] [Fintype C]
    (foot : Pieces B L R N → Finset V) (d : ℕ)
    (types : Fintype.card B + Fintype.card L = Fintype.card C)
    (equal : Fintype.card L = Fintype.card R) (hall : 16*d ≤ Fintype.card L)
    (sizeL : ∀ i : L, (foot (firstType (.inr i))).card ≤ 8)
    (sizeR : ∀ j : R, (foot (secondType (.inr j))).card ≤ 8)
    (sizeN : ∀ n : N, (foot (.inr n)).card ≤ 10)
    (degree : ∀ v, (univ.filter (fun i => v ∈ foot i)).card ≤ d)
    (room : 10*d < Fintype.card C) :
    ∃ paint : Pieces B L R N → C, ProperOn foot univ paint ∧
      Function.Bijective (paint ∘ firstType) ∧ Function.Bijective (paint ∘ secondType) := by
  classical
  let left : L ↪ Pieces B L R N :=
    ⟨fun i => firstType (.inr i), fun _ _ eq => Sum.inr.inj (Sum.inl.inj (Sum.inl.inj eq))⟩
  let right : R ↪ Pieces B L R N :=
    ⟨fun j => secondType (.inr j), fun _ _ eq => Sum.inr.inj (Sum.inl.inj eq)⟩
  obtain ⟨pair,safe⟩ := pair_one_type (foot ∘ left) (foot ∘ right) d equal hall sizeL sizeR
    (restrict_degree foot d degree left) (restrict_degree foot d degree right)
  let colors : B ⊕ L ≃ C := Fintype.equivOfCardEq (by simpa using types)
  let key : (B ⊕ L) ⊕ R → B ⊕ L := Sum.elim id (fun j => Sum.inr (pair.symm j))
  have compatible (x y : (B ⊕ L) ⊕ R) (ne : x ≠ y) (same : colors (key x) = colors (key y)) :
      Disjoint (foot (.inl x)) (foot (.inl y)) := by
    have k := colors.injective same
    cases x with
    | inl a =>
      cases y with
      | inl b => exact (ne (congrArg Sum.inl k)).elim
      | inr b =>
        change a = .inr (pair.symm b) at k
        subst a
        simpa [Function.comp_def,left,right,firstType,secondType] using safe (pair.symm b)
    | inr a =>
      cases y with
      | inl b =>
        change Sum.inr (pair.symm a) = b at k
        subst b
        simpa [Function.comp_def,left,right,firstType,secondType] using (safe (pair.symm a)).symm
      | inr b => exact (ne (congrArg Sum.inr (pair.symm.injective (Sum.inr.inj k)))).elim
  obtain ⟨paint,fixed,proper⟩ := fill foot (colors ∘ key) compatible d degree sizeN room
  have first : paint ∘ firstType = colors := funext (fun i => fixed (.inl i))
  have second : paint ∘ secondType = colors ∘ (Equiv.sumCongr (Equiv.refl B) pair.symm) := by
    funext j
    cases j with
    | inl b => exact fixed (.inl (.inl b))
    | inr r => exact fixed (.inr r)
  exact ⟨paint,proper,first ▸ colors.bijective,second ▸ colors.bijective.comp (Equiv.bijective _)⟩

section Actual

open ContractCircuit
open private portCount count_circuit from Overfull.FourLabel

variable {X P E : Type*}

def Hits (A : System X P E) (p : Port X P) (e : E) : Prop := A.left e = p ∨ A.right e = p

private theorem hits_card (A : System X P E) (es : Multiset E) (p : Port X P) :
    (es.filter (Hits A p)).card ≤ portCount A es p := by
  classical
  induction es using Multiset.induction_on with
  | empty => simp [portCount]
  | cons e es ih =>
    rw [Multiset.filter_cons]
    by_cases hl : A.left e = p <;> by_cases hr : A.right e = p <;>
      simp [Hits,hl,hr,portCount] at ih ⊢ <;> omega

/-- In a native compatible circuit the original physical edges form a
matching, even before auxiliary edges are removed. -/
theorem circuit_matching (A : System X P E) (c : Circuit A) (p : Port X P)
    {e f : E} (he : e ∈ c.edges) (hf : f ∈ c.edges) (hp : Hits A p e) (hq : Hits A p f) : e = f := by
  classical
  let xs := c.edges.filter (Hits A p)
  have h : xs.toFinset.card ≤ 1 := xs.toFinset_card_le.trans ((hits_card A c.edges p).trans (count_circuit A c p))
  apply Finset.card_le_one.mp h e _ f _
  · exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨he,hp⟩)
  · exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hf,hq⟩)

noncomputable def footprint (A : System X P E) (real : Finset E) (c : Circuit A) : Finset (Port X P) := by
  classical
  let s := c.edges.toFinset ∩ real
  exact s.image A.left ∪ s.image A.right

theorem mem_footprint (A : System X P E) (real : Finset E) (c : Circuit A) (p : Port X P) :
    p ∈ footprint A real c ↔ ∃ e ∈ real, e ∈ c.edges ∧ Hits A p e := by
  classical
  simp only [footprint,mem_union,mem_image,mem_inter,Multiset.mem_toFinset,Hits]
  grind

private theorem route_length (A : System X P E) {a b : Port X P} {es : Multiset E} {vs : Multiset X}
    (r : Route A a b es vs) : es.card = vs.card + 1 := by
  induction r with
  | forward => simp
  | backward => simp
  | join _ _ _ _ ih jh => simp [ih,jh]; omega

theorem circuit_length [Fintype X] (A : System X P E) (c : Circuit A) : c.edges.card ≤ Fintype.card X := by
  classical
  have h := card_le_univ (c.start.1 ::ₘ c.interior).toFinset
  rw [Multiset.toFinset_card_of_nodup c.simple,Multiset.card_cons,← route_length A c.walk] at h
  exact h

private theorem footprint_bound (A : System X P E) (real : Finset E) (c : Circuit A) :
    (footprint A real c).card ≤ 2*(c.edges.toFinset ∩ real).card := by
  classical
  unfold footprint
  exact (card_union_le _ _).trans (by
    have hl := card_image_le (f := A.left) (s := c.edges.toFinset ∩ real)
    have hr := card_image_le (f := A.right) (s := c.edges.toFinset ∩ real)
    omega)

theorem footprint_ten [Fintype X] (A : System X P E) (real : Finset E) (c : Circuit A)
    (five : Fintype.card X ≤ 5) : (footprint A real c).card ≤ 10 := by
  classical
  have h := (card_le_card (inter_subset_left : c.edges.toFinset ∩ real ⊆ _)).trans c.edges.toFinset_card_le
  have n := (circuit_length A c).trans five
  have b := footprint_bound A real c
  omega

theorem footprint_eight [Fintype X] (A : System X P E) (real : Finset E) (c : Circuit A)
    (five : Fintype.card X ≤ 5) {aux : E} (uses : aux ∈ c.edges) (fake : aux ∉ real) :
    (footprint A real c).card ≤ 8 := by
  classical
  have lt : c.edges.toFinset ∩ real ⊂ c.edges.toFinset :=
    (ssubset_iff_of_subset inter_subset_left).mpr ⟨aux,Multiset.mem_toFinset.mpr uses,
      fun h => fake (mem_inter.mp h).2⟩
  have h := (card_lt_card lt).trans_le c.edges.toFinset_card_le
  have n := (circuit_length A c).trans five
  have b := footprint_bound A real c
  omega

/-- A vertex contained in several circuit footprints witnesses a distinct
incident real edge in every one of those pieces. -/
theorem footprint_degree [Fintype T] (A : System X P E) (real : Finset E) (circuits : T → Circuit A)
    (unique : ∀ i j e, e ∈ (circuits i).edges → e ∈ (circuits j).edges → i = j)
    (p : Port X P) :
    (univ.filter (fun i => p ∈ footprint A real (circuits i))).card ≤ (real.filter (Hits A p)).card := by
  classical
  let S := univ.filter (fun i => p ∈ footprint A real (circuits i))
  have witness (i : S) : ∃ e ∈ real, e ∈ (circuits i.val).edges ∧ Hits A p e :=
    (mem_footprint A real (circuits i.val) p).mp (mem_filter.mp i.property).2
  choose f hr hi hp using witness
  have bound := card_le_card_of_injOn (s := (univ : Finset S)) (t := real.filter (Hits A p)) f
    (fun i _ => mem_filter.mpr ⟨hr i,hp i⟩) (fun i _ j _ eq =>
      Subtype.ext (unique i.val j.val (f j) (eq ▸ hi i) (hi j)))
  simpa [S] using bound

/-- Realize a proper piece coloring on the original edge identifiers.
The colors assigned to the individual circuits are preserved exactly. -/
theorem realize_edges [Fintype T] (A : System X P E) (real : Finset E) (circuits : T → Circuit A)
    (cover : ∀ e ∈ real, ∃ i, e ∈ (circuits i).edges)
    (unique : ∀ i j e, e ∈ (circuits i).edges → e ∈ (circuits j).edges → i = j)
    (paint : T → C) (proper : ProperOn (fun i => footprint A real (circuits i)) univ paint) :
    ∃ edgeColor : real → C, (∀ i (e : real), e.val ∈ (circuits i).edges → edgeColor e = paint i) ∧
      ∀ (e f : real) (p : Port X P), Hits A p e.val → Hits A p f.val → edgeColor e = edgeColor f → e = f := by
  classical
  choose owner howner using (fun e : real => cover e.val e.property)
  refine ⟨fun e => paint (owner e),fun i e he => congrArg paint (unique _ _ _ (howner e) he),?_⟩
  intro e f p he hf same
  by_cases eq : owner e = owner f
  · exact Subtype.ext (circuit_matching A (circuits (owner f)) p (eq ▸ howner e) (howner f) he hf)
  · have separate := proper _ (mem_univ _) _ (mem_univ _) eq same
    exact (Finset.disjoint_left.mp separate
      ((mem_footprint A real _ _).mpr ⟨e.val,e.property,howner e,he⟩)
      ((mem_footprint A real _ _).mpr ⟨f.val,f.property,howner f,hf⟩)).elim

/-- For an entire class of compatible circuits, removing the auxiliary
edges leaves precisely the incidence parity contributed by those edges
on every label cut. -/
theorem parity_after_aux (A : System X P E) (cs : List (Circuit A)) (ordinary auxiliary : Multiset E)
    (partition : ordinary + auxiliary = (cs.map Circuit.edges).sum) (s : X → Bool) :
    slack A ordinary s (fun _ => false) % 2 = slack A auxiliary s (fun _ => false) % 2 := by
  have also (ls : List (Circuit A)) : Even (slack A (ls.map Circuit.edges).sum s (fun _ => false)) := by
    induction ls with
    | nil => exact ⟨0,by simp [slack]⟩
    | cons c ls ih =>
      obtain ⟨i,hi⟩ := FourLabel.circuit_even A c s
      obtain ⟨j,hj⟩ := ih
      refine ⟨i+j,?_⟩
      simp only [List.map_cons,List.sum_cons,slack,Multiset.map_add,Multiset.sum_add] at hi hj ⊢
      omega
  obtain ⟨i,hi⟩ := also cs
  rw [← partition] at hi
  simp only [slack,Multiset.map_add,Multiset.sum_add] at hi ⊢
  omega

def Realizes (A : System X P E) (real : Finset E) (cs : T → Circuit A) (paint : T → C)
    (edgeColor : real → C) : Prop :=
  (∀ i (e : real), e.val ∈ (cs i).edges → edgeColor e = paint i) ∧
  ∀ (e f : real) (p : Port X P), Hits A p e.val → Hits A p f.val → edgeColor e = edgeColor f → e = f

/-- The two-type conclusion directly on a native circuit decomposition.
Each one-type circuit is identified by an actual auxiliary edge. The
size and conflict bounds used for Hall follow from the five-label
support and the degrees of the original real-edge inventory. -/
theorem native_two [Fintype X] {B L R N : Type*} [Fintype B] [Fintype L] [Fintype R] [Fintype N] [Fintype C]
    (A : System X P E) (real : Finset E) (cs : Pieces B L R N → Circuit A)
    (cover : ∀ e ∈ real, ∃ i, e ∈ (cs i).edges)
    (unique : ∀ i j e, e ∈ (cs i).edges → e ∈ (cs j).edges → i = j)
    (five : Fintype.card X ≤ 5)
    (auxL : ∀ i : L, ∃ e ∈ (cs (firstType (.inr i))).edges, e ∉ real)
    (auxR : ∀ i : R, ∃ e ∈ (cs (secondType (.inr i))).edges, e ∉ real)
    (d : ℕ) (degree : ∀ p, (real.filter (Hits A p)).card ≤ d)
    (types : Fintype.card B + Fintype.card L = Fintype.card C)
    (equal : Fintype.card L = Fintype.card R) (hall : 16*d ≤ Fintype.card L) (room : 10*d < Fintype.card C) :
    ∃ (paint : Pieces B L R N → C) (edgeColor : real → C), Realizes A real cs paint edgeColor ∧
      Function.Bijective (paint ∘ firstType) ∧ Function.Bijective (paint ∘ secondType) := by
  classical
  let foot i := footprint A real (cs i)
  have small (i) (used : ∃ e ∈ (cs i).edges, e ∉ real) : (foot i).card ≤ 8 := by
    obtain ⟨e,he,aux⟩ := used
    exact footprint_eight A real (cs i) five he aux
  obtain ⟨paint,h,h₁,h₂⟩ := color_two foot d types equal hall (fun i => small _ (auxL i))
    (fun i => small _ (auxR i)) (fun n => footprint_ten A real (cs (.inr n)) five)
    (fun p => by
      convert! (footprint_degree A real cs unique p).trans (degree p) using 1
      congr 1; ext i; simp [foot]) room
  obtain ⟨edgeColor,assign,legal⟩ := realize_edges A real cs cover unique paint h
  exact ⟨paint,edgeColor,⟨assign,legal⟩,h₁,h₂⟩

theorem native_single [Fintype X] {S N : Type*} [Fintype S] [Fintype N] [Fintype C]
    (A : System X P E) (real : Finset E) (cs : S ⊕ N → Circuit A) (presets : S ↪ C)
    (cover : ∀ e ∈ real, ∃ i, e ∈ (cs i).edges)
    (unique : ∀ i j e, e ∈ (cs i).edges → e ∈ (cs j).edges → i = j)
    (five : Fintype.card X ≤ 5) (d : ℕ) (degree : ∀ p, (real.filter (Hits A p)).card ≤ d)
    (room : 10*d < Fintype.card C) :
    ∃ (paint : S ⊕ N → C) (edgeColor : real → C), Realizes A real cs paint edgeColor ∧
      ∀ i, paint (.inl i) = presets i := by
  classical
  obtain ⟨paint,fixed,h⟩ := color_single (fun i => footprint A real (cs i)) presets d
    (fun p => by
      convert! (footprint_degree A real cs unique p).trans (degree p) using 1
      congr 1; ext i; simp)
    (fun i => footprint_ten A real (cs (.inr i)) five) room
  obtain ⟨edgeColor,assign,legal⟩ := realize_edges A real cs cover unique paint h
  exact ⟨paint,edgeColor,⟨assign,legal⟩,fixed⟩

end Actual

end Overfull.ColorCircuits
