import Overfull.V69LowCutCount

/-! The prefix enumeration in Lemma 13.2. The second component records
one query for each tested partial assignment with a nonempty right side.
A query specifies the two sets to contract to terminals. -/

namespace Overfull.V69.LowCut

open Finset Overfull.V64

variable {V : Type*} [DecidableEq V]

def children (rows : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  rows.biUnion (fun S => {S,insert v S})

def visited (v₀ : V) (vs : List V) := insert v₀ vs.toFinset

/-- Process the given ordering from right to left. The empty right side
always extends to the trivial cut. -/
def enumerate (minCut : Finset V → Finset V → ℕ) (D : ℕ) (v₀ : V) :
    List V → Finset (Finset V) × ℕ
  | [] => ({{v₀}},0)
  | v :: tail =>
    let prev := enumerate minCut D v₀ tail
    let A := visited v₀ (v :: tail)
    let choices := children prev.1 v
    let tested := choices.filter (fun S => (A \ S).Nonempty)
    (choices.filter (fun S => if (A \ S).Nonempty then minCut S (A \ S) ≤ D else True),
      prev.2 + tested.card)

open scoped Classical

private theorem children_bound (rows : Finset (Finset V)) (v : V) :
    (children rows v).card ≤ 2*rows.card := calc
  _ ≤ ∑ S ∈ rows, ({S,insert v S} : Finset (Finset V)).card := card_biUnion_le
  _ ≤ ∑ _S ∈ rows, 2 := sum_le_sum (fun _ _ => card_le_two)
  _ = _ := by simp [Nat.mul_comm]

private theorem restrict_insert (v : V) (A X : Finset V) :
    X ∩ insert v A = if v ∈ X then insert v (X ∩ A) else X ∩ A := by
  ext u
  by_cases hv : v ∈ X <;> simp only [hv,ite_true,ite_false,mem_insert,mem_inter] <;> grind

variable [Fintype V] {E : Type*} [Fintype E] (G : Multigraph V E)

/-- A minimum cut separating two disjoint nonempty terminal sets. The
first clause is attainment and the second clause is minimality among
all admissible partitions. -/
def MinimumCut (minCut : Finset V → Finset V → ℕ) : Prop :=
  ∀ L R, L.Nonempty → R.Nonempty → Disjoint L R →
    (∃ X, L ⊆ X ∧ Disjoint R X ∧ (G.boundaryEdges X).card = minCut L R) ∧
    ∀ X, L ⊆ X → Disjoint R X → minCut L R ≤ (G.boundaryEdges X).card

noncomputable def solutions (D : ℕ) (v₀ : V) : Finset (Finset V) :=
  univ.filter (fun X => v₀ ∈ X ∧ (G.boundaryEdges X).card ≤ D)

private theorem full_cut (D : ℕ) (v₀ : V) : univ ∈ solutions G D v₀ := by
  simp [solutions,Multigraph.boundaryEdges,Multigraph.crosses_iff_ends]

variable {minCut : Finset V → Finset V → ℕ}

private theorem test_iff (oracle : MinimumCut G minCut) (D : ℕ) (v₀ : V)
    {A S : Finset V} (sub : S ⊆ A) (anchor : v₀ ∈ S) :
    (if (A \ S).Nonempty then minCut S (A \ S) ≤ D else True) ↔
      ∃ X ∈ solutions G D v₀, X ∩ A = S := by
  by_cases two : (A \ S).Nonempty
  · simp only [two,ite_true]
    have rule := oracle S (A \ S) ⟨v₀,anchor⟩ two (by exact disjoint_sdiff_self_right)
    constructor
    · intro ok
      obtain ⟨X,left,right,eq⟩ := rule.1
      refine ⟨X,mem_filter.mpr ⟨mem_univ _,left anchor,eq.trans_le ok⟩,?_⟩
      ext v
      have sep := disjoint_left.mp right
      simp only [mem_inter]
      constructor
      · rintro ⟨hx,ha⟩
        by_contra outside
        exact sep (mem_sdiff.mpr ⟨ha,outside⟩) hx
      · exact fun h => ⟨left h,sub h⟩
    · rintro ⟨X,hx,rfl⟩
      exact (rule.2 X inter_subset_left (by
        apply disjoint_left.mpr
        intro v hv hX
        exact (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨hX,(mem_sdiff.mp hv).1⟩))).trans
          (mem_filter.mp hx).2.2
  · have eq : A = S := le_antisymm (fun v hv => by
        by_contra h
        exact two ⟨v,mem_sdiff.mpr ⟨hv,h⟩⟩) sub
    simp only [two,ite_false,true_iff]
    exact ⟨univ,full_cut G D v₀,by simp [eq]⟩

theorem enumerate_spec (oracle : MinimumCut G minCut) (D : ℕ) (v₀ : V) (vs : List V) :
    (enumerate minCut D v₀ vs).1 = (solutions G D v₀).image (fun X => X ∩ visited v₀ vs) ∧
      (enumerate minCut D v₀ vs).2 ≤ 2*vs.length*(solutions G D v₀).card := by
  induction vs with
  | nil =>
    constructor
    · ext S
      simp only [enumerate,mem_singleton,mem_image]
      constructor
      · rintro rfl
        exact ⟨univ,full_cut G D v₀,by simp [visited]⟩
      · rintro ⟨X,hx,rfl⟩
        have h := (mem_filter.mp hx).2.1
        simp [visited,inter_eq_right.mpr (singleton_subset_iff.mpr h)]
    · simp [enumerate]
  | cons v tail ih =>
    let A := visited v₀ tail
    let P := (enumerate minCut D v₀ tail).1
    have grow : visited v₀ (v::tail) = insert v A := by simp [visited,A,insert_comm]
    have parents (S : Finset V) : S ∈ P ↔ ∃ X ∈ solutions G D v₀, X ∩ A = S := by
      rw [show P = _ from ih.1,mem_image]
    have candidates (S : Finset V) (h : S ∈ children P v) :
        S ⊆ insert v A ∧ v₀ ∈ S := by
      obtain ⟨T,ht,choice⟩ := mem_biUnion.mp h
      obtain ⟨X,hx,rfl⟩ := (parents T).mp ht
      have h₀ : v₀ ∈ X ∩ A := mem_inter.mpr ⟨(mem_filter.mp hx).2.1,by simp [A,visited]⟩
      rcases mem_insert.mp choice with rfl | other
      · exact ⟨inter_subset_right.trans (subset_insert ..),h₀⟩
      · rw [mem_singleton] at other
        subst S
        exact ⟨insert_subset_insert _ inter_subset_right,mem_insert_of_mem h₀⟩
    constructor
    · ext S
      simp only [enumerate,mem_filter,mem_image,grow]
      constructor
      · rintro ⟨h,test⟩
        exact (test_iff G oracle D v₀ (candidates S h).1 (candidates S h).2).mp test
      · rintro ⟨X,hx,rfl⟩
        have candidate : X ∩ insert v A ∈ children P v := by
          apply mem_biUnion.mpr
          refine ⟨X ∩ A,(parents _).mpr ⟨X,hx,rfl⟩,?_⟩
          rw [restrict_insert]
          split <;> simp
        exact ⟨candidate,(test_iff G oracle D v₀ (candidates _ candidate).1
          (candidates _ candidate).2).mpr ⟨X,hx,rfl⟩⟩
    · have hP : P.card ≤ (solutions G D v₀).card := by
        rw [show P = _ from ih.1]
        exact card_image_le
      have child := (children_bound P v).trans (Nat.mul_le_mul_left 2 hP)
      have tested := card_filter_le (children P v) (fun S => (visited v₀ (v::tail) \ S).Nonempty)
      change _ + _ ≤ _
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_mul]
      exact Nat.add_le_add ih.2 (tested.trans child)

end Overfull.V69.LowCut
