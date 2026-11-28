import Overfull.Corollaries
import Overfull.V60Main

/-! The single-apex weighted reduction in the manuscript's odd-cut detection
corollary. A minimum-cut oracle answer is decoded into an overfull-set
witness or a proof that none exists. -/
namespace Overfull.OddCutDetection
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A shore of the augmented graph specifies its original vertices and
which side contains the single extra vertex. -/
structure Shore (V : Type*) where
  vertices : Finset V
  apex : Bool

def Shore.contains (Q : Shore V) : Option V → Prop
  | none => Q.apex=true
  | some v => v∈Q.vertices

def Shore.ofSet (A : Finset (Option V)) : Shore V :=
  ⟨univ.filter (fun v => some v∈A),decide (none∈A)⟩

theorem Shore.ofSet_contains (A : Finset (Option V)) (v : Option V) :
    (Shore.ofSet A).contains v ↔ v∈A := by cases v <;> simp [Shore.ofSet,Shore.contains]

def Shore.asSet (Q : Shore V) : Finset (Option V) :=
  if Q.apex then insert none (Q.vertices.map Function.Embedding.some) else Q.vertices.map Function.Embedding.some

omit [Fintype V] in
theorem Shore.mem_asSet (Q : Shore V) (u : Option V) : u∈Q.asSet ↔ Q.contains u := by
  cases u <;> cases h : Q.apex <;> simp [Shore.asSet,Shore.contains,h,Finset.mem_map]

omit [Fintype V] in
theorem Shore.asSet_card (Q : Shore V) : Q.asSet.card=Q.vertices.card+(if Q.apex then 1 else 0) := by
  cases h : Q.apex <;> simp [Shore.asSet,h,Finset.mem_map]

def Shore.normal (Q : Shore V) : Finset V := if Q.apex then Q.verticesᶜ else Q.vertices

def terminals : Shore V := ⟨univ,decide (Odd (Fintype.card V))⟩

def intersectionCount (Q P : Shore V) : ℕ :=
  (Q.vertices ∩ P.vertices).card + if Q.apex && P.apex then 1 else 0

omit [Fintype V] in
theorem intersection_count_eq (Q P : Shore V) : intersectionCount Q P=(Q.asSet ∩ P.asSet).card := by
  let A : Shore V := ⟨Q.vertices ∩ P.vertices,Q.apex && P.apex⟩
  have sides : Q.asSet ∩ P.asSet=A.asSet := by
    ext u
    cases u <;> simp [Shore.mem_asSet,Shore.contains,A]
  rw [sides,Shore.asSet_card]
  rfl

def TOdd (Q : Shore V) : Prop := Odd (intersectionCount Q terminals)

theorem terminals_even : Even (intersectionCount (terminals : Shore V) terminals) := by
  by_cases odd : Odd (Fintype.card V) <;> simp [intersectionCount,terminals,odd,Nat.even_iff]
  simp only [Nat.odd_iff] at odd
  omega

theorem tOdd_iff (Q : Shore V) : TOdd Q ↔ Odd Q.normal.card := by
  obtain ⟨X,h⟩ := Q
  have bound := card_le_univ X
  cases h <;> by_cases odd : Odd (Fintype.card V) <;>
    simp [TOdd,intersectionCount,terminals,Shore.normal,odd,card_compl,Nat.odd_iff] <;>
    simp only [Nat.odd_iff] at odd <;> omega

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Original edges and the new edge from each original vertex to the apex. -/
def edges : Finset (Sym2 V ⊕ V) := G.edgeFinset.disjSum univ

def ends : Sym2 V ⊕ V → Sym2 (Option V)
  | .inl e => e.map some
  | .inr v => s(none,some v)

omit [Fintype V] [DecidableEq V] in
theorem ends_injective : Function.Injective (ends (V:=V)) := by
  have off (e : Sym2 V) : none∉ends (.inl e) := by
    induction e using Sym2.inductionOn with
    | _ u v => simp [ends,Sym2.mem_iff]
  have on (v : V) : none∈ends (.inr v) := by simp [ends,Sym2.mem_iff]
  rintro (e|v) (f|w) eq
  · exact congrArg Sum.inl (Sym2.map.injective (Option.some_injective V) eq)
  · exact (off e (eq ▸ on w)).elim
  · exact (off f (eq ▸ on v)).elim
  · have same := Sym2.eq_iff.mp eq
    simpa using same

def weight (k : ℕ) : Sym2 V ⊕ V → ℕ
  | .inl _ => 1
  | .inr v => k-G.degree v

omit [DecidableEq V] in
theorem input_sizes : Fintype.card (Option V)=Fintype.card V+1 ∧
    (edges G).card=G.edgeFinset.card+Fintype.card V := by simp [edges,Fintype.card_option]

omit [DecidableEq V] in
theorem weight_le {k : ℕ} (pos : 0<k) (e : Sym2 V ⊕ V) : weight G k e≤k := by
  cases e <;> simp [weight]
  omega

omit [DecidableEq V] in
/-- Binary capacity fields use at most one plus the binary logarithm of
`k` per edge, counting a single bit for zero. -/
theorem capacity_bits {k : ℕ} (pos : 0<k) :
    ∑ e∈edges G, ((weight G k e).log2+1) ≤
      (G.edgeFinset.card+Fintype.card V)*(k.log2+1) := by
  calc
    _ ≤ ∑ _e∈edges G, (k.log2+1) := by
      apply sum_le_sum
      intro e _
      by_cases z : weight G k e=0
      · simp [z]
      · exact Nat.add_le_add_right
          ((Nat.le_log2 pos.ne').mpr ((Nat.log2_self_le z).trans (weight_le G pos e))) 1
    _ = _ := by simp [(input_sizes G).2]

def crossingEdges (Q : Shore V) : Finset (Sym2 V ⊕ V) :=
  (graphCutEdges G Q.vertices).disjSum Q.normal

def separated (Q : Shore V) (e : Sym2 (Option V)) : Prop :=
  ∃ u v, e=s(u,v) ∧ Q.contains u ∧ ¬Q.contains v

omit [Fintype V] [DecidableEq V] in
private theorem separated_pair (Q : Shore V) (a b : Option V) : separated Q s(a,b) ↔
    (Q.contains a ∧ ¬Q.contains b) ∨ (Q.contains b ∧ ¬Q.contains a) := by
  constructor
  · rintro ⟨u,v,eq,inside,out⟩
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨inside,out⟩
    · exact Or.inr ⟨inside,out⟩
  · rintro (⟨ina,out⟩|⟨inb,out⟩)
    · exact ⟨a,b,rfl,ina,out⟩
    · exact ⟨b,a,Sym2.eq_swap ..,inb,out⟩

theorem crossing_iff (Q : Shore V) (e : Sym2 V ⊕ V) :
    e∈crossingEdges G Q ↔ e∈edges G ∧ separated Q (ends e) := by
  obtain ⟨X,h⟩ := Q
  cases e with
  | inl uv =>
    induction uv using Sym2.inductionOn with
    | _ u v =>
      by_cases hu : u∈X <;> by_cases hv : v∈X <;>
        simp [crossingEdges,edges,ends,Sym2.map_mk,separated_pair,Shore.contains,
          graphCutEdges,Sym2.toFinset_mk_eq,Finset.insert_subset_iff,hu,hv]
  | inr v =>
    cases h <;> by_cases hv : v∈X <;>
      simp [crossingEdges,edges,ends,separated_pair,Shore.contains,Shore.normal,hv]

def capacity (k : ℕ) (Q : Shore V) : ℕ := ∑ e∈crossingEdges G Q, weight G k e

private theorem complement_cut (X : Finset V) : graphCutEdges G Xᶜ=graphCutEdges G X := by
  ext e
  simp [graphCutEdges,and_comm]

theorem capacity_formula (k : ℕ) (Q : Shore V) :
    capacity G k Q=(graphCutEdges G Q.normal).card+∑ v∈Q.normal, (k-G.degree v) := by
  obtain ⟨X,h⟩ := Q
  cases h <;> simp [capacity,crossingEdges,Finset.sum_disjSum,Shore.normal,weight,complement_cut]

theorem capacity_identity {k : ℕ} (hd : G.maxDegree≤k) (Q : Shore V) :
    capacity G k Q + 2*inducedEdgeCount G Q.normal = k*Q.normal.card := by
  let X := Q.normal
  have degrees (v : V) : G.degree v≤k := (G.degree_le_maxDegree v).trans hd
  have ends := Cuts.sum_degree (graphEdgeEnds G) X
  simp only [graphEdgeEnds_degree,graphEdgeEnds_cutSize,graphEdgeEnds_internal] at ends
  have inc : (∑ v∈X, G.degree v) = (graphCutEdges G X).card+2*inducedEdgeCount G X := by exact_mod_cast ends
  have deficit : (∑ v∈X, (k-G.degree v))+(∑ v∈X, G.degree v)=k*X.card := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ _v∈X, k := sum_congr rfl (fun v _ => Nat.sub_add_cancel (degrees v))
      _ = _ := by simp [Nat.mul_comm]
  rw [capacity_formula]
  change (graphCutEdges G X).card+(∑ v∈X, (k-G.degree v))+2*inducedEdgeCount G X=k*X.card
  omega

theorem overfull_iff {k : ℕ} (hd : G.maxDegree≤k) {Q : Shore V} (odd : TOdd Q) :
    k*(Q.normal.card/2) < inducedEdgeCount G Q.normal ↔ capacity G k Q<k := by
  have size : Q.normal.card=2*(Q.normal.card/2)+1 := by
    have := Nat.odd_iff.mp ((tOdd_iff Q).mp odd)
    omega
  have id := capacity_identity G hd Q
  conv_rhs at id => rw [size,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm k 2]
  omega

/-- Specification of an answer to the minimum T-odd cut query. -/
def MinimumAnswer (k : ℕ) : Option (Shore V) → Prop
  | none => ∀ Q : Shore V, ¬TOdd Q
  | some Q => TOdd Q ∧ ∀ P, TOdd P → capacity G k Q≤capacity G k P

def decode (k : ℕ) : Option (Shore V) → Option (Finset V)
  | none => none
  | some Q => if capacity G k Q<k then some Q.normal else none

theorem decode_correct {k : ℕ} (hd : G.maxDegree≤k) (answer : Option (Shore V))
    (valid : MinimumAnswer G k answer) :
    match decode G k answer with
    | none => NoOddOverfull G k
    | some X => Odd X.card ∧ k*(X.card/2) < inducedEdgeCount G X := by
  have canonical (X : Finset V) (odd : Odd X.card) : TOdd (⟨X,false⟩ : Shore V) := (tOdd_iff _).mpr odd
  cases answer with
  | none => exact fun X odd => (valid ⟨X,false⟩ (canonical X odd)).elim
  | some Q =>
    obtain ⟨odd,minimal⟩ := valid
    by_cases small : capacity G k Q<k
    · simpa [decode,small] using And.intro ((tOdd_iff Q).mp odd) ((overfull_iff G hd odd).mpr small)
    · simp only [decode,ite_eq_right small]
      intro X parity
      by_contra! over
      have below := (overfull_iff G hd (canonical X parity)).mp over
      exact small ((minimal _ (canonical X parity)).trans_lt below)

/-- The value of the chromatic index in Theorem 1.1's degree range,
obtained from a correct answer to the single minimum-cut query. -/
theorem chromatic_index_from_cut :
    ∃ n₀ : ℕ, 0<n₀ ∧ ∀ n≥n₀, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2*((n-1)/8)≤G.maxDegree → ∀ answer, MinimumAnswer G G.maxDegree answer →
        match decode G G.maxDegree answer with
        | none => G.lineGraph.chromaticNumber=G.maxDegree
        | some _ => G.lineGraph.chromaticNumber=(G.maxDegree : ℕ∞)+1 := by
  obtain ⟨n₀,pos,characterize⟩ := v60_general
  refine ⟨n₀,pos,?_⟩
  intro n hn G _ threshold answer valid
  have correct := decode_correct G le_rfl answer valid
  cases got : decode G G.maxDegree answer with
  | none =>
    rw [got] at correct
    exact (characterize n hn G threshold).mpr ((noOverfull_iff_noOddOverfull G _ le_rfl).mpr correct)
  | some X =>
    rw [got] at correct
    apply SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
    exact ⟨LeanPool.Vizing.lineGraph_colorable G, fun colored =>
      (Nat.not_le_of_lt correct.2) (inducedEdgeCount_le_of_colorable colored X)⟩

end Overfull.OddCutDetection
