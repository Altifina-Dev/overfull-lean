import Overfull.FiveCrossingGraph

/-! Adjustment of the boundary targets after grouping the old parts
and assigning the exceptional vertices. The same calculation applies
to the degree sum and the covered vertices of a single color class. -/

namespace Overfull.BoundaryCrossing

open Finset SimpleGraph
open scoped Classical

variable {V B L : Type*} [Fintype V] [Fintype B]
    (old : V→Option B) (component : B→L) (lab : V→L)

noncomputable def originalPart (b : B) : Finset V := univ.filter fun v => old v=some b
noncomputable def exceptions (s : L→Bool) : Finset V := (portion lab s).filter fun v => old v=none
noncomputable def groups (s : L→Bool) : Finset B := univ.filter fun b => s (component b)=true
noncomputable def unionParts (T : Finset V) (I : Finset B) : Finset V :=
  T ∪ univ.filter fun v => ∃ b∈I, old v=some b

noncomputable def target (p : B→ℕ) (s : L→Bool) : ℕ :=
  (exceptions old lab s).card+∑ b∈groups component s, p b

variable (fixed : ∀ v b, old v=some b → lab v=component b)

include fixed in
theorem assigned_union (s : L→Bool) :
    unionParts old (exceptions old lab s) (groups component s)=portion lab s := by
  classical
  ext v
  cases h : old v with
  | none => simp [unionParts,exceptions,groups,h]
  | some b => simp [unionParts,exceptions,groups,portion,h,fixed v b h]

private theorem sum_mod {I : Type*} (S : Finset I) (a b : I→ℕ)
    (each : ∀ i∈S,a i%2=b i%2) : (∑ i∈S,a i)%2=(∑ i∈S,b i)%2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    have eq := each x (mem_insert_self ..)
    have rest := ih (fun i hi => each i (mem_insert_of_mem hi))
    rw [sum_insert hx,sum_insert hx,Nat.add_mod,Nat.add_mod (b x),eq,rest]

include fixed in
theorem assigned_mass (p : B→ℕ) (s : L→Bool) (w : V→ℕ) (h : ℕ)
    (atU : ∀ v, old v=none → w v%2=h%2)
    (atPart : ∀ b, (∑ v∈originalPart old b,w v)%2=(h*p b)%2) :
    (∑ v∈portion lab s,w v)%2=(h*target old component lab p s)%2 := by
  classical
  let W := portion lab s
  let T := exceptions old lab s
  let I := groups component s
  have fiber (b : B) : W.filter (fun v=>old v=some b)=if b∈I then originalPart old b else ∅ := by
    ext v
    by_cases hv : old v=some b
    · by_cases hb : b∈I
      · have active : s (component b)=true := (mem_filter.mp hb).2
        simp [W,portion,originalPart,hv,hb,fixed v b hv,active]
      · have inactive : s (component b)≠true := fun h => hb (mem_filter.mpr ⟨mem_univ _,h⟩)
        simp [W,portion,hv,hb,fixed v b hv,inactive]
    · by_cases hb : b∈I <;> simp [originalPart,hb,hv]
  have partSum : ∑ v∈W,w v = (∑ v∈T,w v)+∑ b∈I, ∑ v∈originalPart old b,w v := by
    have eq := sum_fiberwise W old w
    rw [Fintype.sum_option] at eq
    rw [←eq]
    change (∑ v∈T,w v)+_ = _
    apply congrArg ((∑ v∈T,w v)+·)
    have restrict : (∑ b∈I, ∑ v∈originalPart old b,w v) =
        ∑ b : B, if b∈I then ∑ v∈originalPart old b,w v else 0 := by
      rw [←sum_filter]; simp
    rw [restrict]
    apply sum_congr rfl; intro b _
    rw [fiber]
    by_cases active : b∈I <;> simp [active]
  have outside := sum_mod T w (fun _=>h) (fun v hv => atU v (mem_filter.mp hv).2)
  have original := sum_mod I (fun b=>∑ v∈originalPart old b,w v) (fun b=>h*p b) (fun b _=>atPart b)
  change (∑ v∈W,w v)%2=(h*(T.card+∑ b∈I,p b))%2
  rw [partSum,Nat.mul_add,Nat.add_mod,Nat.add_mod (h*T.card),outside,original]
  simp [Finset.mul_sum,Nat.mul_comm h T.card]

include fixed in
theorem assigned_degree_parity [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]
    (p : B→ℕ) (d : ℕ) (atU : ∀ v,old v=none → J.degree v=d)
    (atPart : ∀ b,(∑ v∈originalPart old b,J.degree v)%2=(d*p b)%2) (s : L→Bool) :
    (graphCutEdges J (portion lab s)).card%2=(d*target old component lab p s)%2 := by
  have congr := assigned_mass old component lab fixed p s (fun v=>J.degree v) d (fun v hv=>by rw [atU v hv]) atPart
  have eq := Cuts.sum_degree (graphEdgeEnds J) (portion lab s)
  simp only [graphEdgeEnds_degree,graphEdgeEnds_cutSize] at eq
  have cast : (∑ v∈portion lab s,(J.degree v:ℤ))=((∑ v∈portion lab s,J.degree v : ℕ):ℤ) := by simp
  rw [cast] at eq
  omega

include fixed in
theorem assigned_cut_tests [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj] (p : B→ℕ) (d : ℕ)
    (cuts : ∀ (T : Finset V) (I : Finset B), (∀ v∈T,old v=none) →
      let S := unionParts old T I
      let B := graphCutEdges J S
      ((T.card+∑ b∈I,p b)%2=1 → d≤B.card) ∧
      ((T.card+∑ b∈I,p b)%2=0 → ∀ v,2*(B.filter (fun e=>v∈e)).card≤B.card)) (s : L→Bool) :
    let B := graphCutEdges J (portion lab s)
    (target old component lab p s%2=1 → d≤B.card) ∧
      (target old component lab p s%2=0 → ∀ v,2*(B.filter (fun e=>v∈e)).card≤B.card) := by
  have h := cuts (exceptions old lab s) (groups component s) (fun v hv => (mem_filter.mp hv).2)
  dsimp only at h
  rw [assigned_union old component lab fixed] at h
  exact h

end Overfull.BoundaryCrossing
