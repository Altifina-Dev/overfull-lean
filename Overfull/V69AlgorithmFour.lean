import Overfull.V69AlgorithmNine

/-! Deterministic selection of four disjoint shores and the scan over
the possible ninth vertices in the proof of Theorem 13.1(1). -/

namespace Overfull.V69.Algorithm

open Finset Overfull.V64 Overfull.V64.Multigraph

variable {n : ℕ}

def fourTuples (pool : Finset (Finset (Fin n))) :=
  (Fintype.piFinset (fun _ : Fin 4 => pool)).filter fun X => ∀ i j, i ≠ j → Disjoint (X i) (X j)

private def tupleKey (X : Fin 4 → Finset (Fin n)) : List (List Bool) :=
  List.ofFn fun i => List.ofFn fun v : Fin n => decide (v ∈ X i)

@[instance_reducible] private def tupleOrder (n : ℕ) : LinearOrder (Fin 4 → Finset (Fin n)) :=
  LinearOrder.lift' tupleKey (by
    intro X Y eq
    have rows := List.ofFn_injective eq
    funext i
    ext v
    exact decide_eq_decide.mp (congrFun (List.ofFn_injective (congrFun rows i)) v))

def chooseFour (pool : Finset (Finset (Fin n))) : Option (Fin 4 → Finset (Fin n)) :=
  letI := tupleOrder n
  let T := fourTuples pool
  if h : T.Nonempty then some (T.min' h) else none

theorem chooseFour_none {pool : Finset (Finset (Fin n))} (h : chooseFour pool = none) :
    ¬ (fourTuples pool).Nonempty := by
  intro present
  simp [chooseFour,present] at h

theorem chooseFour_some {pool : Finset (Finset (Fin n))} {X : Fin 4 → Finset (Fin n)}
    (h : chooseFour pool = some X) : X ∈ fourTuples pool := by
  simp only [chooseFour] at h
  split at h
  · obtain rfl := Option.some.inj h
    let _ := tupleOrder n
    exact min'_mem ..
  · contradiction

def ninthCandidates (μ : Sym2 (Fin n) → ℕ) (D r : ℕ) (X : Fin 4 → Finset (Fin n)) :=
  let B := univ.biUnion X
  let C := firstFour (heavy μ r B)
  (B ∪ C)ᶜ.filter fun v => nineReject μ D X (insert v C) = true

def largeDecision (μ : Sym2 (Fin n) → ℕ) (D r : ℕ) (pool : Finset (Finset (Fin n))) : Bool :=
  match chooseFour pool with
  | none => true
  | some X => if (heavy μ r (univ.biUnion X)).card < 4 then true
    else decide (ninthCandidates μ D r X = ∅)

theorem fourTuples_budget {pool : Finset (Finset (Fin n))} (count : pool.card ≤ 64*n^2) :
    (Fintype.piFinset (fun _ : Fin 4 => pool)).card ≤ 64^4*n^8 := by
  rw [Fintype.card_piFinset_const]
  calc _ ≤ (64*n^2)^4 := Nat.pow_le_pow_left count _
       _ = _ := by ring

theorem ninthCandidates_budget (μ : Sym2 (Fin n) → ℕ) (r : ℕ) (X : Fin 4 → Finset (Fin n)) :
    let B := univ.biUnion X
    let C := firstFour (heavy μ r B)
    (B ∪ C)ᶜ.card ≤ n := by
  intro B C
  simpa using (B ∪ C)ᶜ.card_le_univ

variable {E : Type*} [Fintype E] {G : Multigraph (Fin n) E}
variable {μ : Sym2 (Fin n) → ℕ} (weights : ∀ p, μ p = (G.bundle p).card)

include weights
theorem largeDecision_iff {D r : ℕ} (feasible : G.Feasible D) (cap : G.MultiplicityLE r) (room : 70*r < D)
    (structural : ¬ G.Colorable D → G.GeneralStructure D) (pool : Finset (Finset (Fin n)))
    (listed : ∀ X, X ∈ pool ↔ 3 ≤ X.card ∧ G.Tight D X) : largeDecision μ D r pool ↔ G.Colorable D := by
  classical
  have tuples (X : Fin 4 → Finset (Fin n)) : X ∈ fourTuples pool ↔ G.TightFamily D X := by
    simp only [fourTuples,mem_filter,Fintype.mem_piFinset,listed,TightFamily]
  cases found : chooseFour pool with
  | none =>
    simp only [largeDecision,found,true_iff]
    by_contra bad
    obtain ⟨X,hX⟩ := (structural bad).1
    exact chooseFour_none found ⟨X,(tuples X).mpr hX⟩
  | some X =>
    have family := (tuples X).mp (chooseFour_some found)
    by_cases col : G.Colorable D
    · simp only [largeDecision,found,col,iff_true]
      have empty : ninthCandidates μ D r X = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun _ h => nineReject_sound weights family (mem_filter.mp h).2 col
      simp [empty]
    · obtain ⟨S,hS⟩ := G.exists_minimalObstruction col
      have desc := ((structural col).2 X family S).mp hS
      have count := four_heavy weights feasible cap room family desc
      obtain ⟨v,out,sets⟩ := obstruction_last_vertex weights feasible cap room family desc
      have fail := nineReject_complete weights family desc
      rw [sets] at fail
      have witness : v ∈ ninthCandidates μ D r X := mem_filter.mpr ⟨mem_compl.mpr out,fail⟩
      have nonempty : ninthCandidates μ D r X ≠ ∅ := ne_empty_of_mem witness
      simp [largeDecision,found,not_lt.mpr count,nonempty,col]

end Overfull.V69.Algorithm
