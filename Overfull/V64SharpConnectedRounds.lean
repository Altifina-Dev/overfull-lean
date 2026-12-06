import Overfull.V64SharpRounds
import Overfull.V64ApplicationsCritical

/-! The two distinct rotations 0 and 1 already connect the punctured block.
The round selection can also preserve a pair of full multiplicity. -/

namespace Overfull.V64.SharpRounds

open Finset ReplacementGadget
open scoped Classical

variable {k r : ℕ} (P : Finset (Round k r))

private noncomputable def puncture (k : ℕ) : Finset (Vertex k) :=
  @Finset.erase (Vertex k) (fun _ _ => Classical.propDecidable _) univ none

private noncomputable def point (x : Core k) : ↥(puncture k) :=
  ⟨some x, by simp [puncture]⟩

private theorem kept_edge {x y : Core k} {e : Labels P}
    (joins : (graph P).Joins (some x) (some y) e) :
    ∃ f, ((graph P).vertexDeletion none).Joins (point x) (point y) f := by
  have inside : e ∈ (graph P).inducedEdges (puncture k) := by
    rw [Multigraph.mem_inducedEdges]
    rcases joins with h | h <;> rw [h] <;> simp [puncture]
  refine ⟨⟨e,inside⟩, ?_⟩
  rcases joins with h | h
  · exact Or.inl (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
  · exact Or.inr (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))

private theorem closed_at_join {V E : Type*} [Fintype E] {G : Multigraph V E} {X : Finset V}
    (no : ¬ ∃ e, G.Crosses X e) {u v : V} {e : E} (h : G.Joins u v e) (hu : u ∈ X) :
    v ∈ X := by
  by_contra hv
  apply no
  refine ⟨e, ⟨u, hu, ?_⟩, ?_⟩
  · rcases h with h | h <;> simp [Multigraph.Incident, h]
  · rw [Multigraph.mem_inducedEdges]
    rcases h with h | h <;> simp [h, hv]

/-- Every vertex and its reflections in the two chosen rounds lie on the
same side of any cut with no crossing edge. Their composition adds two. -/
theorem deletionConnected {a b : Fin r} (zeroRound : (0,a) ∈ P) (oneRound : (1,b) ∈ P) :
    ((graph P).vertexDeletion none).Connected := by
  classical
  refine ⟨⟨point 0⟩, ?_⟩
  intro X nonempty proper
  by_contra no
  have reflect (i : Core k) (t : Fin r) (roundIn : (i,t) ∈ P) (x : Core k)
      (hx : point x ∈ X) : point (2*i-x) ∈ X := by
    by_cases fixed : 2*i-x = x
    · simpa only [fixed] using hx
    have diff : x ≠ i := by
      intro same
      apply fixed
      rw [same]
      ring
    have mid : round (some x) (some (2*i-x)) = i := by
      simpa [mate, diff] using round_mate i (some x)
    obtain ⟨e,h⟩ := exists_join P roundIn (fun eq => fixed (Option.some.inj eq).symm) mid
    obtain ⟨f, hf⟩ := kept_edge P h
    exact closed_at_join no hf hx
  have advance (x : Core k) (hx : point x ∈ X) : point (x+2) ∈ X := by
    have step := reflect 1 b oneRound (2*0-x) (reflect 0 a zeroRound x hx)
    rwa [show (2*(1 : Core k) - (2*0-x)) = x+2 by ring] at step
  have allFrom (x : Core k) (hx : point x ∈ X) (y : Core k) : point y ∈ X := by
    have iter (n : ℕ) : point (x + (n : Core k)*2) ∈ X := by
      induction n with
      | zero => simpa using hx
      | succ n ih =>
        have step : x + ((n+1 : ℕ) : Core k)*2 = (x+(n : Core k)*2)+2 := by
          push_cast
          ring
        rw [step]
        exact advance _ ih
    let m : Core k := ((k : Core k)+1)*(y-x)
    have target := iter m.val
    have modZero := ZMod.natCast_self (2*k+1)
    push_cast at modZero
    have twice : 2*((k : Core k)+1) = 1 := by linear_combination modZero
    have finish : x + m*2 = y := by
      dsimp [m]
      linear_combination (y-x)*twice
    rwa [ZMod.natCast_zmod_val, finish] at target
  obtain ⟨⟨z,hz⟩, hx⟩ := nonempty
  have noNone : none ∉ puncture k := by simp [puncture]
  cases z with
  | none => exact noNone hz
  | some x =>
    apply proper
    apply eq_univ_of_forall
    rintro ⟨z,hz⟩
    cases z with
    | none => exact (noNone hz).elim
    | some y => exact allFrom x hx y

/-- Select exactly D copies, retaining both connecting rounds and, when
r < D, all the copies of round zero. The full pair avoids the deleted vertex. -/
theorem gadget {D r k : ℕ} (hr : 0 < r) (lower : 3 ≤ D)
    (capacity : D ≤ r * (2*k+1)) :
    ∃ P : Finset (Round k r), P.card = D ∧ (graph P).Regular D ∧
      (graph P).OneFactorization D ∧ (graph P).MultiplicityLE r ∧
      ((graph P).vertexDeletion none).Connected ∧
      (r < D → 0 < k → ∃ x y : Core k, x ≠ y ∧
        (graph P).multiplicity (some x) (some y) = r) := by
  classical
  let t : Fin r := ⟨0, hr⟩
  let zeroCopies : Finset (Round k r) := if r < D then {0} ×ˢ univ else {(0,t)}
  let needed := insert ((1 : Core k),t) zeroCopies
  have fits : needed.card ≤ D := by
    apply (card_insert_le ((1 : Core k), t) zeroCopies).trans
    by_cases h : r < D
    · simp [zeroCopies, h]
    · simpa [zeroCopies, h] using (show 2 ≤ D by omega)
  have room : D ≤ (univ : Finset (Round k r)).card := by
    simpa [Round, Fintype.card_prod, ReplacementGadget.Core, ZMod.card, Nat.mul_comm] using capacity
  obtain ⟨P, keep, _, size⟩ := exists_subsuperset_card_eq (subset_univ needed) fits room
  have zero : ((0 : Core k),t) ∈ P := by
    apply keep
    by_cases h : r < D <;> simp [needed, zeroCopies, h]
  have one : ((1 : Core k),t) ∈ P := keep (mem_insert_self ..)
  refine ⟨P, size, size ▸ regular P, size ▸ factorization P, multiplicityLE P,
    deletionConnected P zero one, ?_⟩
  intro strict many
  let _ : Fact (1 < 2*k+1) := ⟨by omega⟩
  have nz : (1 : Core k) ≠ 0 := one_ne_zero
  have formula : mate (0 : Core k) (some 1) = some (2*0-1) := by simp [mate,nz]
  have ne : (1 : Core k) ≠ 2*0-1 := by
    exact fun eq => mate_ne (0 : Core k) (some 1) (formula.trans (congrArg some eq.symm))
  have mid : round (some (1 : Core k)) (some (2*0-1)) = 0 := by
    rw [← formula]
    exact round_mate 0 _
  refine ⟨1, 2*0-1, ne, full_pair P ?_ (fun he => ne (Option.some.inj he)) mid⟩
  intro a
  apply keep
  simp [needed, zeroCopies, strict]

end Overfull.V64.SharpRounds
