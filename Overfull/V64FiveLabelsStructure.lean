import Overfull.V64FiveLabelsRemainder
import Overfull.V64FiveLabelsFourCycles
import Overfull.V64FiveLabelsNoDecomposition
import Overfull.FiveAbsorption
import Overfull.FiveExceptionalSizes

/-! The converse direction of Lemma 4.3 on the five labels `Fin 5` and an
inventory of distinct edges (lines 1759–2034 of the TeX). The remainder `Q`
after the removal of digons and triangles is a sum of alternating
four-cycles and one exceptional system (lines 1956–2004). Restoring a removed
digon or triangle would give a decomposition (lines 2006–2034), so nothing
was removed and `Q` is the whole system. This gives conditions (1)–(3). -/

namespace Overfull.V64.FiveLabels

open Finset ContractCircuit FiveCorners FiveActual
open RepairFive (Edge tail head red touches part)
open scoped Classical
open private mem_bank from Overfull.FiveActual

variable {P E : Type}

/-- In a chart the degree of a label in color `b` is the total multiplicity
of its two classes of color `b`. -/
theorem colorDegree_chart (H : System L P E) (Q : Finset E) (C : Chart H Q)
    (loopless : ∀ e ∈ Q, (H.left e).1 ≠ (H.right e).1) (v : L) (b : Bool) :
    colorDegree H Q.val (pentagonColor C.perm) b (C.perm v) =
      RepairFive.mass C.weight (part v b) := by
  rw [colorDegree_finset, C.partition_sum loopless]
  unfold RepairFive.mass
  apply sum_congr rfl
  intro j _
  have each : ∀ f ∈ C.bank j, colorDegree H {f} (pentagonColor C.perm) b (C.perm v) =
      (if part v b j then 1 else 0 : ℕ) :=
    fun f hf => colorDegree_singleton_of_joins H C.perm ((mem_bank _ _ _ _ _).mp hf).2.2 v b
  rw [sum_congr rfl each]
  cases h : part v b j <;> simp [Chart.weight]

/-- Coarsening the forbidden parts does not change the colors or the labels
of the incidences. -/
theorem alternating_changeParts {V P' Q' E' : Type*} (A : System V P' E') (f : V → P' → Q')
    (col : V → V → Bool) (X : Multiset E') :
    Alternating (FourLabel.changeParts A f) col X ↔ Alternating A col X := Iff.rfl

/-- Circuits compatible with coarsened parts are compatible with the
original parts (lines 1805–1807). -/
theorem lift_circuits {V P' Q' E' : Type*} (A : System V P' E') (f : V → P' → Q')
    (cs : List (Circuit (FourLabel.changeParts A f))) (prop : Multiset E' → Prop)
    (h : ∀ c ∈ cs, prop c.edges) :
    ∃ ds : List (Circuit A), (ds.map Circuit.edges).sum = (cs.map Circuit.edges).sum ∧
      ∀ d ∈ ds, prop d.edges := by
  induction cs with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons c cs ih =>
    obtain ⟨ds, sum, all⟩ := ih (fun d hd => h d (List.mem_cons_of_mem c hd))
    obtain ⟨d, hd⟩ := FourLabel.lift_changed_circuit A f c
    refine ⟨d :: ds, by simp [hd, sum], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | later
    · rw [hd]; exact h c (by simp)
    · exact all x later

/-- Lines 1886–2004. The remainder `Q`: an Eulerian admissible five-label
system without a compatible circuit decomposition from which no compatible
digon or triangle can be removed. Its support is `K_5`, its classes are
colored by two pentagons with equal red and blue degrees, one color at each
label is a single original part, and `Q` is a sum of alternating four-cycles
and an exceptional system. -/
theorem remainder_structure (A : System L P E) (Q : Finset E)
    (loopless : ∀ e ∈ Q, (A.left e).1 ≠ (A.right e).1) (even : EvenCuts A Q.val)
    (adm : Admissible A Q.val) (none : ¬HasDecomposition A Q.val)
    (stop : ¬ShortReducible A Q) :
    ∃ perm : L ≃ L,
      (∀ v u : L, v ≠ u → ∃ e ∈ Q, joins A e v u) ∧
      (∀ v, colorDegree A Q.val (pentagonColor perm) true (perm v) =
        colorDegree A Q.val (pentagonColor perm) false (perm v)) ∧
      (∀ v, ∃ (b : Bool) (p : P), ColorIsPart A Q.val (pentagonColor perm) (perm v) b p) ∧
      ∃ (cs : List (Circuit A)) (R : Finset E),
        (cs.map Circuit.edges).sum + R.val = Q.val ∧
        (∀ c ∈ cs, c.edges.card = 4 ∧ Alternating A (pentagonColor perm) c.edges) ∧
        Nonempty (Exceptional A R) := by
  obtain ⟨C⟩ := chart_of_stop A Q loopless even adm none stop
  have complete := complete_of_no_decomposition A Q loopless even adm none
  have hadm : Admissible (FourLabel.normalized A Q.val) Q.val :=
    FourLabel.normalized_admissible A Q.val loopless adm
  have hnone : ¬HasDecomposition (FourLabel.normalized A Q.val) Q.val :=
    fun h => none (FourLabel.lift_changed_decomposition A _ Q.val h)
  have bal := C.balanced loopless hadm
  refine ⟨C.perm, complete, ?_, ?_, ?_⟩
  · intro v
    have redDeg : colorDegree A Q.val (pentagonColor C.perm) true (C.perm v) = _ :=
      colorDegree_chart (FourLabel.normalized A Q.val) Q C loopless v true
    have blueDeg : colorDegree A Q.val (pentagonColor C.perm) false (C.perm v) = _ :=
      colorDegree_chart (FourLabel.normalized A Q.val) Q C loopless v false
    rw [redDeg, blueDeg]
    exact bal v
  · intro v
    obtain ⟨b, p, h⟩ := designated_part A Q C complete v
    refine ⟨b, p, colorIsPart_of_banks A Q C.perm loopless v b p ?_⟩
    intro j f hf touch
    have inChart : f ∈ C.bank j := by
      obtain ⟨inside, ne, joined⟩ := (mem_bank A Q _ _ f).mp hf
      exact (mem_bank _ Q _ _ f).mpr ⟨inside, ne, joined⟩
    exact h j f inChart touch
  · obtain ⟨n, ε, small, hw⟩ := pair_sums C.weight bal (by
      intro i
      rw [cycleSlack, ← C.physical_slack loopless]
      exact hadm _ _)
    obtain ⟨cs, R, rsub, cover, props, banks⟩ := peel_four_cycles _ Q C n ε hw
    have epsOne : ε = 1 := by
      by_contra ne
      have zero : ε = 0 := by omega
      have empty : R = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨j, hj⟩ := exists_bank (FourLabel.normalized A Q.val) R C.perm he
          (loopless e (rsub he))
        have size := banks j
        rw [zero] at size
        rw [card_eq_zero.mp size] at hj
        exact Finset.notMem_empty e hj
      apply hnone
      refine ⟨cs, ?_⟩
      rw [empty] at cover
      simpa using cover
    obtain ⟨ds, sum, all⟩ := lift_circuits A _ cs
      (fun X => X.card = 4 ∧ Alternating A (pentagonColor C.perm) X) props
    refine ⟨ds, R, by rw [sum]; exact cover, all, ?_⟩
    apply exceptional_of_chart A Q R C rsub complete
    intro j
    have size := banks j
    rw [epsOne] at size
    have same : (actual (FourLabel.normalized A Q.val) R).bank (C.perm (tail j))
        (C.perm (head j)) = (actual A R).bank (C.perm (tail j)) (C.perm (head j)) :=
      coarsen_bank A _ R _ _
    rw [same] at size
    exact size

/-- The converse direction of Lemma 4.3 on the labels `Fin 5` for an
inventory of distinct edges (lines 1759–2034). Without a compatible circuit
decomposition, the pentagon coloring satisfies conditions (1)–(3), and the
system is a sum of alternating four-cycles and one exceptional system. -/
theorem canonical_converse (B : System L P E) (F : Finset E)
    (loopless : ∀ e ∈ F, (B.left e).1 ≠ (B.right e).1) (even : EvenCuts B F.val)
    (adm : Admissible B F.val) (none : ¬HasDecomposition B F.val) :
    ∃ col : L → L → Bool, Conditions B F.val univ col ∧
      ∃ (cs : List (Circuit B)) (R : Finset E),
        (cs.map Circuit.edges).sum + R.val = F.val ∧
        (∀ c ∈ cs, c.edges.card = 4 ∧ Alternating B col c.edges) ∧
        Nonempty (Exceptional B R) := by
  obtain ⟨shorts, Q, sum, small, qe, qa, stop⟩ := peel_short B F even adm
  have qsub : ∀ e ∈ Q, e ∈ F :=
    fun e he => show e ∈ F.val from sum ▸ Multiset.mem_add.mpr (Or.inr he)
  have ql : ∀ e ∈ Q, (B.left e).1 ≠ (B.right e).1 := fun e he => loopless e (qsub e he)
  have qnone : ¬HasDecomposition B Q.val := by
    rintro ⟨ds, hd⟩
    exact none ⟨shorts ++ ds, by rw [List.map_append, List.sum_append, hd]; exact sum⟩
  obtain ⟨perm, complete, balanced, single, cs, R, cover, fours, ⟨X⟩⟩ :=
    remainder_structure B Q ql qe qa qnone stop
  have rsub : ∀ e ∈ R, e ∈ Q :=
    fun e he => show e ∈ Q.val from cover ▸ Multiset.mem_add.mpr (Or.inr he)
  -- Restoring a short circuit (lines 2006–2034).
  have noShorts : shorts = [] := by
    cases shorts with
    | nil => rfl
    | cons c rest =>
      exfalso
      apply none
      have whole : c.edges + ((rest.map Circuit.edges).sum +
          ((cs.map Circuit.edges).sum + R.val)) = F.val := by
        rw [cover]
        simpa [add_assoc] using sum
      have nd := F.nodup
      rw [← whole] at nd
      have apart := (Multiset.nodup_add.mp nd).2.2
      have disj : Disjoint R.val c.edges := Multiset.disjoint_left.mpr (fun hR hc =>
        Multiset.disjoint_left.mp apart hc
          (Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hR)))))
      have loopRC : ∀ f ∈ R.val + c.edges, (B.left f).1 ≠ (B.right f).1 := by
        intro f hf
        rcases Multiset.mem_add.mp hf with hR | hc
        · exact ql f (rsub f hR)
        · exact loopless f (show f ∈ F.val from whole ▸ Multiset.mem_add.mpr (Or.inl hc))
      obtain ⟨ds, hd⟩ := X.absorb c disj loopRC (Or.inl (small c (by simp)))
      refine ⟨rest ++ cs ++ ds, ?_⟩
      rw [List.map_append, List.map_append, List.sum_append, List.sum_append, hd, ← whole]
      ac_rfl
  subst noShorts
  have same : Q = F := Finset.val_injective (by simpa using sum)
  subst same
  refine ⟨pentagonColor perm, ⟨pentagonColor_coloring perm,
    ⟨by simp, ?_, isPentagon_red perm, isPentagon_blue perm⟩, ?_, ?_⟩, cs, R, cover, fours, ⟨X⟩⟩
  · intro u _ v _ ne
    exact complete u v ne
  · intro v _
    have bal := balanced (perm.symm v)
    have sp := single (perm.symm v)
    rw [Equiv.apply_symm_apply] at bal sp
    exact ⟨bal, sp⟩
  · have cardR := X.card_ten (fun e he => ql e (rsub e he))
    have total := congrArg Multiset.card cover
    rw [Multiset.card_add, card_sum_circuits B cs (fun c hc => (fours c hc).1)] at total
    change 4 * cs.length + R.card = Q.card at total
    change Q.card % 4 = 2
    omega

end Overfull.V64.FiveLabels
