import Overfull.V64FiveLabelsCanonical
import Overfull.V64FiveLabelsCoefficients
import Overfull.FiveResidualCuts

/-! Removal of the alternating four-cycles in the step "The simple remainder"
of the proof of Lemma 4.3 (lines 1989–1997 of the TeX). In a chart whose
class multiplicities are the pair sums `n_i + n_j + ε`, one removes `n_i`
copies of each alternating four-cycle `C_i`. Every class is left with `ε`
edges. -/

namespace Overfull.V64.FiveLabels

open Finset ContractCircuit FiveCorners FiveActual
open RepairFive (Edge tail head red touches part fourCycle)
open scoped Classical
open private mem_bank from Overfull.FiveActual
open private leg legsBag lift_cycle from Overfull.FiveDeletion

variable {P E : Type*} {A : System L P E}

theorem bank_subset (A : System L P E) {es keep : Finset E} (sub : keep ⊆ es) {v u : L}
    {f : E} (hf : f ∈ (actual A keep).bank v u) : f ∈ (actual A es).bank v u := by
  obtain ⟨inside, ne, joined⟩ := (mem_bank A keep v u f).mp hf
  exact (mem_bank A es v u f).mpr ⟨sub inside, ne, joined⟩

/-- A chart restricts to every subset of its edge inventory. -/
def restrictChart {es keep : Finset E} (C : Chart A es) (sub : keep ⊆ es) : Chart A keep where
  perm := C.perm
  port := C.port
  separate := C.separate
  physical := fun e =>
    ⟨fun f hf => (C.physical e).1 f (bank_subset A sub hf),
      fun f hf => (C.physical e).2 f (bank_subset A sub hf)⟩

private theorem leg_cycle : ∀ (i : L) (k : Fin 4), fourCycle i (leg i k) = true := by decide

private theorem cycle_leg : ∀ (i : L) (j : Edge), fourCycle i j = true →
    ∃ k : Fin 4, leg i k = j := by decide

private theorem leg_injective : ∀ i : L, Function.Injective (leg i) := by
  unfold Function.Injective; decide

private theorem mem_legsBag (edges : Fin 4 → E) (f : E) :
    f ∈ legsBag edges ↔ ∃ k, f = edges k := by
  constructor
  · intro h
    have cases : f = edges 0 ∨ f = edges 1 ∨ f = edges 2 ∨ f = edges 3 := by
      simpa [legsBag, or_assoc] using h
    rcases cases with h | h | h | h <;> exact ⟨_, h⟩
  · rintro ⟨k, rfl⟩
    fin_cases k <;> simp [legsBag]

private theorem alternating_table : ∀ i v : L,
    (if part v true (leg i 0) then 1 else 0) + (if part v true (leg i 1) then 1 else 0) +
        (if part v true (leg i 2) then 1 else 0) + (if part v true (leg i 3) then 1 else 0) =
      ((if part v false (leg i 0) then 1 else 0) + (if part v false (leg i 1) then 1 else 0) +
        (if part v false (leg i 2) then 1 else 0) + (if part v false (leg i 3) then 1 else 0) :
        ℕ) := by decide

/-- The four edges of a lifted copy of `C_i` alternate in the pentagon
coloring. -/
private theorem four_alternating {es : Finset E} (C : Chart A es) (i : L) (edges : Fin 4 → E)
    (inside : ∀ k, edges k ∈ C.bank (leg i k)) :
    Alternating A (pentagonColor C.perm) (legsBag edges) := by
  intro w
  obtain ⟨v, rfl⟩ : ∃ v, C.perm v = w := ⟨C.perm.symm w, C.perm.apply_symm_apply w⟩
  have term (b : Bool) (k : Fin 4) :
      colorDegree A {edges k} (pentagonColor C.perm) b (C.perm v) =
        (if part v b (leg i k) then 1 else 0 : ℕ) :=
    colorDegree_singleton_of_joins A C.perm ((mem_bank _ _ _ _ _).mp (inside k)).2.2 v b
  unfold legsBag
  simp only [colorDegree_add, term]
  exact alternating_table i v

private theorem bank_after_removal {es keep : Finset E} (C : Chart A es) (i : L)
    (edges : Fin 4 → E) (inside : ∀ k, edges k ∈ C.bank (leg i k)) (sub : keep ⊆ es)
    (split : ∀ f, f ∈ keep ↔ f ∈ es ∧ f ∉ legsBag edges) (j : Edge) :
    (fourCycle i j = true → (restrictChart C sub).weight j + 1 = C.weight j) ∧
      (fourCycle i j = false → (restrictChart C sub).weight j = C.weight j) := by
  have bankEq : (restrictChart C sub).bank j =
      (C.bank j).filter (fun f => ¬f ∈ legsBag edges) := by
    ext f
    simp only [mem_filter]
    constructor
    · intro hf
      obtain ⟨inK, ne, joined⟩ := (mem_bank A keep _ _ f).mp hf
      exact ⟨(mem_bank A es _ _ f).mpr ⟨sub inK, ne, joined⟩, ((split f).mp inK).2⟩
    · rintro ⟨hf, out⟩
      obtain ⟨inE, ne, joined⟩ := (mem_bank A es _ _ f).mp hf
      exact (mem_bank A keep _ _ f).mpr ⟨(split f).mpr ⟨inE, out⟩, ne, joined⟩
  have total := card_filter_add_card_filter_not (s := C.bank j) (fun f => f ∈ legsBag edges)
  have clash (k : Fin 4) (hf : edges k ∈ C.bank j) : leg i k = j := by
    by_contra ne
    exact disjoint_left.mp (C.separated _ _ ne) (inside k) hf
  have one : fourCycle i j = true →
      ((C.bank j).filter (fun f => f ∈ legsBag edges)).card = 1 := by
    intro h
    obtain ⟨k, rfl⟩ := cycle_leg i j h
    have single : (C.bank (leg i k)).filter (fun f => f ∈ legsBag edges) = {edges k} := by
      ext f
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hf, inBag⟩
        obtain ⟨k', rfl⟩ := (mem_legsBag edges f).mp inBag
        exact congrArg edges (leg_injective i (clash k' hf))
      · rintro rfl
        exact ⟨inside k, (mem_legsBag edges _).mpr ⟨k, rfl⟩⟩
    rw [single, card_singleton]
  have none : fourCycle i j = false →
      ((C.bank j).filter (fun f => f ∈ legsBag edges)).card = 0 := by
    intro h
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro f hf inBag
    obtain ⟨k, rfl⟩ := (mem_legsBag edges f).mp inBag
    have eq := clash k hf
    rw [← eq, leg_cycle] at h
    exact Bool.noConfusion h
  change (fourCycle i j = true → ((restrictChart C sub).bank j).card + 1 = (C.bank j).card) ∧
    (fourCycle i j = false → ((restrictChart C sub).bank j).card = (C.bank j).card)
  rw [bankEq]
  constructor
  · intro h
    have := one h
    omega
  · intro h
    have := none h
    omega

/-- Lines 1990–1997. If the class multiplicities of a chart are the pair sums
`n_i + n_j + ε`, the edge inventory is the sum of `n_i` copies of each
alternating four-cycle `C_i` and a remainder in which every class has
exactly `ε` edges. -/
theorem peel_four_cycles (A : System L P E) (es : Finset E) :
    ∀ (C : Chart A es) (n : L → ℕ) (ε : ℕ),
      (∀ j : Edge, C.weight j = n (cycA j) + n (cycB j) + ε) →
      ∃ (cs : List (Circuit A)) (R : Finset E), R ⊆ es ∧
        (cs.map Circuit.edges).sum + R.val = es.val ∧
        (∀ c ∈ cs, c.edges.card = 4 ∧ Alternating A (pentagonColor C.perm) c.edges) ∧
        ∀ j : Edge, ((actual A R).bank (C.perm (tail j)) (C.perm (head j))).card = ε := by
  induction es using Finset.strongInductionOn with
  | _ es ih =>
    intro C n ε hw
    by_cases done : ∀ i, n i = 0
    · refine ⟨[], es, subset_rfl, by simp, by simp, ?_⟩
      intro j
      have h := hw j
      rw [done, done, zero_add, zero_add] at h
      exact h
    · obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
        by_contra no
        exact done (fun i => by_contra fun h => no ⟨i, h⟩)
      have member (j : Edge) : fourCycle i j = true ↔ (cycA j = i ∨ cycB j = i) := by
        rw [fourCycle_eq]; simp
      have big (k : Fin 4) : (C.bank (leg i k)).Nonempty := by
        apply card_pos.mp
        have hk := hw (leg i k)
        change 0 < C.weight (leg i k)
        rcases (member (leg i k)).mp (leg_cycle i k) with h | h <;> rw [hk, h] <;> omega
      choose edges inside using big
      obtain ⟨c, shape, _⟩ := lift_cycle C i edges inside
      have sub : c.edges ≤ es.val := by
        apply (Multiset.le_iff_subset c.distinctEdges).mpr
        intro f hf
        rw [shape] at hf
        obtain ⟨k, rfl⟩ := (mem_legsBag edges f).mp hf
        exact ((mem_bank _ _ _ _ _).mp (inside k)).1
      obtain ⟨rest, hrest⟩ : ∃ rest, rest = es.val - c.edges := ⟨_, rfl⟩
      have eq : rest + c.edges = es.val := hrest ▸ tsub_add_cancel_of_le sub
      have nd := es.nodup
      rw [← eq] at nd
      obtain ⟨ndRest, _, disj⟩ := Multiset.nodup_add.mp nd
      obtain ⟨keep, hkeep⟩ : ∃ keep : Finset E, keep.val = rest := ⟨⟨rest, ndRest⟩, rfl⟩
      have keepSub : keep ⊆ es := by
        intro f hf
        have inRest : f ∈ rest := hkeep ▸ hf
        exact show f ∈ es.val from eq ▸ Multiset.mem_add.mpr (Or.inl inRest)
      have split : ∀ f, f ∈ keep ↔ f ∈ es ∧ f ∉ legsBag edges := by
        intro f
        constructor
        · intro hf
          have inRest : f ∈ rest := hkeep ▸ hf
          exact ⟨keepSub hf, fun bad => Multiset.disjoint_left.mp disj inRest (shape ▸ bad)⟩
        · rintro ⟨hf, out⟩
          have both : f ∈ rest + c.edges := eq ▸ hf
          rcases Multiset.mem_add.mp both with h | h
          · exact show f ∈ keep.val from hkeep ▸ h
          · exact (out (shape ▸ h)).elim
      have less : keep ⊂ es := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨keepSub, fun same => ?_⟩
        have here : edges 0 ∈ es := ((mem_bank _ _ _ _ _).mp (inside 0)).1
        rw [← same] at here
        exact ((split _).mp here).2 ((mem_legsBag edges _).mpr ⟨0, rfl⟩)
      have weights := bank_after_removal C i edges inside keepSub split
      obtain ⟨cs, R, rsub, cover, props, banks⟩ := ih keep less (restrictChart C keepSub)
        (Function.update n i (n i - 1)) ε (by
          intro j
          have hj := hw j
          obtain ⟨dec, same⟩ := weights j
          have ne := cycA_ne_cycB j
          simp only [Function.update_apply]
          by_cases a : cycA j = i
          · have b : ¬cycB j = i := fun b => ne (a.trans b.symm)
            have w1 := dec ((member j).mpr (Or.inl a))
            rw [ite_eq_left a, ite_eq_right b]
            rw [a] at hj
            omega
          · by_cases b : cycB j = i
            · have w1 := dec ((member j).mpr (Or.inr b))
              rw [ite_eq_right a, ite_eq_left b]
              rw [b] at hj
              omega
            · have off : fourCycle i j = false := by
                cases h : fourCycle i j
                · rfl
                · exact ((member j).mp h).elim (fun x => (a x).elim) (fun x => (b x).elim)
              have w0 := same off
              rw [ite_eq_right a, ite_eq_right b]
              omega)
      refine ⟨c :: cs, R, rsub.trans keepSub, ?_, ?_, banks⟩
      · simp only [List.map_cons, List.sum_cons]
        rw [add_assoc, cover, hkeep, add_comm]
        exact eq
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | later
        · rw [shape]
          exact ⟨by simp [legsBag], four_alternating C i edges inside⟩
        · exact props d later

end Overfull.V64.FiveLabels
