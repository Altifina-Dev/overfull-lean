import Overfull.V64OuterBalance

/-! Last step of the coloring alternative in the proof of Theorem 6.1: the
palettes of the colors missing in `J'` are realized on every graph `H_V`
by Theorem 5.1, and the colorings together color all copies. -/

namespace Overfull.V64

open Finset
open scoped Classical

namespace CoreLabels

variable {V E : Type} [Fintype V] [Fintype E] {k : ℕ} (c : CoreLabels V k) (G : Multigraph V E)

/-- The palette of a vertex: the colors missing there in the coloring of `J'`. -/
noncomputable def palette {D : ℕ} (col : E → Fin D) (v : V) : Finset (Fin D) :=
  univ.filter fun a => ¬ ∃ e ∈ c.outerCopies G, G.Incident v e ∧ col e = a

omit [Fintype V] in
theorem mem_palette {D : ℕ} {col : E → Fin D} {v : V} {a : Fin D} :
    a ∈ c.palette G col v ↔ ¬ ∃ e ∈ c.outerCopies G, G.Incident v e ∧ col e = a := by
  simp [palette]

omit [Fintype V] in
/-- The palette of a vertex and its outer copies account for all colors. -/
theorem palette_card {D : ℕ} {col : E → Fin D} (proper : G.ProperOn (c.outerCopies G) col)
    (v : V) : (c.palette G col v).card + ((c.outerCopies G).filter (G.Incident v)).card = D := by
  have compl : c.palette G col v = (((c.outerCopies G).filter (G.Incident v)).image col)ᶜ := by
    ext a
    rw [c.mem_palette G,mem_compl,mem_image]
    constructor
    · rintro none ⟨e,he,color⟩
      exact none ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2,color⟩
    · rintro none ⟨e,he,inc,color⟩
      exact none ⟨e,mem_filter.mpr ⟨he,inc⟩,color⟩
  have inj : (((c.outerCopies G).filter (G.Incident v)).image col).card =
      ((c.outerCopies G).filter (G.Incident v)).card := by
    apply card_image_of_injOn
    intro e he e' he' same
    exact proper (mem_filter.mp he).1 (mem_filter.mp he').1 (mem_filter.mp he).2
      (mem_filter.mp he').2 same
  rw [compl,card_compl,Fintype.card_fin,inj]
  have bound : ((c.outerCopies G).filter (G.Incident v)).card ≤ D := by
    rw [← inj]
    exact (card_le_univ _).trans_eq (Fintype.card_fin D)
  omega

omit [Fintype V] in
theorem part_of_incident_core {i : Fin k} {v : V} {e : E} (he : e ∈ c.coreCopies G i)
    (inc : G.Incident v e) : c.part v = some i := by
  have link := (c.mem_coreCopies G).mp he
  rcases inc with h | h
  · rw [h]
    exact link.1
  · rw [h]
    exact link.2.1

omit [Fintype V] in
/-- The colorings of the graphs `H_V` with the missing colors, together
with the coloring of `J'`, color every copy. -/
theorem colorable_of_realizations {D : ℕ} {col : E → Fin D}
    (proper : G.ProperOn (c.outerCopies G) col)
    (realize : ∀ i : Fin k, ∃ f : c.coreCopies G i → Fin D,
      (G.onEdges (c.coreCopies G i)).Proper f ∧
      ∀ v, c.part v = some i → ∀ a,
        a ∈ c.palette G col v ↔ ∃ e : c.coreCopies G i, G.Incident v e.val ∧ f e = a) :
    G.Colorable D := by
  choose f fproper fpal using realize
  have inCore (e : E) (h : e ∉ c.outerCopies G) : ∃ i, e ∈ c.coreCopies G i := by
    by_contra none
    push Not at none
    exact h ((c.mem_outerCopies G).mpr none)
  let inner (e : E) : Fin D :=
    if h : ∃ i, e ∈ c.coreCopies G i then f h.choose ⟨e,h.choose_spec⟩ else col e
  have innerEq (e : E) (i : Fin k) (he : e ∈ c.coreCopies G i) : inner e = f i ⟨e,he⟩ := by
    have h : ∃ j, e ∈ c.coreCopies G j := ⟨i,he⟩
    have key : ∀ (j : Fin k) (hj : e ∈ c.coreCopies G j), f j ⟨e,hj⟩ = f i ⟨e,he⟩ := by
      intro j hj
      have eq : j = i := c.coreCopies_disjoint G hj he
      subst eq
      rfl
    simp only [inner,dite_eq_left h]
    exact key _ _
  let color (e : E) : Fin D := if e ∈ c.outerCopies G then col e else inner e
  have outerColor (e : E) (he : e ∈ c.outerCopies G) : color e = col e := by
    simp only [color,he,ite_true]
  have coreColor (e : E) (i : Fin k) (he : e ∈ c.coreCopies G i) : color e = f i ⟨e,he⟩ := by
    have notOuter : e ∉ c.outerCopies G := fun h => (c.mem_outerCopies G).mp h i he
    simp only [color,notOuter,ite_false]
    exact innerEq e i he
  have clash (v : V) (e e' : E) (he : e ∈ c.outerCopies G) (i : Fin k)
      (he' : e' ∈ c.coreCopies G i) (inc : G.Incident v e) (inc' : G.Incident v e')
      (same : color e = color e') : False := by
    have pv := c.part_of_incident_core G he' inc'
    have inPal : color e' ∈ c.palette G col v := by
      rw [coreColor e' i he']
      exact (fpal i v pv _).mpr ⟨⟨e',he'⟩,inc',rfl⟩
    rw [← same,outerColor e he] at inPal
    exact (c.mem_palette G).mp inPal ⟨e,he,inc,rfl⟩
  refine ⟨color,?_⟩
  intro v e e' inc inc' same
  by_cases he : e ∈ c.outerCopies G <;> by_cases he' : e' ∈ c.outerCopies G
  · rw [outerColor e he,outerColor e' he'] at same
    exact proper he he' inc inc' same
  · obtain ⟨i,hi⟩ := inCore e' he'
    exact (clash v e e' he i hi inc inc' same).elim
  · obtain ⟨i,hi⟩ := inCore e he
    exact (clash v e' e he' i hi inc' inc same.symm).elim
  · obtain ⟨i,hi⟩ := inCore e he
    obtain ⟨j,hj⟩ := inCore e' he'
    have pv := c.part_of_incident_core G hi inc
    have pv' := c.part_of_incident_core G hj inc'
    have eq : j = i := Option.some.inj (pv'.symm.trans pv)
    subst eq
    rw [coreColor e j hi,coreColor e' j hj] at same
    exact congrArg Subtype.val (fproper j (e := ⟨e,hi⟩) (f := ⟨e',hj⟩) inc inc' same)

/-- The vertices covered by one color class number at most twice its size. -/
theorem covered_le_twice_class {D : ℕ} (col : E → Fin D) (a : Fin D) :
    (univ.filter fun v => ∃ e ∈ c.outerCopies G, G.Incident v e ∧ col e = a).card ≤
      2 * ((c.outerCopies G).filter fun e => col e = a).card := by
  have sub : (univ.filter fun v => ∃ e ∈ c.outerCopies G, G.Incident v e ∧ col e = a) ⊆
      ((c.outerCopies G).filter fun e => col e = a).biUnion G.endVertices := by
    intro v hv
    obtain ⟨e,he,inc,color⟩ := (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,color⟩,G.mem_endVertices.mpr inc⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  have two (e : E) : (G.endVertices e).card = 2 := by
    simp [Multigraph.endVertices,G.loopless e]
  rw [sum_congr rfl (fun e _ => two e),sum_const,smul_eq_mul,mul_comm]

/-- Theorem 5.1 realizes the palettes on one core, once the degrees in
`H_V` and the color classes of `J'` meet its numerical hypotheses. -/
theorem core_realization {D r : ℕ} (hr : 0 < r) (hD : 0 < D) (reg : G.Regular D)
    {col : E → Fin D} (bal : c.BalancedOuter G D col) (i : Fin k) (m : ℕ) {N₀ : ℕ} {ε b ρ : ℝ}
    {L : ℕ} (run : CorePaletteConstants b ρ L ε N₀) (cap : G.MultiplicityLE r)
    (mOrd : c.bip i = false → m = (univ.filter fun v => c.part v = some i).card)
    (mBip : c.bip i = true → m = max
      (univ.filter fun v => c.part v = some i ∧ c.side v = true).card
      (univ.filter fun v => c.part v = some i ∧ c.side v = false).card)
    (large : N₀ ≤ m)
    (walks : ∀ u v, c.Linked i u v → b * (m : ℝ)^(L-1) ≤
      ((c.heavyGraph G (ρ * r) i).finsetWalkLength L u v).card)
    (outerDegree : ∀ v, c.part v = some i →
      (((c.outerCopies G).filter (G.Incident v)).card : ℝ) ≤ ε * r * m)
    (classBound : ∀ a, (2 * ((c.outerCopies G).filter fun e => col e = a).card : ℝ) ≤ ε * m) :
    ∃ f : c.coreCopies G i → Fin D, (G.onEdges (c.coreCopies G i)).Proper f ∧
      ∀ v, c.part v = some i → ∀ a,
        a ∈ c.palette G col v ↔ ∃ e : c.coreCopies G i, G.Incident v e.val ∧ f e = a := by
  have coveredBound (a : Fin D) (S : Finset V)
      (sub : ∀ v ∈ S, ∃ e ∈ c.outerCopies G, G.Incident v e ∧ col e = a) :
      (S.card : ℝ) ≤ ε * m := by
    have inner : S ⊆ univ.filter fun v => ∃ e ∈ c.outerCopies G, G.Incident v e ∧ col e = a :=
      fun v hv => mem_filter.mpr ⟨mem_univ _,sub v hv⟩
    have count := (card_le_card inner).trans (c.covered_le_twice_class G col a)
    have real : (S.card : ℝ) ≤ 2 * ((c.outerCopies G).filter fun e => col e = a).card := by
      exact_mod_cast count
    exact real.trans (classBound a)
  apply run r D hr hD V E G k c i (c.palette G col) m cap mOrd mBip large walks
  · intro v pv
    have total := c.palette_card G bal.proper v
    have split := c.degree_split G pv
    rw [reg v] at split
    omega
  · intro v pv
    have total := c.palette_card G bal.proper v
    have eq : D - (c.palette G col v).card = ((c.outerCopies G).filter (G.Incident v)).card := by
      omega
    rw [eq]
    exact outerDegree v pv
  · intro _ a
    have eq : (univ.filter fun v => c.part v = some i ∧ a ∈ c.palette G col v) =
        univ.filter fun v => c.part v = some i ∧
          ¬ ∃ e ∈ c.outerCopies G, G.Incident v e ∧ col e = a := by
      ext v
      simp only [mem_filter,mem_univ,true_and,c.mem_palette G]
    rw [eq]
    exact bal.parity i a
  · intro bip a
    have eq (s : Bool) : (univ.filter fun v => c.part v = some i ∧
        (c.side v = s ∧ a ∈ c.palette G col v)) =
        univ.filter fun v => c.part v = some i ∧ (c.side v = s ∧
          ¬ ∃ e ∈ c.outerCopies G, G.Incident v e ∧ col e = a) := by
      ext v
      simp only [mem_filter,mem_univ,true_and,c.mem_palette G]
    rw [eq true,eq false]
    exact bal.sides i bip a
  · intro _ a
    apply coveredBound a
    intro v hv
    have out := (mem_filter.mp hv).2.2
    rw [c.mem_palette G,not_not] at out
    exact out
  · intro _ a s
    apply coveredBound a
    intro v hv
    have out := (mem_filter.mp hv).2.2.2
    rw [c.mem_palette G,not_not] at out
    exact out

end CoreLabels

end Overfull.V64
