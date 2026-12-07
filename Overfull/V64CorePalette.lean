import Overfull.V64Cores
import Overfull.V64PaletteTheorem

/-! Theorem 5.1 applied to the graph `H_V` of one core inside its host.
The hypotheses and the conclusion are stated on the vertices and copies of
the host graph. -/

namespace Overfull.V64

open Finset Marking
open scoped Classical

namespace CoreLabels

variable {V E : Type} [Fintype V] [Fintype E] {k : ℕ} (c : CoreLabels V k) (G : Multigraph V E)

/-- The copies of the graph `H_V` of core `i`. -/
noncomputable def coreCopies (i : Fin k) : Finset E :=
  univ.filter fun e => c.Linked i (G.ends e).1 (G.ends e).2

omit [Fintype V] in
theorem mem_coreCopies {i : Fin k} {e : E} :
    e ∈ c.coreCopies G i ↔ c.Linked i (G.ends e).1 (G.ends e).2 := by
  simp [coreCopies]

/-- The vertices of core `i`. -/
def coreSet (i : Fin k) : Set V := {v | c.part v = some i}

/-- The graph `H_V` of core `i` on its own vertices. -/
noncomputable def coreGraph (i : Fin k) : Multigraph (c.coreSet i) (c.coreCopies G i) where
  ends e := (⟨(G.ends e.val).1,((c.mem_coreCopies G).mp e.property).1⟩,
    ⟨(G.ends e.val).2,((c.mem_coreCopies G).mp e.property).2.1⟩)
  loopless e := fun h => G.loopless e.val (congrArg Subtype.val h)

omit [Fintype E] in
/-- Counting vertices of a core through its own vertex type. -/
theorem card_filter_coreSet (i : Fin k) (p : V → Prop)
    {d₁ : DecidablePred fun x : c.coreSet i => p x.val}
    {d₂ : DecidablePred fun v => c.part v = some i ∧ p v} :
    (univ.filter fun x : c.coreSet i => p x.val).card =
      (univ.filter fun v => c.part v = some i ∧ p v).card := by
  apply card_bij (fun (x : c.coreSet i) _ => x.val)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,x.property,(mem_filter.mp hx).2⟩
  · intro x _ y _ h
    exact Subtype.ext h
  · intro v hv
    exact ⟨⟨v,(mem_filter.mp hv).2.1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.2⟩,rfl⟩

omit [Fintype E] in
theorem card_coreSet (i : Fin k) :
    Fintype.card (c.coreSet i) = (univ.filter fun v => c.part v = some i).card :=
  Fintype.card_of_subtype _ (fun v => by simp [coreSet])

end CoreLabels

/-- The assertion of Theorem 5.1 for the graph `H_V` of one core, with its
constants `ε` and `N₀` made explicit. The number `m` is the order of an
ordinary core, or the larger of the two part sizes of a bipartite core. The
palettes `P` have the degrees of `H_V`, miss few colors, and every color
lies in an even number of palettes of an ordinary core, or in equally many
palettes on the two parts of a bipartite core. -/
def CorePaletteConstants (b ρ : ℝ) (L : ℕ) (ε : ℝ) (N₀ : ℕ) : Prop :=
  ∀ (r D : ℕ), 0 < r → 0 < D → ∀ (V E : Type) [Fintype V] [Fintype E]
    (G : Multigraph V E) (k : ℕ) (c : CoreLabels V k) (i : Fin k)
    (P : V → Finset (Fin D)) (m : ℕ),
    G.MultiplicityLE r →
    (c.bip i = false → m = (univ.filter fun v => c.part v = some i).card) →
    (c.bip i = true → m = max
      (univ.filter fun v => c.part v = some i ∧ c.side v = true).card
      (univ.filter fun v => c.part v = some i ∧ c.side v = false).card) →
    N₀ ≤ m →
    (∀ u v, c.Linked i u v → b * (m : ℝ)^(L-1) ≤
      ((c.heavyGraph G (ρ * r) i).finsetWalkLength L u v).card) →
    (∀ v, c.part v = some i →
      (P v).card = ((c.coreCopies G i).filter (G.Incident v)).card) →
    (∀ v, c.part v = some i → ((D - (P v).card : ℕ) : ℝ) ≤ ε * r * m) →
    (c.bip i = false → ∀ a,
      Even (univ.filter fun v => c.part v = some i ∧ a ∈ P v).card) →
    (c.bip i = true → ∀ a,
      (univ.filter fun v => c.part v = some i ∧ (c.side v = true ∧ a ∈ P v)).card =
      (univ.filter fun v => c.part v = some i ∧ (c.side v = false ∧ a ∈ P v)).card) →
    (c.bip i = false → ∀ a,
      ((univ.filter fun v => c.part v = some i ∧ a ∉ P v).card : ℝ) ≤ ε * m) →
    (c.bip i = true → ∀ a s,
      ((univ.filter fun v => c.part v = some i ∧ (c.side v = s ∧ a ∉ P v)).card : ℝ) ≤ ε * m) →
    ∃ f : c.coreCopies G i → Fin D, (G.onEdges (c.coreCopies G i)).Proper f ∧
      ∀ v, c.part v = some i → ∀ a,
        a ∈ P v ↔ ∃ e : c.coreCopies G i, G.Incident v e.val ∧ f e = a

/-- Theorem 5.1 for the graph `H_V` of one core. -/
theorem core_palette (b ρ : ℝ) (bp : 0 < b) (b1 : b ≤ 1) (ρp : 0 < ρ) (ρ1 : ρ ≤ 1)
    (L : ℕ) (odd : Odd L) (len : 3 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ CorePaletteConstants b ρ L ε N₀ := by
  obtain ⟨ε,εp,N₀,Np,run⟩ := multigraph_prescribed_palette_theorem b ρ bp b1 ρp ρ1 L odd len
  refine ⟨ε,εp,N₀,Np,?_⟩
  intro r D hr hD V E _ _ G k c i P m cap mOrd mBip large walks rows small balOrd balBip
    missOrd missBip
  let S := c.coreSet i
  let F := c.coreCopies G i
  let H : Multigraph S F := c.coreGraph G i
  let Q : S → Finset (Fin D) := fun x => P x.val
  have incident (x : S) (e : F) : H.Incident x e ↔ G.Incident x.val e.val :=
    ⟨fun h => h.elim (fun h => Or.inl (congrArg Subtype.val h))
      (fun h => Or.inr (congrArg Subtype.val h)),
     fun h => h.elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h))⟩
  have joins (x y : S) (e : F) : H.Joins x y e ↔ G.Joins x.val y.val e.val := by
    constructor
    · rintro (h | h)
      · exact Or.inl (Prod.ext (congrArg (fun p : S × S => p.1.val) h)
          (congrArg (fun p : S × S => p.2.val) h))
      · exact Or.inr (Prod.ext (congrArg (fun p : S × S => p.1.val) h)
          (congrArg (fun p : S × S => p.2.val) h))
    · rintro (h | h)
      · exact Or.inl (Prod.ext (Subtype.ext (congrArg Prod.fst h))
          (Subtype.ext (congrArg Prod.snd h)))
      · exact Or.inr (Prod.ext (Subtype.ext (congrArg Prod.fst h))
          (Subtype.ext (congrArg Prod.snd h)))
  have capH : H.MultiplicityLE r := by
    intro x y
    apply le_trans _ (cap x.val y.val)
    apply card_le_card_of_injOn (fun e : F => e.val)
    · intro e he
      exact mem_filter.mpr ⟨mem_univ _,(joins x y e).mp (mem_filter.mp he).2⟩
    · exact Subtype.val_injective.injOn
  have multH (x y : S) (link : c.Linked i x.val y.val) :
      H.multiplicity x y = G.multiplicity x.val y.val := by
    apply card_bij (fun (e : F) _ => e.val)
    · intro e he
      exact mem_filter.mpr ⟨mem_univ _,(joins x y e).mp (mem_filter.mp he).2⟩
    · intro e _ e' _ h
      exact Subtype.ext h
    · intro e he
      have j : G.Joins x.val y.val e := (mem_filter.mp he).2
      have inF : e ∈ F := by
        apply (c.mem_coreCopies G).mpr
        rcases j with h | h
        · rw [h]
          exact link
        · rw [h]
          exact CoreLabels.Linked.symm c link
      exact ⟨⟨e,inF⟩,mem_filter.mpr ⟨mem_univ _,(joins x y ⟨e,inF⟩).mpr j⟩,rfl⟩
  have degH (x : S) : H.degree x = (F.filter (G.Incident x.val)).card := by
    change (H.incidentEdges x).card = _
    apply card_bij (fun (e : F) _ => e.val)
    · intro e he
      exact mem_filter.mpr ⟨e.property,(incident x e).mp (H.mem_incidentEdges.mp he)⟩
    · intro e _ e' _ h
      exact Subtype.ext h
    · intro e he
      exact ⟨⟨e,(mem_filter.mp he).1⟩,
        H.mem_incidentEdges.mpr ((incident x _).mpr (mem_filter.mp he).2),rfl⟩
  let K := c.heavyGraph G (ρ * r) i
  let K' := heavyBundleGraph H (ρ * r)
  have inSupport : ∀ {u v : V} (w : K.Walk u v), u ∈ S → ∀ z ∈ w.support, z ∈ S := by
    intro u v w
    induction w with
    | nil =>
      intro hu z hz
      rw [SimpleGraph.Walk.support_nil,List.mem_singleton] at hz
      exact hz ▸ hu
    | cons h p ih =>
      intro hu z hz
      rw [SimpleGraph.Walk.support_cons,List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hu
      · exact ih h.2.1.2.1 z hz
  let g : K.induce S →g K' :=
    { toFun := fun x => x
      map_rel' := by
        intro x y adj
        have adj' : K.Adj x.val y.val := adj
        obtain ⟨ne,link,heavy⟩ := adj'
        change (SimpleGraph.fromEdgeSet {e | ρ * r ≤ ((H.bundle e).card : ℝ)}).Adj x y
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨?_,fun h => ne (congrArg Subtype.val h)⟩
        change ρ * r ≤ ((H.bundle s(x,y)).card : ℝ)
        rw [H.bundle_mk]
        change ρ * r ≤ ((H.multiplicity x y : ℕ) : ℝ)
        rw [multH x y link]
        exact heavy }
  have liftCount (x y : S) :
      (K.finsetWalkLength L x.val y.val).card ≤ ((K.induce S).finsetWalkLength L x y).card := by
    rw [← K.card_set_walk_length_eq,← (K.induce S).card_set_walk_length_eq]
    let lift (p : {p : K.Walk x.val y.val // p.length = L}) :
        {p : (K.induce S).Walk x y // p.length = L} :=
      ⟨p.val.induce S (inSupport p.val x.property),by
        have h := congrArg SimpleGraph.Walk.length
          (SimpleGraph.Walk.map_induce p.val (inSupport p.val x.property))
        rw [SimpleGraph.Walk.length_map] at h
        exact h.trans p.property⟩
    apply Fintype.card_le_of_injective lift
    intro p q eq
    apply Subtype.ext
    have h := congrArg (fun z : {p : (K.induce S).Walk x y // p.length = L} =>
      z.val.map (SimpleGraph.Embedding.induce S).toHom) eq
    have hp := SimpleGraph.Walk.map_induce p.val (inSupport p.val x.property)
    have hq := SimpleGraph.Walk.map_induce q.val (inSupport q.val x.property)
    exact hp.symm.trans (h.trans hq)
  have homCount (x y : S) :
      ((K.induce S).finsetWalkLength L x y).card ≤ (K'.finsetWalkLength L x y).card :=
    walkCount_le_of_injective g (fun _ _ h => h) L x y
  have walkBound (x y : S) (link : c.Linked i x.val y.val) :
      b * (m : ℝ)^(L-1) ≤ ((K'.finsetWalkLength L x y).card : ℝ) := by
    refine (walks x.val y.val link).trans ?_
    exact_mod_cast (liftCount x y).trans (homCount x y)
  have conclude (real : PaletteRealization H Q) : ∃ f : F → Fin D, (G.onEdges F).Proper f ∧
      ∀ v, c.part v = some i → ∀ a, a ∈ P v ↔ ∃ e : F, G.Incident v e.val ∧ f e = a := by
    obtain ⟨f,proper,all⟩ := real
    refine ⟨f,?_,?_⟩
    · intro v e e' he he' same
      have hv : v ∈ S := by
        have link := (c.mem_coreCopies G).mp e.property
        rcases he with h | h
        · rw [h]
          exact link.1
        · rw [h]
          exact link.2.1
      exact proper ((incident ⟨v,hv⟩ e).mpr he) ((incident ⟨v,hv⟩ e').mpr he') same
    · intro v hv a
      refine (all ⟨v,hv⟩ a).trans ?_
      constructor
      · rintro ⟨e,he,eq⟩
        exact ⟨e,(incident ⟨v,hv⟩ e).mp he,eq⟩
      · rintro ⟨e,he,eq⟩
        exact ⟨e,(incident ⟨v,hv⟩ e).mpr he,eq⟩
  have rowsH (x : S) : (Q x).card = H.degree x := (rows x.val x.property).trans (degH x).symm
  apply conclude
  cases hb : c.bip i with
  | false =>
    have cardS : Fintype.card S = m := (c.card_coreSet i).trans (mOrd hb).symm
    refine run r D hr hD S F H Q .ordinary capH trivial ?_ ?_ rowsH ?_ ?_ ?_
    · change N₀ ≤ Fintype.card S
      rw [cardS]
      exact large
    · intro x y _
      change b * ((Fintype.card S : ℕ) : ℝ)^(L-1) ≤ _
      rw [cardS]
      have bound := walkBound x y ⟨x.property,y.property,fun h => by rw [hb] at h; cases h⟩
      convert bound
    · intro x
      change ((D - (P x.val).card : ℕ) : ℝ) ≤ ε * r * ((Fintype.card S : ℕ) : ℝ)
      rw [cardS]
      exact small x.val x.property
    · intro a
      have key : Even (univ.filter fun x : S => a ∈ P x.val).card := by
        rw [c.card_filter_coreSet i (fun v => a ∈ P v)]
        exact balOrd hb a
      convert key
    · intro a
      have key : ((univ.filter fun x : S => a ∉ P x.val).card : ℝ) ≤ ε * m := by
        rw [c.card_filter_coreSet i (fun v => a ∉ P v)]
        exact missOrd hb a
      have count := card_filter_add_card_filter_not (s := (univ : Finset S))
        (fun x : S => a ∈ P x.val)
      rw [card_univ] at count
      have eq : Fintype.card S - (univ.filter fun x : S => a ∈ P x.val).card =
          (univ.filter fun x : S => a ∉ P x.val).card := by omega
      have final : ((Fintype.card S - (univ.filter fun x : S => a ∈ P x.val).card : ℕ) : ℝ) ≤
          ε * ((Fintype.card S : ℕ) : ℝ) := by
        rw [eq,cardS]
        exact key
      convert final
      rfl
  | true =>
    let A : Finset S := univ.filter fun x : S => c.side x.val = true
    let B : Finset S := univ.filter fun x : S => c.side x.val = false
    have cardA : A.card = (univ.filter fun v => c.part v = some i ∧ c.side v = true).card :=
      c.card_filter_coreSet i (fun v => c.side v = true)
    have cardB : B.card = (univ.filter fun v => c.part v = some i ∧ c.side v = false).card :=
      c.card_filter_coreSet i (fun v => c.side v = false)
    have size : max A.card B.card = m := by rw [cardA,cardB]; exact (mBip hb).symm
    refine run r D hr hD S F H Q (.bipartite A B) capH ?_ ?_ ?_ rowsH ?_ ?_ ?_
    · refine ⟨?_,?_,?_⟩
      · rw [disjoint_left]
        intro x hA hB
        have t := (mem_filter.mp hA).2
        have f := (mem_filter.mp hB).2
        rw [t] at f
        exact absurd f (by decide)
      · ext x
        simp only [mem_union,mem_univ,iff_true]
        cases hs : c.side x.val
        · exact Or.inr (mem_filter.mpr ⟨mem_univ _,hs⟩)
        · exact Or.inl (mem_filter.mpr ⟨mem_univ _,hs⟩)
      · intro u v adj
        have inSupport : s(u,v) ∈ H.bundleSupport.edgeSet := adj
        obtain ⟨e,he⟩ := (H.edge_mem_bundleSupport _).mp inSupport
        have j : H.Joins u v e := H.unorderedEnds_eq_iff_joins.mp (H.mem_bundle_iff.mp he)
        have link := (c.mem_coreCopies G).mp e.property
        have differ := link.2.2 hb
        have ends : (c.side u.val ≠ c.side v.val) := by
          rcases (joins u v e).mp j with h | h
          · rw [h] at differ
            exact differ
          · rw [h] at differ
            exact differ.symm
        cases hu : c.side u.val <;> cases hv : c.side v.val
        · exact absurd (hu.trans hv.symm) ends
        · exact Or.inr ⟨mem_filter.mpr ⟨mem_univ _,hu⟩,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
        · exact Or.inl ⟨mem_filter.mpr ⟨mem_univ _,hu⟩,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
        · exact absurd (hu.trans hv.symm) ends
    · change N₀ ≤ max A.card B.card
      rw [size]
      exact large
    · intro x y admissible
      obtain ⟨hx,hy⟩ : x ∈ A ∧ y ∈ B := admissible
      change b * ((max A.card B.card : ℕ) : ℝ)^(L-1) ≤ _
      rw [size]
      have sx := (mem_filter.mp hx).2
      have sy := (mem_filter.mp hy).2
      have bound := walkBound x y ⟨x.property,y.property,fun _ => by rw [sx,sy]; decide⟩
      convert bound
    · intro x
      change ((D - (P x.val).card : ℕ) : ℝ) ≤ ε * r * ((max A.card B.card : ℕ) : ℝ)
      rw [size]
      exact small x.val x.property
    · intro a
      have left : (A.filter fun x : S => a ∈ P x.val).card =
          (univ.filter fun v => c.part v = some i ∧ (c.side v = true ∧ a ∈ P v)).card := by
        rw [filter_filter]
        exact c.card_filter_coreSet i (fun v => c.side v = true ∧ a ∈ P v)
      have right : (B.filter fun x : S => a ∈ P x.val).card =
          (univ.filter fun v => c.part v = some i ∧ (c.side v = false ∧ a ∈ P v)).card := by
        rw [filter_filter]
        exact c.card_filter_coreSet i (fun v => c.side v = false ∧ a ∈ P v)
      have key : (A.filter fun x : S => a ∈ P x.val).card = (B.filter fun x : S => a ∈ P x.val).card :=
        left.trans ((balBip hb a).trans right.symm)
      convert key
    · intro a
      have part (T : Finset S) (t : Bool) (hT : T = univ.filter fun x : S => c.side x.val = t) :
          ((T.card - (T.filter fun x : S => a ∈ P x.val).card : ℕ) : ℝ) ≤
            ε * ((max A.card B.card : ℕ) : ℝ) := by
        have count := card_filter_add_card_filter_not (s := T) (fun x : S => a ∈ P x.val)
        have eq : T.card - (T.filter fun x : S => a ∈ P x.val).card =
            (T.filter fun x : S => a ∉ P x.val).card := by omega
        have out : (T.filter fun x : S => a ∉ P x.val).card =
            (univ.filter fun v => c.part v = some i ∧ (c.side v = t ∧ a ∉ P v)).card := by
          rw [hT,filter_filter]
          exact c.card_filter_coreSet i (fun v => c.side v = t ∧ a ∉ P v)
        rw [eq,out,size]
        exact missBip hb a t
      have both := And.intro (part A true rfl) (part B false rfl)
      convert both <;> rfl

end Overfull.V64
