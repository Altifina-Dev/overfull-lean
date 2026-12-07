import Overfull.V64FiveLabelsNotions
import Overfull.FiveLabelDecomposition

/-! Passage between a forbidden system on a set `T` of five labels with an
edge multiset and the same system in coordinates: labels `Fin 5` and
distinct edge occurrences. The hypotheses of Lemma 4.3 pass to coordinates,
and its conclusions (the three conditions, exceptional systems, alternating
circuits) pass back. The lemma itself does not depend on the names of the
labels or of the edges. -/

namespace Overfull.V64.FiveLabels

open Finset ContractCircuit FiveCorners FiveActual
open scoped Classical
open private at_coordinate coordinate_at from Overfull.FiveLabelDecomposition
open private reindex_slack reindex_route count_image portCount count_circuit from
  Overfull.FourLabel
open private moveRoute from Overfull.FourContract

variable {V P E I : Type*}

/-- The system on the labels `Fin 5` and the edge occurrences `I` obtained
from `A` by naming the labels of `T` by `order` and reading the occurrence
`i` as the edge `ident i`. -/
noncomputable def canonicalSystem (A : System V P E) {T : Finset V} (order : L ≃ T)
    (ident : I → E) : System L P I :=
  FourContract.rename (coordinate order) (FourLabel.reindex A ident)

/-- An edge multiset is the image of a set of distinct occurrences. -/
theorem occurrences (es : Multiset E) :
    ∃ (n : ℕ) (ident : Fin n → E), (univ : Finset (Fin n)).val.map ident = es := by
  refine ⟨_, es.toList.get, ?_⟩
  rw [Fin.univ_val_map]
  exact (congrArg (fun l : List E => (l : Multiset E)) (List.ofFn_get es.toList)).trans
    es.coe_toList

/-- The hypotheses of Lemma 4.3 pass to the occurrences. -/
theorem reindex_instance (A : System V P E) {n : ℕ} (ident : Fin n → E) (es : Multiset E)
    (map : (univ : Finset (Fin n)).val.map ident = es) (T : Finset V)
    (supported : ∀ e ∈ es, (A.left e).1 ∈ T ∧ (A.right e).1 ∈ T)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1)
    (even : EvenCuts A es) (adm : Admissible A es) :
    FourContract.Instance (FourLabel.reindex A ident) univ T := by
  have hits (i) : ident i ∈ es := map ▸ Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  refine ⟨fun i _ => supported _ (hits i), fun i _ => loopless _ (hits i), ?_, ?_⟩
  · intro s
    exact (reindex_slack A ident univ.val s (fun _ => false)).symm ▸ (map.symm ▸ even s)
  · intro s p
    have eq := reindex_slack A ident univ.val s (portMark A p)
    rw [map] at eq
    exact eq.symm ▸ adm s p

/-- The hypotheses of Lemma 4.3 pass to the labels `Fin 5`, and a compatible
circuit decomposition passes back. -/
theorem rename_instance (A : System V P E) (es : Finset E) (T : Finset V) (order : L ≃ T)
    (good : FourContract.Instance A es T) :
    (∀ e ∈ es, ((FourContract.rename (coordinate order) A).left e).1 ≠
      ((FourContract.rename (coordinate order) A).right e).1) ∧
    EvenCuts (FourContract.rename (coordinate order) A) es.val ∧
    Admissible (FourContract.rename (coordinate order) A) es.val ∧
    (HasDecomposition (FourContract.rename (coordinate order) A) es.val →
      HasDecomposition A es.val) := by
  let f := coordinate order
  let B := FourContract.rename f A
  have inject {v w : V} (hv : v ∈ T) (hw : w ∈ T) (eq : f v = f w) : v = w :=
    (at_coordinate order v hv).symm.trans
      ((congrArg (fun x => (order x).val) eq).trans (at_coordinate order w hw))
  have rl (e) (he : e ∈ es) : (B.left e).1 ≠ (B.right e).1 := fun eq =>
    good.loopless e he (inject (good.supported e he).1 (good.supported e he).2 eq)
  have even : EvenCuts B es.val := fun s => good.even (s ∘ f)
  have adm : Admissible B es.val := by
    intro s p
    let orig : Port V P := ((order p.1).val, p.2)
    have equal {x : Port V P} (hx : x.1 ∈ T) : FourContract.movePort f x = p ↔ x = orig := by
      constructor
      · intro eq
        apply Prod.ext
        · exact (at_coordinate order x.1 hx).symm.trans
            (congrArg (fun i => (order i).val) (congrArg Prod.fst eq))
        · exact congrArg (fun w : Port L P => w.2) eq
      · rintro rfl
        exact Prod.ext (coordinate_at order p.1) rfl
    have eq : slack B es.val s (portMark B p) = slack A es.val (s ∘ f) (portMark A orig) := by
      unfold slack; apply congrArg Multiset.sum
      apply Multiset.map_congr rfl
      intro e he
      have mark : portMark B p e = portMark A orig e := by
        apply Bool.eq_iff_iff.mpr
        simp only [B, FourContract.rename, portMark, Bool.or_eq_true, decide_eq_true_eq,
          equal (good.supported e he).1, equal (good.supported e he).2]
      rw [mark]; rfl
    rw [eq]; exact good.admissible _ _
  refine ⟨rl, even, adm, ?_⟩
  intro dec
  apply FourContract.move_decomposition B A (fun i => (order i).val) univ es.val
  · exact (Subtype.val_injective.comp order.injective).injOn
  · exact fun _ _ => ⟨mem_univ _, mem_univ _⟩
  · intro e he
    obtain ⟨hl, hr⟩ := good.supported e he
    exact ⟨Prod.ext (at_coordinate order _ hl).symm rfl,
      Prod.ext (at_coordinate order _ hr).symm rfl⟩
  · exact dec

section Back

variable (A : System V P E) {T : Finset V} (order : L ≃ T) (ident : I → E)

theorem coordinate_inj {u v : V} (hu : u ∈ T) (hv : v ∈ T)
    (h : coordinate order u = coordinate order v) : u = v :=
  (at_coordinate order u hu).symm.trans
    ((congrArg (fun x => (order x).val) h).trans (at_coordinate order v hv))

include order in
theorem card_of_order : T.card = 5 := by
  simpa using (Fintype.card_congr order).symm

theorem pentagon_transport (col' : L → L → Bool) (b : Bool)
    (h : IsPentagon (univ : Finset L) col' b) :
    IsPentagon T (fun u v => col' (coordinate order u) (coordinate order v)) b := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ.trans ((Equiv.subtypeUnivEquiv (fun x => mem_univ x)).trans order), ?_⟩
  intro i j ne
  change col' (coordinate order (order (σ i).val).val)
    (coordinate order (order (σ j).val).val) = b ↔ _
  rw [coordinate_at, coordinate_at]
  exact hσ i j ne

theorem colorDegree_transport (s : Multiset I)
    (supported : ∀ i ∈ s, (A.left (ident i)).1 ∈ T ∧ (A.right (ident i)).1 ∈ T)
    (col' : L → L → Bool) (c : Bool) {v : V} (hv : v ∈ T) :
    colorDegree A (s.map ident) (fun u w => col' (coordinate order u) (coordinate order w)) c v =
      colorDegree (canonicalSystem A order ident) s col' c (coordinate order v) := by
  apply incidences_map
  intro i hi
  obtain ⟨sl, sr⟩ := supported i hi
  constructor
  · constructor
    · rintro ⟨lab, colr⟩
      exact ⟨congrArg (coordinate order) lab, colr⟩
    · rintro ⟨lab, colr⟩
      exact ⟨coordinate_inj order sl hv lab, colr⟩
  · constructor
    · rintro ⟨lab, colr⟩
      exact ⟨congrArg (coordinate order) lab, colr⟩
    · rintro ⟨lab, colr⟩
      exact ⟨coordinate_inj order sr hv lab, colr⟩

theorem colorIsPart_transport (s : Multiset I) (col' : L → L → Bool) (v : V) (b : Bool)
    (p : P) (h : ColorIsPart (canonicalSystem A order ident) s col' (coordinate order v) b p) :
    ColorIsPart A (s.map ident) (fun u w => col' (coordinate order u) (coordinate order w))
      v b p := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp he
  obtain ⟨pl, pr⟩ := h i hi
  exact ⟨fun lab => pl (congrArg (coordinate order) lab),
    fun lab => pr (congrArg (coordinate order) lab)⟩

/-- The three conditions of Lemma 4.3 pass from coordinates back to the
original labels and edges. -/
theorem conditions_transport (s : Multiset I)
    (supported : ∀ i ∈ s, (A.left (ident i)).1 ∈ T ∧ (A.right (ident i)).1 ∈ T)
    (col' : L → L → Bool) (h : Conditions (canonicalSystem A order ident) s univ col') :
    Conditions A (s.map ident) T
      (fun u v => col' (coordinate order u) (coordinate order v)) := by
  obtain ⟨coloring, ⟨_, support, red, blue⟩, two, three⟩ := h
  refine ⟨fun u v => coloring _ _, ⟨card_of_order order, ?_, pentagon_transport order col' true red,
    pentagon_transport order col' false blue⟩, ?_, ?_⟩
  · intro u hu v hv ne
    obtain ⟨i, hi, joined⟩ := support (coordinate order u) (mem_univ _) (coordinate order v)
      (mem_univ _) (fun eq => ne (coordinate_inj order hu hv eq))
    obtain ⟨sl, sr⟩ := supported i hi
    refine ⟨ident i, Multiset.mem_map_of_mem ident hi, ?_⟩
    rcases joined with ⟨l, r⟩ | ⟨l, r⟩
    · exact Or.inl ⟨coordinate_inj order sl hu l, coordinate_inj order sr hv r⟩
    · exact Or.inr ⟨coordinate_inj order sl hv l, coordinate_inj order sr hu r⟩
  · intro v hv
    obtain ⟨bal, b, p, part⟩ := two (coordinate order v) (mem_univ _)
    refine ⟨?_, b, p, colorIsPart_transport A order ident s col' v b p part⟩
    rw [colorDegree_transport A order ident s supported col' true hv,
      colorDegree_transport A order ident s supported col' false hv]
    exact bal
  · rw [Multiset.card_map]
    exact three

/-- An exceptional system in coordinates is an exceptional system on the
original labels and edges. -/
theorem exceptional_transport (s : Multiset I)
    (supported : ∀ i ∈ s, (A.left (ident i)).1 ∈ T ∧ (A.right (ident i)).1 ∈ T)
    (h : IsExceptional (canonicalSystem A order ident) s univ) :
    IsExceptional A (s.map ident) T := by
  obtain ⟨col', coloring, _, simple, single, red, blue, pairs, whole⟩ := h
  refine ⟨fun u v => col' (coordinate order u) (coordinate order v), fun u v => coloring _ _,
    card_of_order order, ?_, ?_, pentagon_transport order col' true red,
    pentagon_transport order col' false blue, ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp he
    obtain ⟨sl, sr⟩ := supported i hi
    exact ⟨sl, sr, fun eq => (simple i hi).2.2 (congrArg (coordinate order) eq)⟩
  · intro u hu v hv ne
    have one := single (coordinate order u) (mem_univ _) (coordinate order v) (mem_univ _)
      (fun eq => ne (coordinate_inj order hu hv eq))
    rw [classSize, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    refine (Multiset.countP_congr rfl ?_).trans one
    intro i hi
    obtain ⟨sl, sr⟩ := supported i hi
    apply propext
    constructor
    · rintro (⟨l, r⟩ | ⟨l, r⟩)
      · exact Or.inl ⟨congrArg (coordinate order) l, congrArg (coordinate order) r⟩
      · exact Or.inr ⟨congrArg (coordinate order) l, congrArg (coordinate order) r⟩
    · rintro (⟨l, r⟩ | ⟨l, r⟩)
      · exact Or.inl ⟨coordinate_inj order sl hu l, coordinate_inj order sr hv r⟩
      · exact Or.inr ⟨coordinate_inj order sl hv l, coordinate_inj order sr hu r⟩
  · intro v _ p
    obtain ⟨b, hb⟩ := pairs (coordinate order v) (mem_univ _) p
    refine ⟨b, ?_⟩
    intro e he
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp he
    obtain ⟨pl, pr⟩ := hb i hi
    exact ⟨fun eq => pl (congrArg (FourContract.movePort (coordinate order)) eq),
      fun eq => pr (congrArg (FourContract.movePort (coordinate order)) eq)⟩
  · intro v _
    obtain ⟨b, p, part⟩ := whole (coordinate order v) (mem_univ _)
    exact ⟨b, p, colorIsPart_transport A order ident s col' v b p part⟩

/-- Alternation passes back from coordinates. -/
theorem alternating_transport (X : Multiset I)
    (supported : ∀ i ∈ X, (A.left (ident i)).1 ∈ T ∧ (A.right (ident i)).1 ∈ T)
    (col' : L → L → Bool) (h : Alternating (canonicalSystem A order ident) col' X) :
    Alternating A (fun u w => col' (coordinate order u) (coordinate order w)) (X.map ident) := by
  intro v
  by_cases hv : v ∈ T
  · rw [colorDegree_transport A order ident X supported col' true hv,
      colorDegree_transport A order ident X supported col' false hv]
    exact h _
  · have zero (c : Bool) : colorDegree A (X.map ident)
        (fun u w => col' (coordinate order u) (coordinate order w)) c v = 0 := by
      apply incidences_eq_zero
      intro e he
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp he
      obtain ⟨sl, sr⟩ := supported i hi
      exact ⟨fun h => hv (h.1 ▸ sl), fun h => hv (h.1 ▸ sr)⟩
    rw [zero true, zero false]

/-- A compatible circuit in coordinates is a compatible circuit of the
original system on the corresponding edges. -/
theorem circuit_transport (c : Circuit (canonicalSystem A order ident))
    (supported : ∀ i ∈ c.edges, (A.left (ident i)).1 ∈ T ∧ (A.right (ident i)).1 ∈ T) :
    ∃ d : Circuit A, d.edges = c.edges.map ident := by
  have ends : ∀ i ∈ c.edges,
      (FourLabel.reindex A ident).left i = FourContract.movePort (fun x : L => (order x).val)
        ((canonicalSystem A order ident).left i) ∧
      (FourLabel.reindex A ident).right i = FourContract.movePort (fun x : L => (order x).val)
        ((canonicalSystem A order ident).right i) := by
    intro i hi
    obtain ⟨sl, sr⟩ := supported i hi
    exact ⟨Prod.ext (at_coordinate order _ sl).symm rfl,
      Prod.ext (at_coordinate order _ sr).symm rfl⟩
  have walk := moveRoute (FourLabel.reindex A ident) (fun x : L => (order x).val) c.walk ends
  have inj : Function.Injective (fun x : L => (order x).val) :=
    Subtype.val_injective.comp order.injective
  have simple : ((order c.start.1).val ::ₘ c.interior.map (fun x : L => (order x).val)).Nodup := by
    have h := Multiset.Nodup.map inj c.simple
    rwa [Multiset.map_cons] at h
  obtain ⟨c', hc'⟩ : ∃ c' : Circuit (FourLabel.reindex A ident), c'.edges = c.edges :=
    ⟨⟨FourContract.movePort (fun x : L => (order x).val) c.start,
      FourContract.movePort (fun x : L => (order x).val) c.finish, c.edges,
      c.interior.map (fun x : L => (order x).val), walk,
      congrArg (fun x : L => (order x).val) c.closed, c.allowed, simple, c.distinctEdges⟩, rfl⟩
  have nd : (c'.edges.map ident).Nodup := Multiset.nodup_iff_count_le_one.mpr (fun e =>
    (count_image A ident c'.edges e).trans
      (count_circuit (FourLabel.reindex A ident) c' (A.left e)))
  exact ⟨⟨c'.start, c'.finish, c'.edges.map ident, c'.interior,
    reindex_route A ident c'.walk, c'.closed, c'.allowed, c'.simple, nd⟩,
    congrArg (Multiset.map ident) hc'⟩

/-- A list of compatible circuits in coordinates passes back, with any
property of the edge sets. -/
theorem circuits_transport (cs : List (Circuit (canonicalSystem A order ident)))
    (supported : ∀ c ∈ cs, ∀ i ∈ c.edges,
      (A.left (ident i)).1 ∈ T ∧ (A.right (ident i)).1 ∈ T)
    (prop : Multiset E → Prop) (h : ∀ c ∈ cs, prop (c.edges.map ident)) :
    ∃ ds : List (Circuit A),
      (ds.map Circuit.edges).sum = ((cs.map Circuit.edges).sum).map ident ∧
      ∀ d ∈ ds, prop d.edges := by
  induction cs with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons c cs ih =>
    obtain ⟨ds, sum, all⟩ := ih (fun d hd => supported d (List.mem_cons_of_mem c hd))
      (fun d hd => h d (List.mem_cons_of_mem c hd))
    obtain ⟨d, hd⟩ := circuit_transport A order ident c (supported c (by simp))
    refine ⟨d :: ds, by simp [hd, sum], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | later
    · rw [hd]; exact h c (by simp)
    · exact all x later

end Back

end Overfull.V64.FiveLabels
