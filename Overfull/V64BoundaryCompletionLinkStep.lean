import Overfull.V64Multigraph
import Overfull.V64BoundaryCompletionHallMatching

/-! Restoring one large link, in the completion of the proof of Theorem 4.1
(TeX lines 2673–2706).

The detached graph `J*` has the same edge copies as the boundary graph `J`:
a copy of a large link keeps its end in `U` and has a private end in place of
its original recipient. A coloring of the graph in which exactly the copies
of a set `S` are detached is therefore described on `J` itself. It is proper
when two copies at a vertex of `U` always have different colors, and two
copies at another vertex have different colors when neither is in `S`
(`ProperDetached`). A color covers a vertex outside `U` through a copy
outside `S`, and it covers the private end of a copy of `S` that has this
color (`detachedCover`). With `S` empty these are properness and coverage in
`J`.

One step restores a link `F ⊆ S`: its colors are assigned bijectively to its
copies by the Hall argument of the manuscript. -/

namespace Overfull.V64

open Finset
open scoped Classical

namespace Multigraph

variable {V E : Type*} (J : Multigraph V E) {k : ℕ}

/-- The two ends of a copy that joins `u` and `v`. -/
theorem incident_of_joins {u v : V} {e : E} (h : J.Joins u v e) :
    J.Incident u e ∧ J.Incident v e ∧ ∀ w, J.Incident w e → w = u ∨ w = v := by
  rcases h with h | h
  · refine ⟨Or.inl (congrArg Prod.fst h).symm,Or.inr (congrArg Prod.snd h).symm,?_⟩
    rintro w (hw | hw)
    · exact Or.inl (hw.trans (congrArg Prod.fst h))
    · exact Or.inr (hw.trans (congrArg Prod.snd h))
  · refine ⟨Or.inr (congrArg Prod.snd h).symm,Or.inl (congrArg Prod.fst h).symm,?_⟩
    rintro w (hw | hw)
    · exact Or.inr (hw.trans (congrArg Prod.fst h))
    · exact Or.inl (hw.trans (congrArg Prod.snd h))

theorem mem_parallelEdges [Fintype E] {u v : V} {e : E} :
    e ∈ J.parallelEdges u v ↔ J.Joins u v e := by
  simp [parallelEdges]

/-- Properness of a coloring of the graph in which the copies of `S` are
detached from their ends outside `U` (the vertices with `part v = none`):
at a vertex of `U` all incident copies have different colors, at another
vertex the incident copies outside `S` have different colors. A private end
has only one copy, so it gives no condition. -/
def ProperDetached {C : Type*} (part : V → Option (Fin k)) (S : Finset E) (c : E → C) : Prop :=
  ∀ ⦃v e f⦄, J.Incident v e → J.Incident v f → (part v = none ∨ (e ∉ S ∧ f ∉ S)) →
    c e = c f → e = f

theorem properDetached_empty {C : Type*} (part : V → Option (Fin k)) (c : E → C) :
    J.ProperDetached part ∅ c ↔ J.Proper c := by
  constructor
  · intro h v e f he hf same
    exact h he hf (Or.inr ⟨notMem_empty e,notMem_empty f⟩) same
  · intro h v e f he hf _ same
    exact h he hf same

/-- The vertices of `V_i` covered by color `a` through a copy that is not detached. -/
noncomputable def coveredRecipients [Fintype V] {C : Type*} (part : V → Option (Fin k))
    (S : Finset E) (c : E → C) (a : C) (i : Fin k) : Finset V :=
  univ.filter fun v => part v = some i ∧ ∃ e, J.Incident v e ∧ e ∉ S ∧ c e = a

theorem mem_coveredRecipients [Fintype V] {C : Type*} {part : V → Option (Fin k)}
    {S : Finset E} {c : E → C} {a : C} {i : Fin k} {v : V} :
    v ∈ J.coveredRecipients part S c a i ↔
      part v = some i ∧ ∃ e, J.Incident v e ∧ e ∉ S ∧ c e = a := by
  simp [coveredRecipients]

/-- The detached copies of color `a` whose private end has label `i`: the
copies of `S` of this color with an end in `V_i`. -/
noncomputable def detachedEnds {C : Type*} (part : V → Option (Fin k)) (S : Finset E)
    (c : E → C) (a : C) (i : Fin k) : Finset E :=
  S.filter fun e => c e = a ∧ ∃ v, J.Incident v e ∧ part v = some i

theorem mem_detachedEnds {C : Type*} {part : V → Option (Fin k)} {S : Finset E} {c : E → C}
    {a : C} {i : Fin k} {e : E} :
    e ∈ J.detachedEnds part S c a i ↔
      e ∈ S ∧ c e = a ∧ ∃ v, J.Incident v e ∧ part v = some i := by
  simp [detachedEnds]

/-- The number of vertices with label `i` covered by color `a` in the graph
in which the copies of `S` are detached: the covered vertices of `V_i`
together with the private ends of the detached copies of color `a`, each
counted in the set of its original recipient. -/
noncomputable def detachedCover [Fintype V] {C : Type*} (part : V → Option (Fin k))
    (S : Finset E) (c : E → C) (a : C) (i : Fin k) : ℕ :=
  (J.coveredRecipients part S c a i).card + (J.detachedEnds part S c a i).card

omit J in
private theorem card_fiber_of_injOn {α β : Type*} [DecidableEq β] (F : Finset α) (f : α → β)
    (inj : ∀ e ∈ F, ∀ e' ∈ F, f e = f e' → e = e') (x : β) :
    (F.filter fun e => f e = x).card = if x ∈ F.image f then 1 else 0 := by
  split_ifs with h
  · obtain ⟨e₀,he₀,rfl⟩ := mem_image.mp h
    rw [card_eq_one]
    refine ⟨e₀,?_⟩
    ext e
    rw [mem_filter,mem_singleton]
    refine ⟨fun ⟨he,same⟩ => inj e he e₀ he₀ same,fun eq => ?_⟩
    rw [eq]
    exact ⟨he₀,rfl⟩
  · rw [card_eq_zero,filter_eq_empty_iff]
    intro e he same
    exact h (mem_image.mpr ⟨e,he,same⟩)

/-- The bijective assignment of the colors of a link to its copies (TeX
lines 2676–2705). The bipartite graph `Q_F` joins a color of the link to a
copy `e = uv` of the link when the color is missing at the recipient `v`. -/
private theorem link_assignment [Fintype V] [Fintype E] {D : ℕ} (S F : Finset E) (u : V)
    (far : E → V) (hfar : ∀ e ∈ F, J.Joins u (far e) e) (c : E → Fin D)
    (injF : ∀ e ∈ F, ∀ f ∈ F, c e = c f → e = f) (m n r : ℕ) (nonempty : F.Nonempty)
    (degree : ∀ e ∈ F, J.degree (far e) ≤ m) (row : 8 * m ≤ F.card)
    (mult : ∀ v, J.multiplicity u v ≤ r)
    (classes : ∀ x, (univ.filter fun e => c e = x).card ≤ n)
    (col : 2 * (r * (2 * n)) < F.card) :
    ∃ c' : E → Fin D, (∀ e, e ∉ F → c' e = c e) ∧ (∀ e ∈ F, ∀ f ∈ F, c' e = c' f → e = f) ∧
      F.image c' = F.image c ∧ ∀ e ∈ F, ∀ f, J.Incident (far e) f → f ∉ S → c f ≠ c' e := by
  obtain ⟨I,hI⟩ : ∃ I : Finset (Fin D), I = F.image c := ⟨_,rfl⟩
  have cardI : I.card = F.card := by
    rw [hI]
    exact card_image_of_injOn fun e he f hf same => injF e he f hf same
  obtain ⟨present,hpresent⟩ : ∃ present : V → Fin D → Prop,
      present = fun v x => ∃ f, J.Incident v f ∧ f ∉ S ∧ c f = x := ⟨_,rfl⟩
  have presentIff (v : V) (x : Fin D) :
      present v x ↔ ∃ f, J.Incident v f ∧ f ∉ S ∧ c f = x := by
    rw [hpresent]
  obtain ⟨adj,hadj⟩ : ∃ adj : F → I → Prop, adj = fun e x => ¬ present (far e.val) x.val :=
    ⟨_,rfl⟩
  have adjIff (e : F) (x : I) : adj e x ↔ ¬ present (far e.val) x.val := by
    rw [hadj]
  have pos : 0 < F.card := nonempty.card_pos
  have degA : ∀ e : F, F.card < 2 * (univ.filter fun x : I => adj e x).card := by
    intro e
    have split := card_filter_add_card_filter_not (s := (univ : Finset I)) (fun x : I => adj e x)
    have bad : (univ.filter fun x : I => ¬ adj e x).card ≤ m := by
      have sub : (univ.filter fun x : I => ¬ adj e x).image Subtype.val ⊆
          (J.incidentEdges (far e.val)).image c := by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        have here : present (far e.val) y.val := by
          by_contra no
          exact (mem_filter.mp hy).2 ((adjIff e y).mpr no)
        obtain ⟨f,inc,_,cf⟩ := (presentIff _ _).mp here
        exact mem_image.mpr ⟨f,J.mem_incidentEdges.mpr inc,cf⟩
      have size := card_le_card sub
      rw [card_image_of_injective _ Subtype.val_injective] at size
      exact size.trans (card_image_le.trans (degree e.val e.property))
    rw [card_univ,Fintype.card_coe,cardI] at split
    omega
  have degB : ∀ x : I, F.card < 2 * (univ.filter fun e : F => adj e x).card := by
    intro x
    have split := card_filter_add_card_filter_not (s := (univ : Finset F)) (fun e : F => adj e x)
    have bad : (univ.filter fun e : F => ¬ adj e x).card ≤ r * (2 * n) := by
      obtain ⟨P,hP⟩ : ∃ P : Finset V,
          P = (univ.filter fun f => c f = x.val).biUnion J.endVertices := ⟨_,rfl⟩
      have sizeP : P.card ≤ 2 * n := by
        have two : ∀ f ∈ univ.filter (fun f => c f = x.val), (J.endVertices f).card ≤ 2 := by
          intro f _
          have h : (J.endVertices f).card = 2 := by simp [endVertices,J.loopless]
          exact h.le
        have bound := card_biUnion_le_card_mul _ J.endVertices 2 two
        have cls := classes x.val
        rw [hP]
        omega
      have maps : ∀ e ∈ univ.filter (fun e : F => ¬ adj e x), far e.val ∈ P := by
        intro e he
        have here : present (far e.val) x.val := by
          by_contra no
          exact (mem_filter.mp he).2 ((adjIff e x).mpr no)
        obtain ⟨f,inc,_,cf⟩ := (presentIff _ _).mp here
        rw [hP]
        exact mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,cf⟩,J.mem_endVertices.mpr inc⟩
      have fiber : ∀ v ∈ P, ((univ.filter fun e : F => ¬ adj e x).filter
          fun e => far e.val = v).card ≤ r := by
        intro v _
        refine le_trans ?_ (mult v)
        apply card_le_card_of_injOn (fun e : F => e.val)
        · intro e he
          have eq : far e.val = v := (mem_filter.mp he).2
          exact J.mem_parallelEdges.mpr (eq ▸ hfar e.val e.property)
        · intro e _ e' _ same
          exact Subtype.ext same
      exact (card_le_mul_card_image_of_maps_to maps r fiber).trans (Nat.mul_le_mul_left r sizeP)
    rw [card_univ,Fintype.card_coe] at split
    omega
  obtain ⟨σ,good⟩ := perfect_matching_of_minDegree adj F.card (Fintype.card_coe F)
    ((Fintype.card_coe I).trans cardI) degA degB
  obtain ⟨c',hc'⟩ : ∃ c' : E → Fin D,
      c' = fun e => if h : e ∈ F then (σ ⟨e,h⟩).val else c e := ⟨_,rfl⟩
  have onF (e : E) (h : e ∈ F) : c' e = (σ ⟨e,h⟩).val := by
    simp only [hc',dite_eq_left h]
  have offF (e : E) (h : e ∉ F) : c' e = c e := by
    simp only [hc',dite_eq_right h]
  refine ⟨c',offF,?_,?_,?_⟩
  · intro e he f hf same
    rw [onF e he,onF f hf] at same
    exact congrArg Subtype.val (σ.injective (Subtype.ext same))
  · ext x
    constructor
    · intro hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      rw [onF e he,← hI]
      exact (σ ⟨e,he⟩).property
    · intro hx
      rw [← hI] at hx
      have value : c' (σ.symm ⟨x,hx⟩).val = x := by
        rw [onF _ (σ.symm ⟨x,hx⟩).property,Subtype.coe_eta,σ.apply_symm_apply]
      exact mem_image.mpr ⟨(σ.symm ⟨x,hx⟩).val,(σ.symm ⟨x,hx⟩).property,value⟩
  · intro e he f inc out eq
    have no := (adjIff _ _).mp (good ⟨e,he⟩)
    exact no ((presentIff _ _).mpr ⟨f,inc,out,eq.trans (onF e he)⟩)

/-- **Restoring one large link** (TeX lines 2673–2706). "Let `F = E_J(u,V_i)`
be one large link, with `|F| = ℓ ≥ 8aΔ`. Remove its detached edges from the
current coloring, and let `I` be their set of `ℓ` distinct colors. We will
restore the original edges of `F` by assigning the colors in `I` bijectively
to them. … Both parts have size `ℓ`, and the minimum degree is greater than
`ℓ/2`: an edge of `F` excludes at most `aΔ ≤ ℓ/8` colors, and a color is
excluded on fewer than `ℓ/2` edges of `F`. The same Hall argument gives the
required bijective assignment. Each color retains its size and its coverage
count on each original label."

Here `S` is the set of copies that are still detached, and `F ⊆ S` consists
of copies joining `u ∈ U` to `V_i`. The number `m` bounds the degrees in `V_i`
(it stands for `aΔ`), `n` bounds the color classes (it stands for
`e(J)/Δ + 5`, so a color occurs at no more than `2n` vertices), and `r` bounds
the multiplicities at `u`. The new coloring is proper with `F` restored, it
agrees with the old one outside `F`, on `F` it uses the old colors of `F`
bijectively, and class sizes, coverage of `U` and the coverage counts on all
labels are kept. -/
theorem restore_link [Fintype V] [Fintype E] (part : V → Option (Fin k)) {D : ℕ}
    (S F : Finset E) (sub : F ⊆ S) (u : V) (i : Fin k) (hu : part u = none)
    (link : ∀ e ∈ F, ∃ v, part v = some i ∧ J.Joins u v e)
    (c : E → Fin D) (proper : J.ProperDetached part S c) (m n r : ℕ) (nonempty : F.Nonempty)
    (degree : ∀ v, part v = some i → J.degree v ≤ m) (row : 8 * m ≤ F.card)
    (mult : ∀ v, J.multiplicity u v ≤ r)
    (classes : ∀ x, (univ.filter fun e => c e = x).card ≤ n)
    (col : 2 * (r * (2 * n)) < F.card) :
    ∃ c' : E → Fin D, J.ProperDetached part (S \ F) c' ∧ (∀ e, e ∉ F → c' e = c e) ∧
      (∀ e ∈ F, ∀ f ∈ F, c' e = c' f → e = f) ∧ F.image c' = F.image c ∧
      (∀ x, (univ.filter fun e => c' e = x).card = (univ.filter fun e => c e = x).card) ∧
      (∀ w, part w = none → ∀ x, (∃ e, J.Incident w e ∧ c e = x) →
        ∃ e, J.Incident w e ∧ c' e = x) ∧
      ∀ x j, J.detachedCover part (S \ F) c' x j = J.detachedCover part S c x j := by
  have exFar : ∀ e, ∃ v, e ∈ F → part v = some i ∧ J.Joins u v e := by
    intro e
    by_cases he : e ∈ F
    · obtain ⟨v,pv,jv⟩ := link e he
      exact ⟨v,fun _ => ⟨pv,jv⟩⟩
    · exact ⟨u,fun h => (he h).elim⟩
  choose far hfar using exFar
  have atU (e : E) (he : e ∈ F) : J.Incident u e := (J.incident_of_joins (hfar e he).2).1
  have atFar (e : E) (he : e ∈ F) : J.Incident (far e) e :=
    (J.incident_of_joins (hfar e he).2).2.1
  have endU (e : E) (he : e ∈ F) (w : V) (hw : J.Incident w e) (pw : part w = none) :
      w = u := by
    rcases (J.incident_of_joins (hfar e he).2).2.2 w hw with h | h
    · exact h
    · rw [h,(hfar e he).1] at pw
      exact absurd pw (Option.some_ne_none i)
  have endFar (e : E) (he : e ∈ F) (w : V) (hw : J.Incident w e) (pw : part w ≠ none) :
      w = far e := by
    rcases (J.incident_of_joins (hfar e he).2).2.2 w hw with h | h
    · rw [h] at pw
      exact (pw hu).elim
    · exact h
  have labelOf (e : E) (he : e ∈ F) (w : V) (hw : J.Incident w e) (j : Fin k)
      (pw : part w = some j) : j = i := by
    have ne : part w ≠ none := by
      rw [pw]
      exact Option.some_ne_none j
    have eq := endFar e he w hw ne
    rw [eq,(hfar e he).1] at pw
    exact (Option.some.inj pw).symm
  have injF : ∀ e ∈ F, ∀ f ∈ F, c e = c f → e = f := fun e he f hf same =>
    proper (atU e he) (atU f hf) (Or.inl hu) same
  obtain ⟨c',offF,injF',image,missing⟩ := J.link_assignment S F u far
    (fun e he => (hfar e he).2) c injF m n r nonempty (fun e he => degree _ (hfar e he).1) row
    mult classes col
  have old (e : E) (he : e ∈ F) : ∃ g ∈ F, c g = c' e := by
    have h : c' e ∈ F.image c := by
      rw [← image]
      exact mem_image_of_mem c' he
    obtain ⟨g,hg,eq⟩ := mem_image.mp h
    exact ⟨g,hg,eq⟩
  have new (e : E) (he : e ∈ F) : ∃ g ∈ F, c' g = c e := by
    have h : c e ∈ F.image c' := by
      rw [image]
      exact mem_image_of_mem c he
    obtain ⟨g,hg,eq⟩ := mem_image.mp h
    exact ⟨g,hg,eq⟩
  refine ⟨c',?_,offF,injF',image,?_,?_,?_⟩
  · -- properness with the link restored
    intro v e f he hf side same
    by_cases eF : e ∈ F
    · by_cases fF : f ∈ F
      · exact injF' e eF f fF same
      · exfalso
        rw [offF f fF] at same
        by_cases pv : part v = none
        · have vu := endU e eF v he pv
          obtain ⟨g,gF,cg⟩ := old e eF
          have fu : J.Incident u f := by
            rw [← vu]
            exact hf
          have eq : g = f := proper (atU g gF) fu (Or.inl hu) (cg.trans same)
          exact fF (eq ▸ gF)
        · have vfar := endFar e eF v he pv
          have fS : f ∉ S := by
            rcases side with none | ⟨_,fOut⟩
            · exact (pv none).elim
            · exact fun fIn => fOut (mem_sdiff.mpr ⟨fIn,fF⟩)
          have ff : J.Incident (far e) f := by
            rw [← vfar]
            exact hf
          exact missing e eF f ff fS same.symm
    · by_cases fF : f ∈ F
      · exfalso
        rw [offF e eF] at same
        by_cases pv : part v = none
        · have vu := endU f fF v hf pv
          obtain ⟨g,gF,cg⟩ := old f fF
          have eu : J.Incident u e := by
            rw [← vu]
            exact he
          have eq : g = e := proper (atU g gF) eu (Or.inl hu) (cg.trans same.symm)
          exact eF (eq ▸ gF)
        · have vfar := endFar f fF v hf pv
          have eS : e ∉ S := by
            rcases side with none | ⟨eOut,_⟩
            · exact (pv none).elim
            · exact fun eIn => eOut (mem_sdiff.mpr ⟨eIn,eF⟩)
          have ee : J.Incident (far f) e := by
            rw [← vfar]
            exact he
          exact missing f fF e ee eS same
      · rw [offF e eF,offF f fF] at same
        refine proper he hf ?_ same
        rcases side with none | ⟨eOut,fOut⟩
        · exact Or.inl none
        · exact Or.inr ⟨fun eIn => eOut (mem_sdiff.mpr ⟨eIn,eF⟩),
            fun fIn => fOut (mem_sdiff.mpr ⟨fIn,fF⟩)⟩
  · -- class sizes
    intro x
    have splitNew := card_filter_add_card_filter_not (s := univ.filter fun e => c' e = x)
      (fun e => e ∈ F)
    have splitOld := card_filter_add_card_filter_not (s := univ.filter fun e => c e = x)
      (fun e => e ∈ F)
    have inside : ((univ.filter fun e => c' e = x).filter fun e => e ∈ F).card =
        ((univ.filter fun e => c e = x).filter fun e => e ∈ F).card := by
      have e1 : (univ.filter fun e => c' e = x).filter (fun e => e ∈ F) =
          F.filter fun e => c' e = x := by
        ext e
        simp only [mem_filter,mem_univ,true_and]
        exact and_comm
      have e2 : (univ.filter fun e => c e = x).filter (fun e => e ∈ F) =
          F.filter fun e => c e = x := by
        ext e
        simp only [mem_filter,mem_univ,true_and]
        exact and_comm
      have h1 := card_fiber_of_injOn F c' injF' x
      have h2 := card_fiber_of_injOn F c injF x
      rw [image] at h1
      rw [e1,e2]
      exact h1.trans h2.symm
    have outside : ((univ.filter fun e => c' e = x).filter fun e => ¬ e ∈ F) =
        ((univ.filter fun e => c e = x).filter fun e => ¬ e ∈ F) := by
      ext e
      simp only [mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨h,eF⟩
        exact ⟨(offF e eF).symm.trans h,eF⟩
      · rintro ⟨h,eF⟩
        exact ⟨(offF e eF).trans h,eF⟩
    rw [outside] at splitNew
    omega
  · -- coverage of `U`
    rintro w pw x ⟨e,inc,ce⟩
    by_cases eF : e ∈ F
    · obtain ⟨g,gF,cg⟩ := new e eF
      have wu := endU e eF w inc pw
      refine ⟨g,?_,cg.trans ce⟩
      rw [wu]
      exact atU g gF
    · exact ⟨e,inc,(offF e eF).trans ce⟩
  · -- coverage counts on the labels
    intro x j
    unfold detachedCover
    by_cases hx : x ∈ F.image c ∧ j = i
    · obtain ⟨xI,ji⟩ := hx
      obtain ⟨e₀,e₀F,c₀⟩ := mem_image.mp xI
      have xI' : x ∈ F.image c' := by
        rw [image]
        exact xI
      obtain ⟨e₁,e₁F,c₁⟩ := mem_image.mp xI'
      have B : J.detachedEnds part S c x j = insert e₀ (J.detachedEnds part (S \ F) c' x j) := by
        ext e
        rw [mem_insert,J.mem_detachedEnds,J.mem_detachedEnds,mem_sdiff]
        constructor
        · rintro ⟨eS,ce,ex⟩
          by_cases eF : e ∈ F
          · exact Or.inl (injF e eF e₀ e₀F (ce.trans c₀.symm))
          · exact Or.inr ⟨⟨eS,eF⟩,(offF e eF).trans ce,ex⟩
        · rintro (eq | ⟨⟨eS,eF⟩,ce,ex⟩)
          · rw [eq,ji]
            exact ⟨sub e₀F,c₀,far e₀,atFar e₀ e₀F,(hfar e₀ e₀F).1⟩
          · exact ⟨eS,(offF e eF).symm.trans ce,ex⟩
      have notB : e₀ ∉ J.detachedEnds part (S \ F) c' x j := fun h =>
        (mem_sdiff.mp (J.mem_detachedEnds.mp h).1).2 e₀F
      have A : J.coveredRecipients part (S \ F) c' x j =
          insert (far e₁) (J.coveredRecipients part S c x j) := by
        ext v
        rw [mem_insert,J.mem_coveredRecipients,J.mem_coveredRecipients]
        constructor
        · rintro ⟨pv,e,inc,out,ce⟩
          by_cases eF : e ∈ F
          · left
            have same : e = e₁ := injF' e eF e₁ e₁F (ce.trans c₁.symm)
            have ne : part v ≠ none := by
              rw [pv]
              exact Option.some_ne_none j
            rw [← same]
            exact endFar e eF v inc ne
          · right
            have eS : e ∉ S := fun eIn => out (mem_sdiff.mpr ⟨eIn,eF⟩)
            exact ⟨pv,e,inc,eS,(offF e eF).symm.trans ce⟩
        · rintro (eq | ⟨pv,e,inc,eS,ce⟩)
          · rw [eq,ji]
            exact ⟨(hfar e₁ e₁F).1,e₁,atFar e₁ e₁F,fun h => (mem_sdiff.mp h).2 e₁F,c₁⟩
          · have eF : e ∉ F := fun h => eS (sub h)
            exact ⟨pv,e,inc,fun h => eS (mem_sdiff.mp h).1,(offF e eF).trans ce⟩
      have notA : far e₁ ∉ J.coveredRecipients part S c x j := by
        intro h
        obtain ⟨_,f,inc,fS,cf⟩ := J.mem_coveredRecipients.mp h
        exact missing e₁ e₁F f inc fS (cf.trans c₁.symm)
      rw [A,B,card_insert_of_notMem notA,card_insert_of_notMem notB]
      omega
    · have A : J.coveredRecipients part (S \ F) c' x j = J.coveredRecipients part S c x j := by
        ext v
        rw [J.mem_coveredRecipients,J.mem_coveredRecipients]
        constructor
        · rintro ⟨pv,e,inc,out,ce⟩
          have eF : e ∉ F := by
            intro eF
            apply hx
            refine ⟨?_,labelOf e eF v inc j pv⟩
            rw [← image,← ce]
            exact mem_image_of_mem c' eF
          exact ⟨pv,e,inc,fun eIn => out (mem_sdiff.mpr ⟨eIn,eF⟩),(offF e eF).symm.trans ce⟩
        · rintro ⟨pv,e,inc,eS,ce⟩
          have eF : e ∉ F := fun h => eS (sub h)
          exact ⟨pv,e,inc,fun h => eS (mem_sdiff.mp h).1,(offF e eF).trans ce⟩
      have B : J.detachedEnds part (S \ F) c' x j = J.detachedEnds part S c x j := by
        ext e
        rw [J.mem_detachedEnds,J.mem_detachedEnds,mem_sdiff]
        constructor
        · rintro ⟨⟨eS,eF⟩,ce,ex⟩
          exact ⟨eS,(offF e eF).symm.trans ce,ex⟩
        · rintro ⟨eS,ce,v,inc,pv⟩
          have eF : e ∉ F := by
            intro eF
            apply hx
            refine ⟨?_,labelOf e eF v inc j pv⟩
            rw [← ce]
            exact mem_image_of_mem c eF
          exact ⟨⟨eS,eF⟩,(offF e eF).trans ce,v,inc,pv⟩
      rw [A,B]

end Multigraph

end Overfull.V64
