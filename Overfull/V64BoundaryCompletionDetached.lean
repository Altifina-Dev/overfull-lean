import Overfull.V64Balance
import Overfull.V64BoundaryCompletionLinkReturn
import Overfull.V64BoundaryCompletionQuotient

/-! The detached graph `J*` as a multigraph, and the passage from its proper
colorings to the description on `J` used in `LinkStep` and `LinkReturn`
(TeX lines 2067–2073): "For every edge `e = uv` in a large link `E_J(u,V_i)`,
replace its endpoint `v` by a new degree-one vertex `x_e`, assign `x_e` label
`i`, and record `v` as its original recipient. Use distinct vertices `x_e`
for distinct edges `e`".

The set `Dt` consists of the copies to be detached. Each of them joins a
vertex of `U` to a vertex outside `U`. The vertices of `J*` are the vertices
of `J` and one private end for every copy of `Dt`; the copies keep their
names. With this graph the last step of the proof of Theorem 4.1 reads: a
balanced proper coloring of `J*` with the correct parities gives the coloring
of the first alternative. -/

namespace Overfull.V64

open Finset
open scoped Classical

namespace Multigraph

variable {V E : Type*} (J : Multigraph V E) {k : ℕ}

/-- The detached graph `J*`: a copy of `Dt` keeps its end in `U` (the end
with `part = none`) and its other end is replaced by the private end
`.inr e`. If the first end is in `U`, the second end is replaced; otherwise
the first end is. -/
noncomputable def detach (part : V → Option (Fin k)) (Dt : Finset E) :
    Multigraph (V ⊕ Dt) E where
  ends e :=
    if h : e ∈ Dt then
      if part (J.ends e).1 = none then (.inl (J.ends e).1, .inr ⟨e,h⟩)
      else (.inr ⟨e,h⟩, .inl (J.ends e).2)
    else (.inl (J.ends e).1, .inl (J.ends e).2)
  loopless e := by
    split_ifs
    · exact Sum.inl_ne_inr
    · exact Sum.inr_ne_inl
    · exact fun eq => J.loopless e (Sum.inl.inj eq)

/-- The labels in `J*`: a vertex of `J` keeps its label, and a private end
has the label of its original recipient, the end of its copy outside `U`. -/
def detachLabel (part : V → Option (Fin k)) (Dt : Finset E) : V ⊕ Dt → Option (Fin k)
  | .inl v => part v
  | .inr e => if part (J.ends e.val).1 = none then part (J.ends e.val).2
      else part (J.ends e.val).1

/-- A private end meets exactly its own copy. -/
theorem detach_incident_inr (part : V → Option (Fin k)) (Dt : Finset E) (d : Dt) (e : E) :
    (J.detach part Dt).Incident (.inr d) e ↔ d.val = e := by
  unfold Incident detach
  by_cases h : e ∈ Dt
  · by_cases p : part (J.ends e).1 = none
    · simp only [dite_eq_left h,ite_eq_left p]
      constructor
      · rintro (x | x)
        · exact absurd x Sum.inr_ne_inl
        · exact congrArg Subtype.val (Sum.inr.inj x)
      · intro eq
        exact Or.inr (congrArg Sum.inr (Subtype.ext eq))
    · simp only [dite_eq_left h,ite_eq_right p]
      constructor
      · rintro (x | x)
        · exact congrArg Subtype.val (Sum.inr.inj x)
        · exact absurd x Sum.inr_ne_inl
      · intro eq
        exact Or.inl (congrArg Sum.inr (Subtype.ext eq))
  · simp only [dite_eq_right h]
    constructor
    · rintro (x | x)
      · exact absurd x Sum.inr_ne_inl
      · exact absurd x Sum.inr_ne_inl
    · intro eq
      exact (h (eq ▸ d.property)).elim

theorem detach_ends_out (part : V → Option (Fin k)) (Dt : Finset E) {e : E} (h : e ∉ Dt) :
    (J.detach part Dt).ends e = (.inl (J.ends e).1, .inl (J.ends e).2) := by
  unfold detach
  simp only [dite_eq_right h]

theorem detach_ends_first (part : V → Option (Fin k)) (Dt : Finset E) {e : E} (h : e ∈ Dt)
    (p : part (J.ends e).1 = none) :
    (J.detach part Dt).ends e = (.inl (J.ends e).1, .inr ⟨e,h⟩) := by
  unfold detach
  simp only [dite_eq_left h,ite_eq_left p]

theorem detach_ends_second (part : V → Option (Fin k)) (Dt : Finset E) {e : E} (h : e ∈ Dt)
    (p : ¬ part (J.ends e).1 = none) :
    (J.detach part Dt).ends e = (.inr ⟨e,h⟩, .inl (J.ends e).2) := by
  unfold detach
  simp only [dite_eq_left h,ite_eq_right p]

/-- A vertex of `J` meets in `J*` the copies that it meets in `J`, except the
detached copies of which it is the recipient. -/
theorem detach_incident_inl (part : V → Option (Fin k)) (Dt : Finset E)
    (hubs : ∀ e ∈ Dt, ∃ u i, part u = none ∧ J.InLink part u i e) (w : V) (e : E) :
    (J.detach part Dt).Incident (.inl w) e ↔ J.Incident w e ∧ (e ∈ Dt → part w = none) := by
  unfold Incident
  by_cases h : e ∈ Dt
  · obtain ⟨u,i,hu,v,pv,joins⟩ := hubs e h
    have vNone : part v ≠ none := by
      rw [pv]
      exact Option.some_ne_none i
    rcases joins with ends | ends
    · have e1 : (J.ends e).1 = u := congrArg Prod.fst ends
      have e2 : (J.ends e).2 = v := congrArg Prod.snd ends
      have p : part (J.ends e).1 = none := by
        rw [e1]
        exact hu
      rw [J.detach_ends_first part Dt h p]
      constructor
      · rintro (x | x)
        · have wu : w = (J.ends e).1 := Sum.inl.inj x
          refine ⟨Or.inl wu,fun _ => ?_⟩
          rw [wu]
          exact p
        · exact absurd x Sum.inl_ne_inr
      · rintro ⟨x | x,inU⟩
        · exact Or.inl (congrArg Sum.inl x)
        · have bad : part v = none := by
            rw [← e2,← x]
            exact inU h
          exact absurd bad vNone
    · have e1 : (J.ends e).1 = v := congrArg Prod.fst ends
      have e2 : (J.ends e).2 = u := congrArg Prod.snd ends
      have p : ¬ part (J.ends e).1 = none := by
        rw [e1]
        exact vNone
      rw [J.detach_ends_second part Dt h p]
      constructor
      · rintro (x | x)
        · exact absurd x Sum.inl_ne_inr
        · have wu : w = (J.ends e).2 := Sum.inl.inj x
          refine ⟨Or.inr wu,fun _ => ?_⟩
          rw [wu,e2]
          exact hu
      · rintro ⟨x | x,inU⟩
        · have bad : part v = none := by
            rw [← e1,← x]
            exact inU h
          exact absurd bad vNone
        · exact Or.inr (congrArg Sum.inl x)
  · rw [J.detach_ends_out part Dt h]
    constructor
    · rintro (x | x)
      · exact ⟨Or.inl (Sum.inl.inj x),fun hd => (h hd).elim⟩
      · exact ⟨Or.inr (Sum.inl.inj x),fun hd => (h hd).elim⟩
    · rintro ⟨x | x,_⟩
      · exact Or.inl (congrArg Sum.inl x)
      · exact Or.inr (congrArg Sum.inl x)

/-- A proper coloring of `J*` is proper in the sense of `ProperDetached`. -/
theorem properDetached_of_detach {C : Type*} (part : V → Option (Fin k)) (Dt : Finset E)
    (hubs : ∀ e ∈ Dt, ∃ u i, part u = none ∧ J.InLink part u i e) (c : E → C)
    (proper : (J.detach part Dt).Proper c) : J.ProperDetached part Dt c := by
  intro v e f he hf side same
  have attached (g : E) (hg : J.Incident v g) (out : part v = none ∨ g ∉ Dt) :
      (J.detach part Dt).Incident (.inl v) g :=
    (J.detach_incident_inl part Dt hubs v g).mpr
      ⟨hg,fun gD => out.elim id fun no => (no gD).elim⟩
  exact proper (attached e he (side.imp id And.left)) (attached f hf (side.imp id And.right)) same

/-- The label of a private end: the label `i` of the link of its copy. -/
theorem detachLabel_inr (part : V → Option (Fin k)) (Dt : Finset E)
    (hubs : ∀ e ∈ Dt, ∃ u i, part u = none ∧ J.InLink part u i e) (d : Dt) (j : Fin k) :
    J.detachLabel part Dt (.inr d) = some j ↔ ∃ v, J.Incident v d.val ∧ part v = some j := by
  obtain ⟨u,i,hu,v,pv,joins⟩ := hubs d.val d.property
  obtain ⟨_,incV,only⟩ := J.incident_of_joins joins
  have label : J.detachLabel part Dt (.inr d) = some i := by
    show (if part (J.ends d.val).1 = none then part (J.ends d.val).2
      else part (J.ends d.val).1) = some i
    rcases joins with ends | ends
    · rw [ends,ite_eq_left hu]
      exact pv
    · have p : ¬ part v = none := by
        rw [pv]
        exact Option.some_ne_none i
      rw [ends,ite_eq_right p]
      exact pv
  rw [label]
  constructor
  · intro eq
    exact ⟨v,incV,pv.trans eq⟩
  · rintro ⟨w,incW,pw⟩
    rcases only w incW with wu | wv
    · rw [wu,hu] at pw
      exact absurd pw.symm (Option.some_ne_none j)
    · rw [wv,pv] at pw
      exact pw

/-- Coverage in `J*`, counted on `J`: the number of vertices with label `i`
covered by a color is the number `detachedCover` of `LinkStep`. -/
theorem coverCount_detach [Fintype V] {C : Type*} (part : V → Option (Fin k)) (Dt : Finset E)
    (hubs : ∀ e ∈ Dt, ∃ u i, part u = none ∧ J.InLink part u i e) (c : E → C) (x : C)
    (i : Fin k) :
    (J.detach part Dt).coverCount c x (fun w => J.detachLabel part Dt w = some i) =
      J.detachedCover part Dt c x i := by
  obtain ⟨q,hq⟩ : ∃ q : V ⊕ Dt → Prop, ∀ w, q w ↔ (J.detachLabel part Dt w = some i ∧
      ∃ e, (J.detach part Dt).Incident w e ∧ c e = x) := ⟨_,fun _ => Iff.rfl⟩
  have step : (J.detach part Dt).coverCount c x (fun w => J.detachLabel part Dt w = some i) =
      (univ.filter q).card := by
    unfold Multigraph.coverCount
    congr 1
    ext w
    simp only [mem_filter,mem_univ,true_and,hq]
  rw [step,card_filter_sumType]
  unfold detachedCover
  congr 1
  · apply card_bij (fun v _ => v)
    · intro v hv
      obtain ⟨pv,e,inc,ce⟩ := (hq _).mp (mem_filter.mp hv).2
      have inJ := (J.detach_incident_inl part Dt hubs v e).mp inc
      have pv' : part v = some i := pv
      refine J.mem_coveredRecipients.mpr ⟨pv',e,inJ.1,fun eD => ?_,ce⟩
      have inU := inJ.2 eD
      rw [pv'] at inU
      exact Option.some_ne_none i inU
    · intro v _ v' _ eq
      exact eq
    · intro v hv
      obtain ⟨pv,e,inc,out,ce⟩ := J.mem_coveredRecipients.mp hv
      exact ⟨v,mem_filter.mpr ⟨mem_univ v,(hq _).mpr ⟨pv,e,
        (J.detach_incident_inl part Dt hubs v e).mpr ⟨inc,fun eD => (out eD).elim⟩,ce⟩⟩,rfl⟩
  · apply card_bij (fun (d : Dt) _ => d.val)
    · intro d hd
      obtain ⟨label,e,inc,ce⟩ := (hq _).mp (mem_filter.mp hd).2
      have eq := (J.detach_incident_inr part Dt d e).mp inc
      rw [← eq] at ce
      exact J.mem_detachedEnds.mpr ⟨d.property,ce,(J.detachLabel_inr part Dt hubs d i).mp label⟩
    · intro d _ d' _ eq
      exact Subtype.ext eq
    · intro e he
      obtain ⟨eD,ce,ex⟩ := J.mem_detachedEnds.mp he
      exact ⟨⟨e,eD⟩,mem_filter.mpr ⟨mem_univ _,(hq _).mpr
        ⟨(J.detachLabel_inr part Dt hubs ⟨e,eD⟩ i).mpr ex,e,
        (J.detach_incident_inr part Dt ⟨e,eD⟩ e).mpr rfl,ce⟩⟩,rfl⟩

/-- **The coloring of `J` from the coloring of `J*`** (TeX lines 2673–2708).
A proper edge `Δ`-coloring of the detached graph in which every color covers
`U`, the number of vertices with label `i` covered by a color has the parity
of `|V_i|`, and every color class has at most `e(J)/Δ + 5` edges, gives a
proper edge `Δ`-coloring of `J` in which every color covers `U` and misses an
even number of vertices of each `V_i`. The remaining hypotheses are those of
`restore_large_links`. -/
theorem coloring_of_detach [Fintype V] [Fintype E] (part : V → Option (Fin k)) {D r : ℕ}
    {a : ℝ} (hD : 0 < D) (Dt : Finset E)
    (hubs : ∀ e ∈ Dt, ∃ u i, part u = none ∧ J.InLink part u i e)
    (large : ∀ u i, part u = none → ∀ e ∈ Dt, J.InLink part u i e →
      8 * a * D ≤ ((Dt.filter (J.InLink part u i)).card : ℝ))
    (lowDegree : ∀ v, part v ≠ none → (J.degree v : ℝ) ≤ a * D)
    (mult : J.MultiplicityLE r)
    (fewEdges : (r : ℝ) * Fintype.card E ≤ a * (D : ℝ) ^ 2)
    (ratio : 5 * (r : ℝ) < a * D)
    (c : E → Fin D) (proper : (J.detach part Dt).Proper c)
    (sizes : ∀ x, ((univ.filter fun e => c e = x).card : ℝ) ≤ (Fintype.card E : ℝ) / D + 5)
    (coversU : ∀ w, J.detachLabel part Dt w = none →
      ∀ x, ∃ e, (J.detach part Dt).Incident w e ∧ c e = x)
    (parity : ∀ x j,
      (J.detach part Dt).coverCount c x (fun w => J.detachLabel part Dt w = some j) % 2 =
        (univ.filter fun v => part v = some j).card % 2) :
    ∃ c' : E → Fin D, J.Proper c' ∧
      (∀ w, part w = none → ∀ x, ∃ e, J.Incident w e ∧ c' e = x) ∧
      ∀ j x, Even (univ.filter fun v => part v = some j ∧
        ¬ ∃ e, J.Incident v e ∧ c' e = x).card := by
  apply J.coloring_of_detached part hD Dt hubs large lowDegree mult fewEdges ratio c
    (J.properDetached_of_detach part Dt hubs c proper) sizes
  · intro w pw x
    obtain ⟨e,inc,ce⟩ := coversU (.inl w) pw x
    exact ⟨e,((J.detach_incident_inl part Dt hubs w e).mp inc).1,ce⟩
  · intro x j
    rw [← J.coverCount_detach part Dt hubs c x j]
    exact parity x j

/-- The first alternative of Theorem 4.1 from a coloring of the detached
boundary graph: `coloring_of_detach` for the boundary graph `J` of `G`. The
hypotheses `lowDegree` and `fewEdges` are the second and third bounds of
Theorem 4.1. -/
theorem boundaryColoring_of_detach [Fintype V] [Fintype E] (G : Multigraph V E)
    (part : V → Option (Fin k)) {D r : ℕ} {a : ℝ} (hD : 0 < D)
    (Dt : Finset (G.boundaryCopies part))
    (hubs : ∀ e ∈ Dt, ∃ u i, part u = none ∧ (G.boundaryGraph part).InLink part u i e)
    (large : ∀ u i, part u = none → ∀ e ∈ Dt, (G.boundaryGraph part).InLink part u i e →
      8 * a * D ≤ ((Dt.filter ((G.boundaryGraph part).InLink part u i)).card : ℝ))
    (lowDegree : ∀ v, part v ≠ none → ((G.boundaryGraph part).degree v : ℝ) ≤ a * D)
    (mult : (G.boundaryGraph part).MultiplicityLE r)
    (fewEdges : (r : ℝ) * (G.boundaryCopies part).card ≤ a * (D : ℝ) ^ 2)
    (ratio : 5 * (r : ℝ) < a * D)
    (c : G.boundaryCopies part → Fin D)
    (proper : ((G.boundaryGraph part).detach part Dt).Proper c)
    (sizes : ∀ x, ((univ.filter fun e => c e = x).card : ℝ) ≤
      ((G.boundaryCopies part).card : ℝ) / D + 5)
    (coversU : ∀ w, (G.boundaryGraph part).detachLabel part Dt w = none →
      ∀ x, ∃ e, ((G.boundaryGraph part).detach part Dt).Incident w e ∧ c e = x)
    (parity : ∀ x j, ((G.boundaryGraph part).detach part Dt).coverCount c x
        (fun w => (G.boundaryGraph part).detachLabel part Dt w = some j) % 2 =
      (univ.filter fun v => part v = some j).card % 2) :
    G.BoundaryColoring D part := by
  obtain ⟨c',h1,h2,h3⟩ := (G.boundaryGraph part).coloring_of_detach part hD Dt hubs large
    lowDegree mult (by rw [Fintype.card_coe]; exact fewEdges) ratio c proper
    (by intro x; rw [Fintype.card_coe]; exact sizes x) coversU parity
  exact ⟨c',h1,h2,fun i x => by convert h3 i x⟩

end Multigraph

end Overfull.V64
