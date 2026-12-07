import Overfull.V64FiveLabelsNotions
import Overfull.ColorCircuits
import Overfull.FourContract

/-! The first half of the proof of Lemma 4.3 (lines 1748–1757 of the TeX):
conditions (2) and (3) exclude a decomposition into compatible circuits. At a
label of degree `2h` a decomposition makes `h` visits, and the designated
forbidden part has `h` incidences, at most one in each visit. Hence every
circuit alternates in color. A digon cannot alternate, an alternating
circuit has even length, and on at most five labels its length is four. -/

namespace Overfull.V64.FiveLabels

open ContractCircuit
open scoped Classical
open private portCount count_circuit from Overfull.FourLabel
open private route_length from Overfull.ColorCircuits
open private route_supported positive from Overfull.FourContract

variable {V P E : Type*}

/-- A compatible circuit uses at most one incidence of a forbidden part. -/
theorem partSize_circuit_le (A : System V P E) (c : Circuit A) (p : Port V P) :
    partSize A c.edges p ≤ 1 := by
  have h := count_circuit A c p
  unfold portCount at h
  unfold partSize incidences
  convert h

/-- The incidences of a walk at a label: two for each internal visit and one
for each end at the label. -/
theorem labelDegree_route (A : System V P E) {a b : Port V P} {es : Multiset E}
    {vs : Multiset V} (r : Route A a b es vs) (v : V) :
    labelDegree A es v =
      2 * vs.count v + (if a.1 = v then 1 else 0) + (if b.1 = v then 1 else 0) := by
  induction r with
  | forward e => simp [labelDegree, incidences_singleton]
  | backward e => simp [labelDegree, incidences_singleton, add_comm]
  | @join a b c d es fs ks js _ _ same _ ih jh =>
    have add : labelDegree A (es + fs) v = labelDegree A es v + labelDegree A fs v :=
      incidences_add A es fs _
    rw [add, ih, jh]
    simp only [Multiset.count_add, Multiset.count_singleton, ← same]
    by_cases hit : b.1 = v
    · simp [hit]; omega
    · simp [hit, Ne.symm hit]; omega

/-- A compatible circuit has two incidences at each label it visits and
none elsewhere. -/
theorem labelDegree_circuit (A : System V P E) (c : Circuit A) (v : V) :
    labelDegree A c.edges v = 2 * (c.start.1 ::ₘ c.interior).count v := by
  rw [labelDegree_route A c.walk, Multiset.count_cons, c.closed]
  by_cases h : c.start.1 = v
  · simp [h]; omega
  · simp [h, Ne.symm h]

/-- In one compatible circuit a forbidden part at `v` has at most half of
the incidences at `v`: compatibility permits at most one of them in the
visit. -/
theorem two_partSize_le (A : System V P E) (c : Circuit A) (v : V) (p : P) :
    2 * partSize A c.edges (v,p) ≤ labelDegree A c.edges v := by
  have one := partSize_circuit_le A c (v,p)
  have le : partSize A c.edges (v,p) ≤ labelDegree A c.edges v :=
    incidences_mono A c.edges _ _
      (fun e _ => ⟨fun h => congrArg Prod.fst h, fun h => congrArg Prod.fst h⟩)
  have deg := labelDegree_circuit A c v
  omega

private theorem tight_terms {α : Type*} (f g : α → ℕ) (cs : List α)
    (le : ∀ c ∈ cs, f c ≤ g c) :
    (cs.map f).sum ≤ (cs.map g).sum ∧
      ((cs.map g).sum ≤ (cs.map f).sum → ∀ c ∈ cs, f c = g c) := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    obtain ⟨sum, tight⟩ := ih (fun c hc => le c (List.mem_cons_of_mem a hc))
    have ha := le a (by simp)
    simp only [List.map_cons, List.sum_cons]
    refine ⟨by omega, fun total c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | later
    · omega
    · exact tight (by omega) c later

private theorem sum_two_mul {α : Type*} (h : α → ℕ) (cs : List α) :
    (cs.map fun d => 2 * h d).sum = 2 * (cs.map h).sum := by
  induction cs with
  | nil => simp
  | cons a cs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem mem_of_mem_circuit (A : System V P E) (cs : List (Circuit A)) {c : Circuit A}
    (hc : c ∈ cs) {e : E} (he : e ∈ c.edges) : e ∈ (cs.map Circuit.edges).sum := by
  induction cs with
  | nil => simp at hc
  | cons a cs ih =>
    simp only [List.map_cons, List.sum_cons, Multiset.mem_add]
    rcases List.mem_cons.mp hc with rfl | later
    · exact Or.inl he
    · exact Or.inr (ih later)

/-- Lines 1748–1753. Under condition (2) every circuit of a compatible circuit
decomposition alternates in color: each visit uses one incidence of each
color. -/
theorem alternating_of_decomposition (A : System V P E) (es : Multiset E) (T : Finset V)
    (col : V → V → Bool)
    (supported : ∀ e ∈ es, (A.left e).1 ∈ T ∧ (A.right e).1 ∈ T)
    (two : BalancedParts A es T col) (cs : List (Circuit A))
    (cover : (cs.map Circuit.edges).sum = es) :
    ∀ c ∈ cs, Alternating A col c.edges := by
  intro c hc v
  have sub : ∀ e ∈ c.edges, e ∈ es := fun e he => cover ▸ mem_of_mem_circuit A cs hc he
  by_cases hv : v ∈ T
  · obtain ⟨bal, b, p, part⟩ := two v hv
    have each : ∀ d ∈ cs, 2 * partSize A d.edges (v,p) ≤ labelDegree A d.edges v :=
      fun d _ => two_partSize_le A d v p
    have degSum : (cs.map fun d => labelDegree A d.edges v).sum = labelDegree A es v := by
      rw [← cover]
      exact (incidences_sum A Circuit.edges cs _).symm
    have partSum : (cs.map fun d => partSize A d.edges (v,p)).sum = partSize A es (v,p) := by
      rw [← cover]
      exact (incidences_sum A Circuit.edges cs _).symm
    have whole := partSize_of_colorIsPart A es col v b p part
    have deg := labelDegree_eq A es col v
    have total : (cs.map fun d => labelDegree A d.edges v).sum ≤
        (cs.map fun d => 2 * partSize A d.edges (v,p)).sum := by
      rw [sum_two_mul, degSum, partSum]
      cases b <;> omega
    have eq := (tight_terms _ _ cs each).2 total c hc
    have partC := partSize_of_colorIsPart A c.edges col v b p (part.mono A sub)
    have degC := labelDegree_eq A c.edges col v
    cases b <;> omega
  · have zero (b : Bool) : colorDegree A c.edges col b v = 0 := by
      apply incidences_eq_zero
      intro e he
      obtain ⟨l, r⟩ := supported e (sub e he)
      exact ⟨fun h => hv (h.1 ▸ l), fun h => hv (h.1 ▸ r)⟩
    rw [zero true, zero false]

/-- Each edge of color `b` has two incidences of color `b`. -/
theorem sum_colorDegree (A : System V P E) (X : Multiset E) (T : Finset V)
    (col : V → V → Bool) (b : Bool)
    (supported : ∀ e ∈ X, (A.left e).1 ∈ T ∧ (A.right e).1 ∈ T) :
    ∑ v ∈ T, colorDegree A X col b v = 2 * X.countP (fun e => edgeColor A col e = b) := by
  induction X using Multiset.induction_on with
  | empty => simp [colorDegree, incidences_zero]
  | cons e X ih =>
    obtain ⟨hl, hr⟩ := supported e (Multiset.mem_cons_self _ _)
    have rest := ih (fun x hx => supported x (Multiset.mem_cons_of_mem hx))
    simp only [colorDegree, incidences_cons, Finset.sum_add_distrib] at rest ⊢
    rw [rest, Multiset.countP_cons]
    by_cases c : edgeColor A col e = b
    · simp [c, hl, hr]; omega
    · simp [c]

/-- An alternating edge set has as many red as blue edges, so its size is
even. -/
theorem card_of_alternating (A : System V P E) (X : Multiset E) (T : Finset V)
    (col : V → V → Bool)
    (supported : ∀ e ∈ X, (A.left e).1 ∈ T ∧ (A.right e).1 ∈ T)
    (alt : Alternating A col X) :
    X.card = 2 * X.countP (fun e => edgeColor A col e = true) ∧
      X.countP (fun e => edgeColor A col e = true) =
        X.countP (fun e => edgeColor A col e = false) := by
  have red := sum_colorDegree A X T col true supported
  have blue := sum_colorDegree A X T col false supported
  have same : ∑ v ∈ T, colorDegree A X col true v = ∑ v ∈ T, colorDegree A X col false v :=
    Finset.sum_congr rfl (fun v _ => alt v)
  have split := Multiset.card_eq_countP_add_countP (fun e => edgeColor A col e = true) X
  have other : X.countP (fun e => ¬edgeColor A col e = true) =
      X.countP (fun e => edgeColor A col e = false) :=
    Multiset.countP_congr rfl (fun e _ => by simp)
  constructor <;> omega

/-- The length of a compatible circuit is at most the number of labels. -/
theorem circuit_card_le (A : System V P E) (c : Circuit A) (T : Finset V)
    (supported : ∀ e ∈ c.edges, (A.left e).1 ∈ T ∧ (A.right e).1 ∈ T) :
    c.edges.card ≤ T.card := by
  have len := route_length A c.walk
  obtain ⟨hs, _, hi⟩ := route_supported A c.walk (· ∈ T) supported
  have sub : (c.start.1 ::ₘ c.interior) ≤ T.val :=
    (Multiset.le_iff_subset c.simple).mpr (by
      intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | h
      · exact hs
      · exact hi x h)
  have bound := Multiset.card_le_card sub
  rw [Multiset.card_cons] at bound
  change _ ≤ T.card at bound
  omega

theorem incidences_pos_of_mem (A : System V P E) (es : Multiset E)
    (test : E → Port V P → Prop) {e : E} (he : e ∈ es)
    (hit : test e (A.left e) ∨ test e (A.right e)) : 0 < incidences A es test := by
  obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem he
  rw [incidences_cons]
  rcases hit with l | r
  · rw [ite_eq_left l]; omega
  · rw [ite_eq_left r]; omega

/-- A digon cannot alternate, because each parallel class is monochromatic
(lines 1753–1754). -/
theorem digon_not_alternating (A : System V P E) (col : V → V → Bool)
    (coloring : ClassColoring col) (X : Multiset E) (card : X.card = 2)
    (loopless : ∀ e ∈ X, (A.left e).1 ≠ (A.right e).1) (alt : Alternating A col X)
    {a b : E} (ha : a ∈ X) (ca : edgeColor A col a = true) (hb : b ∈ X)
    (cb : edgeColor A col b = false) : False := by
  have only : ∀ g ∈ X, edgeColor A col g = false → g = b := by
    obtain ⟨u, w, rfl⟩ := Multiset.card_eq_two.mp card
    intro g hg cg
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha hb hg
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hg with rfl | rfl <;>
      first | rfl | (exfalso; simp_all)
  have blueAt (x : V) (at' : (A.left a).1 = x ∨ (A.right a).1 = x) :
      (A.left b).1 = x ∨ (A.right b).1 = x := by
    have red : 0 < colorDegree A X col true x :=
      incidences_pos_of_mem A X _ ha (at'.elim (fun h => Or.inl ⟨h, ca⟩) (fun h => Or.inr ⟨h, ca⟩))
    rw [alt x] at red
    obtain ⟨g, hg, hit⟩ := incidences_pos A X _ red
    have gb : g = b := only g hg (hit.elim (fun h => h.2) (fun h => h.2))
    subst gb
    exact hit.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have loop := loopless a ha
  have same : edgeColor A col b = edgeColor A col a := by
    unfold edgeColor
    rcases blueAt _ (Or.inl rfl) with l | r <;> rcases blueAt _ (Or.inr rfl) with l' | r'
    · exact (loop (l.symm.trans l')).elim
    · rw [l, r']
    · rw [l', r]; exact coloring _ _
    · exact (loop (r.symm.trans r')).elim
  rw [ca, cb] at same
  exact Bool.noConfusion same

theorem card_sum_circuits (A : System V P E) (cs : List (Circuit A))
    (four : ∀ c ∈ cs, c.edges.card = 4) : (cs.map Circuit.edges).sum.card = 4 * cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have here := four c (by simp)
    have rest := ih (fun d hd => four d (List.mem_cons_of_mem c hd))
    simp only [List.map_cons, List.sum_cons, Multiset.card_add, List.length_cons, here, rest]
    omega

/-- In a system with condition (2) on at most five labels, every compatible
circuit of a decomposition is an alternating four-cycle (lines 1753–1756). -/
theorem four_cycles_of_decomposition (A : System V P E) (es : Multiset E) (T : Finset V)
    (small : T.card ≤ 5)
    (supported : ∀ e ∈ es, (A.left e).1 ∈ T ∧ (A.right e).1 ∈ T)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1)
    (col : V → V → Bool) (coloring : ClassColoring col) (two : BalancedParts A es T col)
    (cs : List (Circuit A)) (cover : (cs.map Circuit.edges).sum = es) :
    ∀ c ∈ cs, c.edges.card = 4 ∧ Alternating A col c.edges := by
  intro c hc
  have alt := alternating_of_decomposition A es T col supported two cs cover c hc
  have sub : ∀ e ∈ c.edges, e ∈ es := fun e he => cover ▸ mem_of_mem_circuit A cs hc he
  have sup : ∀ e ∈ c.edges, (A.left e).1 ∈ T ∧ (A.right e).1 ∈ T :=
    fun e he => supported e (sub e he)
  obtain ⟨cardEq, same⟩ := card_of_alternating A c.edges T col sup alt
  have pos : 0 < c.edges.card := positive c.walk
  have le : c.edges.card ≤ T.card := circuit_card_le A c T sup
  have notTwo : c.edges.card ≠ 2 := by
    intro digon
    obtain ⟨a, ha, ca⟩ := Multiset.countP_pos.mp
      (by omega : 0 < c.edges.countP (fun e => edgeColor A col e = true))
    obtain ⟨b, hb, cb⟩ := Multiset.countP_pos.mp
      (by omega : 0 < c.edges.countP (fun e => edgeColor A col e = false))
    exact digon_not_alternating A col coloring c.edges digon
      (fun e he => loopless e (sub e he)) alt ha ca hb cb
  exact ⟨by omega, alt⟩

/-- Lemma 4.3, first direction (lines 1748–1757). Conditions (2) and (3) for a
red–blue coloring of the parallel classes of a loopless system on at most
five labels exclude a decomposition into compatible circuits. -/
theorem no_decomposition_of_conditions (A : System V P E) (es : Multiset E) (T : Finset V)
    (small : T.card ≤ 5)
    (supported : ∀ e ∈ es, (A.left e).1 ∈ T ∧ (A.right e).1 ∈ T)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1)
    (col : V → V → Bool) (coloring : ClassColoring col) (two : BalancedParts A es T col)
    (three : es.card % 4 = 2) : ¬HasDecomposition A es := by
  rintro ⟨cs, cover⟩
  have four := four_cycles_of_decomposition A es T small supported loopless col coloring two
    cs cover
  have total := card_sum_circuits A cs (fun c hc => (four c hc).1)
  rw [cover] at total
  omega

end Overfull.V64.FiveLabels
