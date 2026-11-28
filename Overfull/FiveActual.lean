import Overfull.FiveColors

/-! The complete-support branch for loopless endpoint-port systems.
An irreducible residual admits no removal of a nonempty compatible
circuit that preserves its cut inequalities. -/

namespace Overfull.FiveActual

open Finset Overfull.FiveCorners Overfull.ContractCircuit

variable {E P : Type*}

private def Digon (G : Banks E P) : Prop := ∃ v u e f, e ∈ G.bank v u ∧ f ∈ G.bank v u ∧
  G.part v e ≠ G.part v f ∧ G.part u e ≠ G.part u f

private def Triangle (G : Banks E P) : Prop := ∃ a b c : L, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
  ∃ e ∈ G.bank a b, ∃ f ∈ G.bank b c, ∃ g ∈ G.bank c a,
    G.part a e ≠ G.part a g ∧ G.part b e ≠ G.part b f ∧ G.part c f ≠ G.part c g

private def LocalBound (G : Banks E P) : Prop := ∀ v p, 2 * (∑ u, partMass G v u p) ≤ degree G v

private def ForeignStrict (G : Banks E P) : Prop := ∀ v u, (G.bank v u).Nonempty →
  uniform G u v → 2 * mass G v u < degree G v

def joins (A : System L P E) (e : E) (v u : L) : Prop :=
  ((A.left e).1 = v ∧ (A.right e).1 = u) ∨ ((A.left e).1 = u ∧ (A.right e).1 = v)

def partAt (A : System L P E) (v : L) (e : E) : P :=
  if (A.left e).1 = v then (A.left e).2 else (A.right e).2

noncomputable def actual (A : System L P E) (es : Finset E) : Banks E P := by
  classical
  exact { bank := fun v u => es.filter (fun e => v ≠ u ∧ joins A e v u)
          symm := fun v u => by
            apply filter_congr
            intro e _
            unfold joins
            rw [ne_comm,or_comm]
          diag := fun v => by simp
          part := partAt A }

private theorem mem_bank (A : System L P E) (es : Finset E) (v u : L) (e : E) :
    e ∈ (actual A es).bank v u ↔ e ∈ es ∧ v ≠ u ∧ joins A e v u := by
  classical exact mem_filter

private theorem oriented (A : System L P E) (es : Finset E) {v u : L} {e : E}
    (h : e ∈ (actual A es).bank v u) :
    Route A (v,partAt A v e) (u,partAt A u e) {e} 0 := by
  obtain ⟨_,ne,⟨hl,hr⟩ | ⟨hl,hr⟩⟩ := (mem_bank A es v u e).mp h
  · have left : (v,partAt A v e) = A.left e := Prod.ext hl.symm (by simp [partAt,hl])
    have right : (u,partAt A u e) = A.right e := Prod.ext hr.symm (by simp [partAt,hl,ne])
    rw [left,right]
    exact .forward _
  · have left : (u,partAt A u e) = A.left e := Prod.ext hl.symm (by simp [partAt,hl])
    have right : (v,partAt A v e) = A.right e := Prod.ext hr.symm (by simp [partAt,hl,ne.symm])
    rw [left,right]
    exact .backward _

private theorem short_native (A : System L P E) (es : Finset E)
    (h : Digon (actual A es) ∨ Triangle (actual A es)) :
    ∃ c : Circuit A, 0 < c.edges.card ∧ c.edges.card ≤ 3 ∧ ∀ e ∈ c.edges, e ∈ es := by
  classical
  rcases h with ⟨v,u,e,f,he,hf,hv,hu⟩ | ⟨a,b,c,ab,bc,ca,e,he,f,hf,g,hg,ha,hb,hc⟩
  · have ne := ((mem_bank A es v u e).mp he).2.1
    have distinct : e ≠ f := by rintro rfl; exact hv rfl
    have walk := Route.join (oriented A es he) (oriented A es hf).reverse rfl hu
    let C : Circuit A := { start := (v,partAt A v e), finish := (v,partAt A v f)
                           edges := {e}+{f}, interior := 0+{u}+0, walk := walk
                           closed := rfl, allowed := hv.symm, simple := by simp [ne]
                           distinctEdges := by simp [Multiset.singleton_add,distinct] }
    refine ⟨C,by simp [C],by simp [C],?_⟩
    intro x hx
    have eq : x = e ∨ x = f := by simpa [C] using hx
    rcases eq with rfl | rfl
    · exact ((mem_bank A es v u _).mp he).1
    · exact ((mem_bank A es v u _).mp hf).1
  · have ef : e ≠ f := by rintro rfl; exact hb rfl
    have fg : f ≠ g := by rintro rfl; exact hc rfl
    have eg : e ≠ g := by rintro rfl; exact ha rfl
    have walk := Route.join (Route.join (oriented A es he) (oriented A es hf) rfl hb)
      (oriented A es hg) rfl hc
    let C : Circuit A := { start := (a,partAt A a e), finish := (a,partAt A a g)
                           edges := {e}+{f}+{g}, interior := (0+{b}+0)+{c}+0, walk := walk
                           closed := rfl, allowed := ha.symm
                           simple := by simp [Multiset.singleton_add,ab,ca.symm,bc]
                           distinctEdges := by
                             simp [Multiset.singleton_add,ef,fg,eg] }
    refine ⟨C,by simp [C],by simp [C],?_⟩
    intro x hx
    have eq : x = e ∨ x = f ∨ x = g := by simpa [C] using hx
    rcases eq with rfl | rfl | rfl
    · exact ((mem_bank A es a b _).mp he).1
    · exact ((mem_bank A es b c _).mp hf).1
    · exact ((mem_bank A es c a _).mp hg).1

def incident (A : System L P E) (v : L) (e : E) : Prop :=
  (A.left e).1 = v ∨ (A.right e).1 = v

private instance (A : System L P E) (v : L) : DecidablePred (incident A v) := by
  intro e; unfold incident; infer_instance

private theorem bank_count (A : System L P E) (es : Finset E)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1) (v : L)
    (test : E → Prop) [DecidablePred test] :
    (∑ u, (((actual A es).bank v u).filter test).card) =
      (es.filter (fun e => incident A v e ∧ test e)).card := by
  classical
  let B (u : L) := ((actual A es).bank v u).filter test
  have apart : ((univ : Finset L) : Set L).PairwiseDisjoint B := by
    intro u _ w _ uw
    apply disjoint_left.mpr
    intro e he hf
    have left := ((mem_bank A es v u e).mp (mem_filter.mp he).1).2
    have right := ((mem_bank A es v w e).mp (mem_filter.mp hf).1).2
    unfold joins at left right
    grind
  have all : univ.biUnion B = es.filter (fun e => incident A v e ∧ test e) := by
    ext e
    constructor
    · intro he
      obtain ⟨u,_,member⟩ := mem_biUnion.mp he
      obtain ⟨bank,sel⟩ := mem_filter.mp member
      obtain ⟨active,_,pair⟩ := (mem_bank A es v u e).mp bank
      exact mem_filter.mpr ⟨active,pair.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2),sel⟩
    · intro he
      obtain ⟨active,h,sel⟩ := mem_filter.mp he
      have ne := loopless e active
      rcases h with h | h
      · apply mem_biUnion.mpr
        refine ⟨(A.right e).1,mem_univ _,mem_filter.mpr ⟨(mem_bank A es _ _ e).mpr
          ⟨active,h ▸ ne,Or.inl ⟨h,rfl⟩⟩,sel⟩⟩
      · apply mem_biUnion.mpr
        refine ⟨(A.left e).1,mem_univ _,mem_filter.mpr ⟨(mem_bank A es _ _ e).mpr
          ⟨active,h ▸ ne.symm,Or.inr ⟨rfl,h⟩⟩,sel⟩⟩
  exact (card_biUnion apart).symm.trans (congrArg Finset.card all)

private theorem degree_card (A : System L P E) (es : Finset E)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1) (v : L) :
    degree (actual A es) v = (es.filter (incident A v)).card := by
  simpa [degree,mass] using bank_count A es loopless v (fun _ => True)

/-- The actual singleton-cut slack expressed as a count of its edge
copies and the copies in the tested forbidden part. -/
theorem singleton_slack (A : System L P E) (es : Finset E)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1) (v : L) (mark : E → Bool) :
    slack A es.val (atLabel v) mark = ((es.filter (incident A v)).card : ℤ) -
      2 * (es.filter (fun e => incident A v e ∧ mark e = true)).card := by
  classical
  change (∑ e ∈ es, score (atLabel v (A.left e).1) (atLabel v (A.right e).1) (mark e)) = _
  calc
    _ = ∑ e ∈ es, ((if incident A v e then 1 else 0 : ℤ) -
          2 * (if incident A v e ∧ mark e = true then 1 else 0 : ℤ)) := by
      apply sum_congr rfl
      intro e he
      have ne := loopless e he
      by_cases l : (A.left e).1 = v <;> by_cases r : (A.right e).1 = v
      · exact (ne (l.trans r.symm)).elim
      all_goals cases mark e <;> simp [score,atLabel,incident,l,r]
    _ = _ := by rw [sum_sub_distrib, ← mul_sum]; simp

private theorem marked_at (A : System L P E) (v : L) (p : P) (e : E)
    (ne : (A.left e).1 ≠ (A.right e).1) (hit : incident A v e) :
    portMark A (v,p) e = true ↔ partAt A v e = p := by
  classical
  rcases hit with l | r
  · have nr : (A.right e).1 ≠ v := fun h => ne (l.trans h.symm)
    simp [portMark,partAt,Prod.ext_iff,l,nr]
  · have nl : (A.left e).1 ≠ v := fun h => ne (h.trans r.symm)
    simp [portMark,partAt,Prod.ext_iff,nl,r]

private theorem actual_local_bound (A : System L P E) (es : Finset E)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1) (adm : Admissible A es.val) :
    LocalBound (actual A es) := by
  classical
  intro v p
  have eq : (es.filter (fun e => incident A v e ∧ partAt A v e = p)) =
      es.filter (fun e => incident A v e ∧ portMark A (v,p) e = true) := by
    apply filter_congr
    intro e he
    exact and_congr_right fun h => (marked_at A v p e (loopless e he) h).symm
  have h := adm (atLabel v) (v,p)
  rw [singleton_slack A es loopless] at h
  rw [degree_card A es loopless]
  change 2 * (∑ u, (((actual A es).bank v u).filter (fun e => partAt A v e = p)).card) ≤ _
  rw [bank_count A es loopless,eq]
  omega

private theorem actual_foreign (A : System L P E) (es : Finset E)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1)
    (strict : ∀ v u p, ((actual A es).bank v u).Nonempty →
      0 < slack A es.val (atLabel v) (portMark A (u,p))) : ForeignStrict (actual A es) := by
  classical
  intro v u occupied uniform
  obtain ⟨e,he⟩ := occupied
  let p := partAt A u e
  have hpos := strict v u p ⟨e,he⟩
  rw [singleton_slack A es loopless] at hpos
  have sub : (actual A es).bank v u ⊆ es.filter (fun f => incident A v f ∧ portMark A (u,p) f = true) := by
    intro f hf
    obtain ⟨active,_,joins'⟩ := (mem_bank A es v u f).mp hf
    have huv : (actual A es).bank v u = (actual A es).bank u v := (actual A es).symm v u
    have pc : partAt A u f = p := uniform f (huv ▸ hf) e (huv ▸ he)
    have iv : incident A v f := joins'.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    have iu : incident A u f := joins'.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
    exact mem_filter.mpr ⟨active,iv,(marked_at A u p f (loopless f active) iu).mpr pc⟩
  have le := card_le_card sub
  rw [degree_card A es loopless]
  unfold mass
  omega


/-- The edge inventory contains a compatible circuit whose removal leaves
the cut inequalities valid. -/
def Reducible (A : System L P E) (es : Finset E) : Prop :=
  ∃ (c : Circuit A) (rest : Multiset E), rest+c.edges=es.val ∧ 0<c.edges.card ∧ Admissible A rest

/-- The physical bank hypotheses follow from complete support, the native
cut and normalization properties, and irreducibility. -/
theorem terminal_of_irreducible (A : System L P E) (es : Finset E)
    (loopless : ∀ e ∈ es, (A.left e).1 ≠ (A.right e).1)
    (complete : ∀ v u : L, v≠u → ∃ e ∈ es, joins A e v u)
    (adm : Admissible A es.val) (even : EvenCuts A es.val)
    (parts : FourLabel.Complemented A es.val)
    (tight : FourLabel.TightStarsOn A es.val univ)
    (terminal : ¬Reducible A es) : Terminal (actual A es) := by
  classical
  have support (v u : L) (vu : v≠u) : ((actual A es).bank v u).Nonempty := by
    obtain ⟨e,he,hj⟩ := complete v u vu
    exact ⟨e,(mem_bank A es _ _ _).mpr ⟨he,vu,hj⟩⟩
  have strict : ForeignStrict (actual A es) := by
    apply actual_foreign A es loopless
    intro v u p busy
    obtain ⟨e,he⟩ := busy
    have vu := ((mem_bank A es _ _ _).mp he).2.1
    have arr := adm (atLabel v) (u,p)
    by_contra! hn
    obtain ⟨t,form,agree⟩ := tight (atLabel v) (u,p) (mem_univ _) (le_antisymm hn arr)
    have third : ∀ v u : L, ∃ w : L, w≠v ∧ w≠u := by decide
    obtain ⟨w,wv,wu⟩ := third v u
    rcases form with (rfl | rfl) | (rfl | rfl)
    · simpa [atLabel] using agree v (mem_univ _)
    · simpa [atLabel,wv] using agree w (mem_univ _)
    · simpa [atLabel,vu] using agree v (mem_univ _)
    · simpa [atLabel,wu,wv] using agree w (mem_univ _)
  have noShort : ¬(Digon (actual A es) ∨ Triangle (actual A es)) := by
    intro bad
    obtain ⟨c,positive,small,inside⟩ := short_native A es bad
    have sub : c.edges ≤ es.val := (Multiset.le_iff_subset c.distinctEdges).mpr inside
    let rest := es.val - c.edges
    have eq : rest+c.edges=es.val := tsub_add_cancel_of_le sub
    rw [← eq] at adm even parts tight
    apply terminal
    refine ⟨c,rest,eq,positive,FourLabel.admissible_removal_on A rest c univ ?_ small adm even parts tight⟩
    exact fun _ _ => ⟨mem_univ _,mem_univ _⟩
  refine ⟨support,actual_local_bound A es loopless adm,fun v u ne => strict v u (support v u ne),?_,?_⟩
  · intro v u e f he hf
    by_contra! ne
    exact noShort (Or.inl ⟨v,u,e,f,he,hf,ne⟩)
  · intro v u w vu uw wv e he f hf g hg incompatible
    exact noShort (Or.inr ⟨v,u,w,vu,uw,wv,e,he,f,hf,g,hg,incompatible⟩)

end Overfull.FiveActual
