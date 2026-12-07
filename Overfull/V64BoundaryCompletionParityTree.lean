import Overfull.V64Balance
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.ZMod.Basic

/-! Correcting the parities at the original labels, in the completion of the
proof of Theorem 4.1 (TeX lines 2644–2660).

After the edges set aside have been returned, every color has the correct
coverage parity on each combined label, that is, on each component of the
auxiliary graph `Q₀`. The manuscript roots a spanning tree of `Q₀` in each
component and processes the nonroot labels from the leaves upwards, applying
at a label the parity switch along the tree edge to its parent.

The first part of this file is the processing along rooted trees for an
arbitrary family of states with parity defects. The second part applies it to
the proper edge colorings of the detached graph. The parity switch along an
edge of `Q₀` belongs to an earlier part of the proof and is a hypothesis. -/

namespace Overfull.V64

open Finset
open scoped Classical

namespace TreeCorrection

variable {L C T : Type*} [DecidableEq L] [DecidableEq C]

/-- The state `t` arises from `s` by a parity switch at the labels `i`, `j`
and the colors `a`, `b`: the defect at a label `l` and a color `x` changes
exactly when `l ∈ {i,j}` and `x ∈ {a,b}`. -/
def Switch (bad : T → L → C → ZMod 2) (s t : T) (i j : L) (a b : C) : Prop :=
  ∀ l x, bad t l x = bad s l x + if (l = i ∨ l = j) ∧ (x = a ∨ x = b) then 1 else 0

private theorem two_zero : (1 : ZMod 2) + 1 = 0 := by decide

private theorem add_one_of_ne_zero : ∀ z : ZMod 2, z ≠ 0 → z + 1 = 0 := by decide

/-- A switch along an edge inside one component keeps the total defect of
every color on every component: "each color's total parity in the component
has stayed fixed" (TeX lines 2657–2658). -/
private theorem column_switch [Fintype L] (bad : T → L → C → ZMod 2) {s t : T} {i p : L}
    {a b : C} (h : Switch bad s t i p a b) (root : L → L) (ne : i ≠ p)
    (same : root p = root i) (j : L) (x : C) :
    ∑ l ∈ univ.filter (fun l => root l = j), bad t l x =
      ∑ l ∈ univ.filter (fun l => root l = j), bad s l x := by
  rw [sum_congr rfl (fun l _ => h l x),sum_add_distrib]
  suffices z : ∑ l ∈ univ.filter (fun l => root l = j),
      (if (l = i ∨ l = p) ∧ (x = a ∨ x = b) then (1 : ZMod 2) else 0) = 0 by
    rw [z,add_zero]
  by_cases hx : x = a ∨ x = b
  · by_cases hj : root i = j
    · have iIn : i ∈ univ.filter (fun l => root l = j) := mem_filter.mpr ⟨mem_univ i,hj⟩
      have pIn : p ∈ univ.filter (fun l => root l = j) :=
        mem_filter.mpr ⟨mem_univ p,same.trans hj⟩
      rw [sum_eq_add_of_mem i p iIn pIn ne]
      · rw [ite_eq_left ⟨Or.inl rfl,hx⟩,ite_eq_left ⟨Or.inr rfl,hx⟩]
        exact two_zero
      · intro l _ hl
        exact ite_eq_right fun both => both.1.elim hl.1 hl.2
    · apply sum_eq_zero
      intro l hl
      have rl : root l = j := (mem_filter.mp hl).2
      apply ite_eq_right
      rintro ⟨li | lp,_⟩
      · exact hj (li ▸ rl)
      · exact hj (same.symm.trans (lp ▸ rl))
  · apply sum_eq_zero
    intro l _
    exact ite_eq_right fun both => hx both.2

/-- All colors are corrected at one label by switches along the edge to its
parent: "an even number of colors currently have incorrect parity at `i`.
Partition those colors into pairs and apply the proved parity switch along
the tree edge from `i` to its parent, once for each pair. All colors then
have correct parity at `i`, and only the parent's parities may have changed"
(TeX lines 2652–2657). -/
private theorem fix_label [Fintype C] (bad : T → L → C → ZMod 2) (Inv : T → Prop) (i p : L)
    (step : ∀ s a b, a ≠ b → ∃ t, Switch bad s t i p a b)
    (keeps : ∀ s t a b, Switch bad s t i p a b → Inv s → Inv t)
    (rows : ∀ s, ∑ x, bad s i x = 0) :
    ∀ s, Inv s → ∃ t, Inv t ∧ (∀ x, bad t i x = 0) ∧
      ∀ l, l ≠ i → l ≠ p → ∀ x, bad t l x = bad s l x := by
  suffices h : ∀ (n : ℕ) (s : T), (univ.filter fun x => bad s i x ≠ 0).card = n → Inv s →
      ∃ t, Inv t ∧ (∀ x, bad t i x = 0) ∧
        ∀ l, l ≠ i → l ≠ p → ∀ x, bad t l x = bad s l x from
    fun s => h _ s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s size inv
    by_cases clean : ∀ x, bad s i x = 0
    · exact ⟨s,inv,clean,fun _ _ _ _ => rfl⟩
    push Not at clean
    obtain ⟨a,ha⟩ := clean
    obtain ⟨b,ab,hb⟩ : ∃ b, a ≠ b ∧ bad s i b ≠ 0 := by
      by_contra no
      push Not at no
      have single : ∑ x, bad s i x = bad s i a :=
        sum_eq_single a (fun x _ xa => no x (Ne.symm xa)) (fun h => (h (mem_univ a)).elim)
      exact ha (single.symm.trans (rows s))
    obtain ⟨t,sw⟩ := step s a b ab
    have atA : bad t i a = 0 := by
      rw [sw i a,ite_eq_left ⟨Or.inl rfl,Or.inl rfl⟩]
      exact add_one_of_ne_zero _ ha
    have atB : bad t i b = 0 := by
      rw [sw i b,ite_eq_left ⟨Or.inl rfl,Or.inr rfl⟩]
      exact add_one_of_ne_zero _ hb
    have elsewhere (x : C) (xa : x ≠ a) (xb : x ≠ b) : bad t i x = bad s i x := by
      rw [sw i x,ite_eq_right fun both => both.2.elim xa xb,add_zero]
    have smaller : (univ.filter fun x => bad t i x ≠ 0).card < n := by
      rw [← size]
      apply card_lt_card
      have sub : (univ.filter fun x => bad t i x ≠ 0) ⊆ univ.filter fun x => bad s i x ≠ 0 := by
        intro x hx
        have nz := (mem_filter.mp hx).2
        refine mem_filter.mpr ⟨mem_univ x,?_⟩
        by_cases xa : x = a
        · rw [xa] at nz
          exact (nz atA).elim
        by_cases xb : x = b
        · rw [xb] at nz
          exact (nz atB).elim
        rw [← elsewhere x xa xb]
        exact nz
      exact (ssubset_iff_of_subset sub).mpr
        ⟨a,mem_filter.mpr ⟨mem_univ a,ha⟩,fun h => (mem_filter.mp h).2 atA⟩
    obtain ⟨t',inv',clean',others⟩ := ih _ smaller t rfl (keeps s t a b sw inv)
    refine ⟨t',inv',clean',fun l li lp x => (others l li lp x).trans ?_⟩
    rw [sw l x,ite_eq_right fun both => both.1.elim li lp,add_zero]

/-- **Correction along rooted trees** (TeX lines 2644–2660). The labels of
each component carry a rooted tree, given by the root of every label, the
parent of every nonroot label and a depth that decreases towards the root. A
parity switch is available along every edge from a label to its parent. If
every label has an even number of colors with a defect (`rows`) and, at the
start, every color has an even number of defects on every component
(`columns`), then all defects can be removed. The nonroot labels are
processed in the order of decreasing depth, "from the leaves upwards". -/
theorem tree_correction [Fintype L] [Fintype C] (bad : T → L → C → ZMod 2)
    (root parent : L → L) (depth : L → ℕ)
    (up : ∀ i, root i ≠ i → root (parent i) = root i ∧ depth (parent i) < depth i)
    (step : ∀ i, root i ≠ i → ∀ s a b, a ≠ b → ∃ t, Switch bad s t i (parent i) a b)
    (rows : ∀ s i, ∑ x, bad s i x = 0) (s : T)
    (columns : ∀ j x, ∑ l ∈ univ.filter (fun l => root l = j), bad s l x = 0) :
    ∃ t, ∀ i x, bad t i x = 0 := by
  obtain ⟨Inv,hInv⟩ : ∃ Inv : T → Prop,
      Inv = fun t => ∀ j x, ∑ l ∈ univ.filter (fun l => root l = j), bad t l x = 0 := ⟨_,rfl⟩
  have invIff (t : T) :
      Inv t ↔ ∀ j x, ∑ l ∈ univ.filter (fun l => root l = j), bad t l x = 0 := by
    rw [hInv]
  have apart (i : L) (nr : root i ≠ i) : i ≠ parent i := by
    intro e
    have lower := (up i nr).2
    rw [← e] at lower
    exact lt_irrefl _ lower
  have keeps (i : L) (nr : root i ≠ i) (s t : T) (a b : C)
      (sw : Switch bad s t i (parent i) a b) (inv : Inv s) : Inv t := by
    rw [invIff] at inv ⊢
    intro j x
    rw [column_switch bad sw root (apart i nr) (up i nr).1 j x]
    exact inv j x
  have fix (i : L) (nr : root i ≠ i) (s : T) (inv : Inv s) :
      ∃ t, Inv t ∧ (∀ x, bad t i x = 0) ∧
        ∀ l, l ≠ i → l ≠ parent i → ∀ x, bad t l x = bad s l x :=
    fix_label bad Inv i (parent i) (step i nr) (keeps i nr) (fun s => rows s i) s inv
  -- the labels of one depth, keeping the deeper labels
  have level (n : ℕ) : ∀ X : Finset L, (∀ i ∈ X, root i ≠ i ∧ depth i = n) → ∀ s, Inv s →
      (∀ i, root i ≠ i → n < depth i → ∀ x, bad s i x = 0) →
      ∃ t, Inv t ∧ (∀ i, root i ≠ i → n < depth i → ∀ x, bad t i x = 0) ∧
        ∀ i ∈ X, ∀ x, bad t i x = 0 := by
    intro X
    induction X using Finset.induction_on with
    | empty =>
      intro _ s inv deep
      exact ⟨s,inv,deep,fun i hi => (notMem_empty i hi).elim⟩
    | insert i X notIn ih =>
      intro hX s inv deep
      obtain ⟨t₁,inv₁,deep₁,clean₁⟩ := ih (fun l hl => hX l (mem_insert_of_mem hl)) s inv deep
      obtain ⟨nr,di⟩ := hX i (mem_insert_self i X)
      obtain ⟨t₂,inv₂,cleanI,others⟩ := fix i nr t₁ inv₁
      have lower := (up i nr).2
      refine ⟨t₂,inv₂,?_,?_⟩
      · intro l nl dl x
        have li : l ≠ i := by
          intro e
          rw [e,di] at dl
          exact lt_irrefl _ dl
        have lp : l ≠ parent i := by
          intro e
          rw [e] at dl
          omega
        rw [others l li lp x]
        exact deep₁ l nl dl x
      · intro l hl x
        rcases mem_insert.mp hl with eq | lX
        · rw [eq]
          exact cleanI x
        · have li : l ≠ i := fun e => notIn (e ▸ lX)
          have dl := (hX l (mem_insert_of_mem lX)).2
          have lp : l ≠ parent i := by
            intro e
            rw [e] at dl
            omega
          rw [others l li lp x]
          exact clean₁ l lX x
  -- from the deepest labels upwards
  have descend : ∀ (n : ℕ) (s : T), Inv s →
      (∀ i, root i ≠ i → n ≤ depth i → ∀ x, bad s i x = 0) →
      ∃ t, Inv t ∧ ∀ i, root i ≠ i → ∀ x, bad t i x = 0 := by
    intro n
    induction n with
    | zero =>
      intro s inv deep
      exact ⟨s,inv,fun i nr x => deep i nr (Nat.zero_le _) x⟩
    | succ n ih =>
      intro s inv deep
      obtain ⟨t,inv',deep',clean⟩ := level n (univ.filter fun i => root i ≠ i ∧ depth i = n)
        (fun i hi => (mem_filter.mp hi).2) s inv (fun i nr d x => deep i nr d x)
      apply ih t inv'
      intro i nr d x
      rcases Nat.eq_or_lt_of_le d with eq | lt
      · exact clean i (mem_filter.mpr ⟨mem_univ i,nr,eq.symm⟩) x
      · exact deep' i nr lt x
  obtain ⟨N,hN⟩ : ∃ N, ∀ i, depth i < N :=
    ⟨univ.sup depth + 1,fun i => Nat.lt_succ_of_le (Finset.le_sup (f := depth) (mem_univ i))⟩
  obtain ⟨t,inv,clean⟩ := descend N s ((invIff s).mpr columns)
    (fun i _ d _ => absurd d (not_le.mpr (hN i)))
  refine ⟨t,fun j x => ?_⟩
  by_cases nr : root j = j
  · -- the root: its defect is the total defect of the component
    have col := (invIff t).mp inv j x
    have single : ∑ l ∈ univ.filter (fun l => root l = j), bad t l x = bad t j x := by
      apply sum_eq_single j
      · intro l hl lj
        have rl : root l = j := (mem_filter.mp hl).2
        exact clean l (fun e => lj (e.symm.trans rl)) x
      · intro h
        exact (h (mem_filter.mpr ⟨mem_univ j,nr⟩)).elim
    exact single.symm.trans col
  · exact clean j nr x

end TreeCorrection

/-- A rooted spanning tree in every component of a graph: every vertex has a
root in its component, the root depends only on the component, and every
other vertex has a neighbor (its parent) of smaller depth. The depth is the
distance to the root, so the tree is a breadth-first tree. -/
theorem exists_rooted_forest {L : Type*} (Q : SimpleGraph L) :
    ∃ (root parent : L → L) (depth : L → ℕ),
      (∀ i, Q.Reachable i (root i)) ∧ (∀ i j, Q.Reachable i j → root i = root j) ∧
      ∀ i, root i ≠ i → Q.Adj i (parent i) ∧ depth (parent i) < depth i := by
  have existsRep (q : Q.ConnectedComponent) : ∃ i, Q.connectedComponentMk i = q := by
    induction q using Quot.ind with
    | _ i => exact ⟨i,rfl⟩
  choose rep ok using existsRep
  obtain ⟨root,hroot⟩ : ∃ root : L → L, root = fun i => rep (Q.connectedComponentMk i) :=
    ⟨_,rfl⟩
  have reach (i : L) : Q.Reachable i (root i) := by
    rw [hroot]
    exact SimpleGraph.ConnectedComponent.exact (ok _).symm
  have same (i j : L) (h : Q.Reachable i j) : root i = root j := by
    rw [hroot]
    exact congrArg rep (SimpleGraph.ConnectedComponent.sound h)
  have next (i : L) : ∃ j, root i ≠ i → Q.Adj i j ∧ Q.dist j (root j) < Q.dist i (root i) := by
    by_cases nr : root i = i
    · exact ⟨i,fun h => (h nr).elim⟩
    obtain ⟨p,hp⟩ := (reach i).exists_walk_length_eq_dist
    obtain ⟨j,adj,q,rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne (Ne.symm nr) p
    refine ⟨j,fun _ => ⟨adj,?_⟩⟩
    rw [← same i j adj.reachable,← hp,SimpleGraph.Walk.length_cons]
    exact Nat.lt_succ_of_le (Q.dist_le q)
  choose parent hparent using next
  exact ⟨root,parent,fun i => Q.dist i (root i),reach,same,hparent⟩

namespace Multigraph

variable {W E : Type*} [Fintype W]

/-- Summing over the colors of a proper coloring the numbers of covered
vertices of a set gives the sum of the degrees in the set. -/
theorem sum_coverCount [Fintype E] {D : ℕ} (Js : Multigraph W E) {c : E → Fin D}
    (proper : Js.Proper c) (S : W → Prop) [DecidablePred S] :
    ∑ x, Js.coverCount c x S = ∑ w ∈ univ.filter S, Js.degree w := by
  have expand (x : Fin D) : Js.coverCount c x S =
      ∑ w ∈ univ.filter S, if ∃ e, Js.Incident w e ∧ c e = x then 1 else 0 := by
    unfold Multigraph.coverCount
    rw [← card_filter]
    congr 1
    ext w
    simp only [mem_filter,mem_univ,true_and]
  rw [sum_congr rfl (fun x _ => expand x),sum_comm]
  apply sum_congr rfl
  intro w _
  rw [← card_filter]
  have image : (univ.filter fun x => ∃ e, Js.Incident w e ∧ c e = x) =
      (Js.incidentEdges w).image c := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_image,Js.mem_incidentEdges]
  rw [image]
  exact card_image_of_injOn fun e he f hf same =>
    proper (Js.mem_incidentEdges.mp he) (Js.mem_incidentEdges.mp hf) same

/-- The parity correction along the edges of `Q₀`, proved in the manuscript
before the combined labels are introduced (TeX lines 2087–2151): "an edge
`ij` of `Q₀` permits the following parity correction in any proper edge
`Δ`-coloring of the detached graph `J*`: for two prescribed distinct colors
`c₁,c₂`, toggle their coverage parities at both `i,j`, preserving every other
color–label parity."

It belongs to another part of the formalization and is used here as a
hypothesis. The coverage of a label `l` by a color `x` is the number of
vertices with label `l` at which `x` occurs. -/
def ParitySwitch {k : ℕ} (Js : Multigraph W E) (lab : W → Option (Fin k))
    (Q₀ : SimpleGraph (Fin k)) (D : ℕ) : Prop :=
  ∀ i j, Q₀.Adj i j → ∀ c : E → Fin D, Js.Proper c → ∀ c₁ c₂ : Fin D, c₁ ≠ c₂ →
    ∃ c' : E → Fin D, Js.Proper c' ∧ ∀ (x : Fin D) (l : Fin k),
      Js.coverCount c' x (fun w => lab w = some l) % 2 =
        (Js.coverCount c x (fun w => lab w = some l) +
          if (l = i ∨ l = j) ∧ (x = c₁ ∨ x = c₂) then 1 else 0) % 2

/-- **Correcting the parities at the original labels** (TeX lines
2644–2660). "It remains to correct the parities at the original labels within
each combined component. Choose and root a spanning tree of `Q₀` in each
component, and process nonroot labels from the leaves upwards. At an original
label `i`, the sum of the degrees in `J*` of the vertices carrying that label
is congruent to `Δ|V_i|` modulo two. … Finally, each color's total parity in
the component has stayed fixed, so the correct parities at all nonroot labels
force the correct parity at the root as well."

`Js` is the detached graph with the original labels `lab`, and `τ i` stands
for `|V_i|`. The hypothesis `degrees` is the congruence of the degree sums,
and `components` says that every color has the correct coverage parity on
every component of `Q₀`. The resulting proper coloring has coverage parity
`τ i` at every original label `i`, for every color. -/
theorem correct_original_parities [Fintype E] {k D : ℕ} (Js : Multigraph W E)
    (lab : W → Option (Fin k)) (Q₀ : SimpleGraph (Fin k)) (switch : ParitySwitch Js lab Q₀ D)
    (τ : Fin k → ℕ)
    (degrees : ∀ i, (∑ w ∈ univ.filter (fun w => lab w = some i), Js.degree w) % 2 =
      (D * τ i) % 2)
    (c : E → Fin D) (proper : Js.Proper c)
    (components : ∀ j x,
      (∑ i ∈ univ.filter (fun i => Q₀.Reachable j i),
        Js.coverCount c x (fun w => lab w = some i)) % 2 =
      (∑ i ∈ univ.filter (fun i => Q₀.Reachable j i), τ i) % 2) :
    ∃ c' : E → Fin D, Js.Proper c' ∧
      ∀ i x, Js.coverCount c' x (fun w => lab w = some i) % 2 = τ i % 2 := by
  obtain ⟨root,parent,depth,reach,same,tree⟩ := exists_rooted_forest Q₀
  obtain ⟨bad,hbad⟩ : ∃ bad : {c : E → Fin D // Js.Proper c} → Fin k → Fin D → ZMod 2,
      bad = fun s i x => ((Js.coverCount s.val x (fun w => lab w = some i) : ℕ) : ZMod 2) -
        ((τ i : ℕ) : ZMod 2) := ⟨_,rfl⟩
  have badEq (s : {c : E → Fin D // Js.Proper c}) (i : Fin k) (x : Fin D) :
      bad s i x = ((Js.coverCount s.val x (fun w => lab w = some i) : ℕ) : ZMod 2) -
        ((τ i : ℕ) : ZMod 2) := by
    rw [hbad]
  have up (i : Fin k) (nr : root i ≠ i) :
      root (parent i) = root i ∧ depth (parent i) < depth i :=
    ⟨(same i (parent i) (tree i nr).1.reachable).symm,(tree i nr).2⟩
  have step (i : Fin k) (nr : root i ≠ i) (s : {c : E → Fin D // Js.Proper c}) (a b : Fin D)
      (ab : a ≠ b) : ∃ t, TreeCorrection.Switch bad s t i (parent i) a b := by
    obtain ⟨c',proper',change⟩ := switch i (parent i) (tree i nr).1 s.val s.property a b ab
    refine ⟨⟨c',proper'⟩,fun l x => ?_⟩
    have key : ((Js.coverCount c' x (fun w => lab w = some l) : ℕ) : ZMod 2) =
        ((Js.coverCount s.val x (fun w => lab w = some l) +
          (if (l = i ∨ l = parent i) ∧ (x = a ∨ x = b) then 1 else 0) : ℕ) : ZMod 2) :=
      (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr (change x l)
    rw [badEq,badEq,key]
    by_cases hc : (l = i ∨ l = parent i) ∧ (x = a ∨ x = b)
    · rw [ite_eq_left hc,ite_eq_left hc]
      push_cast
      ring
    · rw [ite_eq_right hc,ite_eq_right hc]
      push_cast
      ring
  have rows (s : {c : E → Fin D // Js.Proper c}) (i : Fin k) : ∑ x, bad s i x = 0 := by
    have total := Js.sum_coverCount s.property (fun w => lab w = some i)
    have cast : ((∑ x, Js.coverCount s.val x (fun w => lab w = some i) : ℕ) : ZMod 2) =
        ((D * τ i : ℕ) : ZMod 2) := by
      rw [total]
      exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr (degrees i)
    rw [sum_congr rfl (fun x _ => badEq s i x),sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,← Nat.cast_sum,cast]
    push_cast
    ring
  have rootRoot (i : Fin k) : root (root i) = root i := (same i (root i) (reach i)).symm
  have columns (j : Fin k) (x : Fin D) :
      ∑ l ∈ univ.filter (fun l => root l = j), bad ⟨c,proper⟩ l x = 0 := by
    by_cases rj : root j = j
    · have classEq : (univ.filter fun l => root l = j) =
          univ.filter fun l => Q₀.Reachable j l := by
        ext l
        simp only [mem_filter,mem_univ,true_and]
        constructor
        · intro h
          have r := reach l
          rw [h] at r
          exact r.symm
        · intro h
          exact (same j l h).symm.trans rj
      have cast : ((∑ l ∈ univ.filter (fun l => Q₀.Reachable j l),
          Js.coverCount c x (fun w => lab w = some l) : ℕ) : ZMod 2) =
          ((∑ l ∈ univ.filter (fun l => Q₀.Reachable j l), τ l : ℕ) : ZMod 2) :=
        (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr (components j x)
      rw [classEq,sum_congr rfl (fun l _ => badEq ⟨c,proper⟩ l x),sum_sub_distrib,
        ← Nat.cast_sum,← Nat.cast_sum,cast,sub_self]
    · have empty : (univ.filter fun l => root l = j) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro l hl
        have rl : root l = j := (mem_filter.mp hl).2
        apply rj
        rw [← rl]
        exact rootRoot l
      rw [empty,sum_empty]
  obtain ⟨t,clean⟩ := TreeCorrection.tree_correction bad root parent depth up step rows
    ⟨c,proper⟩ columns
  refine ⟨t.val,t.property,fun i x => ?_⟩
  have zero := clean i x
  rw [badEq,sub_eq_zero] at zero
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mp zero

end Multigraph

end Overfull.V64
