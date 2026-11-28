import Overfull.V60FiniteGraphs
import Overfull.CriticalConsequences
import Overfull.V60FactorCorollaries

/-! The critical graph corollaries in the introduction of the joint manuscript. -/

namespace Overfull

open Finset SimpleGraph
open scoped Classical

/-- Corollary 1.4 under the manuscript's proper-subgraph definition of
criticality. Its strict overfull witness spans the graph. -/
theorem v60_just_overfull :
    ∃ n₀ : ℕ, 0<n₀ ∧ ∀ n≥n₀, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2*((n-1)/8)≤G.maxDegree → CriticalDischarging.Critical G →
      Odd n ∧ Nat.card G.edgeSet=G.maxDegree*(n/2)+1 := by
  obtain ⟨n₀,pos,just⟩ := just_overfull_of_general v60_general
  refine ⟨n₀,pos,?_⟩
  intro n big G _ threshold critical
  obtain ⟨minimal,neighbors⟩ := (v60_critical_iff_edge_minimal G).mp critical
  exact just n big G threshold minimal neighbors

/-- Corollary 1.6 on the independence number of a critical graph. -/
theorem v60_critical_independence :
    ∃ n₀ : ℕ, 0<n₀ ∧ ∀ n≥n₀, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2*((n-1)/8)≤G.maxDegree → CriticalDischarging.Critical G → G.indepNum≤(n-1)/2 := by
  obtain ⟨n₀,pos,just⟩ := v60_just_overfull
  refine ⟨n₀,pos,?_⟩
  intro n big G _ threshold critical
  obtain ⟨odd,edges⟩ := just n big G threshold critical
  exact indepNum_le_of_overfull G odd (by omega)

/-- Corollary 1.7 gives the exact average degree and Vizing's lower bound. -/
theorem v60_critical_average_degree :
    ∃ n₀ : ℕ, 0<n₀ ∧ ∀ n≥n₀, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2*((n-1)/8)≤G.maxDegree → CriticalDischarging.Critical G →
      graphAverageDegree G=(G.maxDegree:ℚ)-(G.maxDegree-2:ℚ)/n ∧
      (G.maxDegree:ℚ)-1+3/n≤graphAverageDegree G := by
  obtain ⟨n₀,pos,just⟩ := v60_just_overfull
  refine ⟨n₀,pos,?_⟩
  intro n big G _ threshold critical
  obtain ⟨odd,edges⟩ := just n big G threshold critical
  exact average_degree_of_just_overfull G odd edges

namespace VertexSplitting

open private edgeCount_le_of_coloring from Overfull.Counting

variable {V : Type} (D : SimpleGraph (Option V)) (side : V→Bool)

/-- Split the vertex `none` into two adjacent vertices. The two values of
`side` partition its old neighbours. Every other adjacency is retained. -/
def graph : SimpleGraph (V ⊕ Bool) where
  Adj a b := match a,b with
    | .inl x,.inl y => D.Adj (.some x) (.some y)
    | .inl x,.inr c | .inr c,.inl x => D.Adj none (.some x) ∧ side x=c
    | .inr a,.inr b => a≠b
  symm := ⟨by intro a b h; cases a <;> cases b <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun a => by cases a <;> simp⟩

private def old : V ⊕ Bool → Option V
  | .inl v => some v
  | .inr _ => none

private def splitMap (c : Bool) : Option V ↪ V ⊕ Bool where
  toFun
    | none => .inr c
    | some v => .inl v
  inj' := by intro a b; cases a <;> cases b <;> simp

private theorem old_bound [Fintype V] {d : ℕ} (colored : D.lineGraph.Colorable d)
    (S : Finset (V ⊕ Bool)) (one : ¬(Sum.inr false∈S ∧ Sum.inr true∈S)) :
    inducedEdgeCount (graph D side) S≤d*(S.card/2) := by
  classical
  let f : ((graph D side).induce (S : Set (V ⊕ Bool))).Copy D := {
    toHom := {
      toFun := fun u => old u.val
      map_rel' := by
        rintro ⟨a,ha⟩ ⟨b,hb⟩ h
        change (graph D side).Adj a b at h
        cases a with
        | inl x => cases b with
          | inl y => exact h
          | inr c => exact h.1.symm
        | inr c => cases b with
          | inl y => exact h.1
          | inr z => cases c <;> cases z <;> simp [graph] at h <;> tauto }
    injective' := by
      rintro ⟨a,ha⟩ ⟨b,hb⟩ eq
      apply Subtype.ext
      change old a=old b at eq
      cases a with
      | inl x => cases b with
        | inl y => exact congrArg Sum.inl (Option.some.inj eq)
        | inr _ => simp [old] at eq
      | inr c => cases b with
        | inl x => simp [old] at eq
        | inr z =>
          change Sum.inr c∈S at ha
          change Sum.inr z∈S at hb
          cases c <;> cases z <;> first | rfl | exact (one ⟨ha,hb⟩).elim | exact (one ⟨hb,ha⟩).elim }
  simpa [inducedEdgeCount] using
    edgeCount_le_of_coloring (colored.some.comap f.toLineGraphEmbedding.toHom)

private theorem reaches : D.Preconnected → (graph D side).Preconnected := by
  intro connected
  let H := graph D side
  let rep : Option V→V ⊕ Bool := splitMap false
  have centers (a b : Bool) : H.Reachable (.inr a) (.inr b) := by
    by_cases eq : a=b
    · subst b; exact Reachable.refl _
    · exact (show H.Adj (.inr a) (.inr b) from eq).reachable
  have step (a b : Option V) (h : D.Adj a b) : H.Reachable (rep a) (rep b) := by
    cases a with
    | none => cases b with
      | none => exact (D.loopless.irrefl _ h).elim
      | some b =>
        exact (centers false (side b)).trans ((show H.Adj (.inr (side b)) (.inl b) from ⟨h,rfl⟩).reachable)
    | some a => cases b with
      | none => exact ((show H.Adj (.inl a) (.inr (side a)) from ⟨h.symm,rfl⟩).reachable).trans (centers _ _)
      | some b => exact (show H.Adj (.inl a) (.inl b) from h).reachable
  have lifts {a b} (w : D.Walk a b) : H.Reachable (rep a) (rep b) := by
    induction w with
    | nil => exact Reachable.refl _
    | cons e _ ih => exact (step _ _ e).trans ih
  have all (v : V ⊕ Bool) : H.Reachable (.inr false) v := by
    cases v with
    | inl u => exact lifts (connected none (some u)).some
    | inr c => exact centers false c
  exact fun a b => (all a).symm.trans (all b)

private theorem spectator_degree [Fintype V] [DecidableRel D.Adj] (v : V) :
    (graph D side).degree (.inl v)=D.degree (some v) := by
  classical
  let H := graph D side
  let e := splitMap (V:=V) (side v)
  have equal : H.neighborFinset (.inl v)=(D.neighborFinset (some v)).map e := by
    ext z
    constructor
    · intro hz
      have adj := (H.mem_neighborFinset ..).mp hz
      cases z with
      | inl w => exact mem_map.mpr ⟨some w,(D.mem_neighborFinset ..).mpr adj,rfl⟩
      | inr c => exact mem_map.mpr ⟨none,(D.mem_neighborFinset ..).mpr adj.1.symm,congrArg Sum.inr adj.2⟩
    · intro hz
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
      have adj := (D.mem_neighborFinset ..).mp hw
      apply (H.mem_neighborFinset ..).mpr
      cases w with
      | none => exact ⟨adj.symm,rfl⟩
      | some w => exact adj
  exact (H.card_neighborFinset_eq_degree _).symm.trans
    ((congrArg Finset.card equal).trans ((card_map _).trans (D.card_neighborFinset_eq_degree _)))

private noncomputable def ports [Fintype V] (c : Bool) :=
  univ.filter fun v => D.Adj none (some v) ∧ side v=c

private theorem mem_ports [Fintype V] (c : Bool) (v : V) :
    v∈ports D side c ↔ D.Adj none (some v) ∧ side v=c := by simp [ports]

private theorem center_degree [Fintype V] (c : Bool) :
    (graph D side).degree (.inr c)=(ports D side c).card+1 := by
  classical
  let H := graph D side
  have setEq : H.neighborFinset (.inr c)=insert (.inr (!c)) ((ports D side c).map Function.Embedding.inl) := by
    ext z
    rw [H.mem_neighborFinset]
    cases z with
    | inl v => simp [H,graph,ports]
    | inr b => cases c <;> cases b <;> simp [H,graph]
  rw [←H.card_neighborFinset_eq_degree,setEq,card_insert_of_notMem (by simp),card_map]

private theorem center_sum [Fintype V] [DecidableRel D.Adj] :
    (graph D side).degree (.inr false)+(graph D side).degree (.inr true)=D.degree none+2 := by
  classical
  let P := univ.filter fun v => D.Adj none (some v)
  have cover : ports D side false ∪ ports D side true=P := by
    ext v
    cases h : side v <;> simp [P,ports,h]
  have apart : Disjoint (ports D side false) (ports D side true) := disjoint_left.mpr (fun v a b =>
    Bool.false_ne_true (((mem_ports D side _ _).mp a).2.symm.trans ((mem_ports D side _ _).mp b).2))
  let someV : V ↪ Option V := ⟨some,Option.some_injective _⟩
  have neighbors : D.neighborFinset none=P.map someV := by
    ext v
    cases v with
    | none => simp [someV,P]
    | some v => simp [someV,P]
  have d : P.card=D.degree none := by rw [←D.card_neighborFinset_eq_degree,neighbors,card_map]
  have add := card_union_of_disjoint apart
  rw [cover,d] at add
  rw [center_degree,center_degree]
  omega

open private cut_pair from Overfull.BoundaryApplication

private theorem cut_positive {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (conn : G.Preconnected) (S : Finset W) (nonempty : S.Nonempty) (proper : S≠univ) :
    0<(graphCutEdges G S).card := by
  by_contra! none
  obtain ⟨u,hu⟩ := nonempty
  have closed {a b} (h : G.Adj a b) (ha : a∈S) : b∈S := by
    by_contra hb
    have m := (cut_pair G S a b).mpr ⟨h,fun eq => hb (eq.mp ha)⟩
    exact (card_pos.mpr ⟨_,m⟩).not_ge none
  have walks {a b} (p : G.Walk a b) : a∈S → b∈S := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hit => ih (closed h hit)
  exact proper (eq_univ_iff_forall.mpr (fun v => walks (conn u v).some hu))

private theorem mass [Fintype V] [DecidableRel D.Adj] {d : ℕ} (reg : D.IsRegularOfDegree d)
    (S : Finset (V ⊕ Bool)) (lf : .inr false∈S) (rt : .inr true∈S) :
    (∑ v∈S, ((graph D side).degree v:ℤ))=(d:ℤ)*((S.card:ℤ)-1)+2 := by
  classical
  let H := graph D side
  let T := (S.erase (.inr false)).erase (.inr true)
  have a : Sum.inr false∉T := by simp [T]
  have b : Sum.inr true∉T := notMem_erase _ _
  have n : (Sum.inr false : V ⊕ Bool)≠.inr true := by simp
  have eq : S=insert (.inr false) (insert (.inr true) T) := by
    ext v
    simp [T]
    grind
  have rest : (∑ v∈T,(H.degree v:ℤ))=T.card*d := by
    calc
      _ = ∑ _v∈T,(d:ℤ) := sum_congr rfl (fun v hv => by
        cases v with
        | inl v => exact_mod_cast (spectator_degree D side v).trans (reg _)
        | inr c => cases c <;> contradiction)
      _ = _ := by simp
  have sum := center_sum D side
  rw [reg] at sum
  have integral : (H.degree (.inr false):ℤ)+H.degree (.inr true)=d+2 := by exact_mod_cast sum
  rw [eq,card_insert_of_notMem (by simp [a]),card_insert_of_notMem b,sum_insert (by simp [a]),sum_insert b,rest]
  push_cast
  linarith only [integral]

private theorem count_identity [Fintype V] [DecidableRel D.Adj] {d : ℕ} (reg : D.IsRegularOfDegree d)
    (S : Finset (V ⊕ Bool)) (lf : .inr false∈S) (rt : .inr true∈S) :
    (graphCutEdges (graph D side) S).card+2*inducedEdgeCount (graph D side) S+d=d*S.card+2 := by
  let H := graph D side
  have eq := Cuts.sum_degree (graphEdgeEnds H) S
  simp only [graphEdgeEnds_degree,graphEdgeEnds_cutSize,graphEdgeEnds_internal] at eq
  have m := mass D side reg S lf rt
  change (∑ v∈S,(H.degree v:ℤ))=_ at m
  exact_mod_cast (show ((graphCutEdges H S).card:ℤ)+2*inducedEdgeCount H S+d=(d:ℤ)*S.card+2 by linarith only [m,eq])

private theorem half_size {m : ℕ} (odd : Odd m) (d : ℕ) : d*m=2*(d*(m/2))+d := by
  obtain ⟨k,h⟩ := odd
  have s : m=2*(m/2)+1 := by omega
  calc
    d*m = d*(2*(m/2)+1) := congrArg (d*·) s
    _ = _ := by ring

open private univ_edges from Overfull.JustOverfull

/-- Corollary 1.5. The vertex being split is named `none`. The original
neighbours take both values of `side`, and all other vertices retain their
names. The order in the threshold is the order after splitting. -/
theorem critical :
    ∃ n₀ : ℕ, 0<n₀ ∧ ∀ {V : Type} [Fintype V] (D : SimpleGraph (Option V)) [DecidableRel D.Adj]
      (side : V→Bool) (d : ℕ), D.Connected → D.IsRegularOfDegree d → D.lineGraph.Colorable d →
      (∀ c, ∃ w, D.Adj none (some w) ∧ side w=c) → n₀≤Fintype.card (V ⊕ Bool) →
      2*((Fintype.card (V ⊕ Bool)-1)/8)≤d →
      let H := graph D side
      H.maxDegree=d ∧ H.lineGraph.chromaticNumber=(d+1:ℕ) ∧ EdgeMinimal H d ∧
        ∀ J : H.Subgraph, J<⊤ → J.coe.lineGraph.Colorable d := by
  classical
  obtain ⟨n₀,pos,main⟩ := v60_general_finite
  refine ⟨n₀,pos,?_⟩
  intro V _ D _ side d connected reg colors both big threshold H
  obtain ⟨u,ua,_⟩ := both false
  have positive : 0<d := by
    rw [←reg none,←D.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨some u,(D.mem_neighborFinset ..).mpr ua⟩
  have order : Odd (Fintype.card (V ⊕ Bool)) := by
    have even : ¬Odd (Fintype.card (Option V)) := fun h =>
      (odd_regular_overfull_univ D reg positive h).not_ge (by simpa only [card_univ] using
        (inducedEdgeCount_le_of_colorable colors (univ : Finset (Option V))))
    rw [Fintype.card_option] at even
    rw [Fintype.card_sum,Fintype.card_bool]
    obtain ⟨z,h⟩ := Nat.not_odd_iff_even.mp even
    exact ⟨z,by omega⟩
  have center (c : Bool) : 2≤H.degree (.inr c) := by
    obtain ⟨w,adj,which⟩ := both c
    have nz : 0<(ports D side c).card := card_pos.mpr ⟨w,(mem_ports D side c w).mpr ⟨adj,which⟩⟩
    rw [show H.degree (.inr c)=_ from center_degree D side c]
    omega
  have centers := center_sum D side
  rw [reg] at centers
  have norm (v : V) : H.degree (.inl v)=d := (spectator_degree D side v).trans (reg _)
  have maxD : H.maxDegree=d := by
    apply Nat.le_antisymm _ ((norm u) ▸ H.degree_le_maxDegree (.inl u))
    apply H.maxDegree_le_of_forall_degree_le
    intro v
    cases v with
    | inl v => exact (norm v).le
    | inr c =>
      change H.degree (.inr false)+H.degree (.inr true)=d+2 at centers
      have l := center false
      have r := center true
      cases c <;> omega
  have noCut : graphCutEdges H univ=∅ := by simp [graphCutEdges]
  have whole := count_identity D side reg univ (mem_univ _) (mem_univ _)
  change (graphCutEdges H univ).card+2*inducedEdgeCount H univ+d=_ at whole
  rw [noCut,card_empty,zero_add,card_univ,half_size order] at whole
  have full : inducedEdgeCount H univ=d*(Fintype.card (V⊕Bool)/2)+1 := by omega
  have lower : ¬H.lineGraph.Colorable d := by
    intro h
    have upper := inducedEdgeCount_le_of_colorable h (univ : Finset (V⊕Bool))
    rw [card_univ,full] at upper
    omega
  have criticalH : EdgeMinimal H d := by
    refine ⟨lower,?_⟩
    intro J less
    have deg : J.maxDegree≤d := J.maxDegree_le_of_forall_degree_le d (fun v =>
      ((Copy.ofLE J H less.le).degree_le v).trans ((H.degree_le_maxDegree v).trans_eq maxD))
    by_cases eq : J.maxDegree=d
    · rw [←eq]
      apply (chromaticIndex_eq_maxDegree_iff J).mp ((main J big (by simpa only [eq] using threshold)).mpr ?_)
      apply (noOverfull_iff_noOddOverfull J _ le_rfl).mpr
      rw [eq]
      intro S odd
      by_cases all : S=univ
      · subst S
        have strict : J.edgeFinset ⊂ H.edgeFinset := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun e he=>mem_edgeFinset.mpr (edgeSet_mono less.le (mem_edgeFinset.mp he)),?_⟩
          intro same
          apply less.ne
          ext a b
          have eqv : s(a,b)∈J.edgeFinset ↔ s(a,b)∈H.edgeFinset := by rw [same]
          simpa only [mem_edgeFinset,mem_edgeSet] using eqv
        have smaller := card_lt_card strict
        rw [univ_edges,Nat.card_eq_fintype_card,SimpleGraph.card_edgeSet] at full ⊢
        rw [card_univ]
        omega
      · let inclusion : (J.induce (S : Set (V⊕Bool))).Copy (H.induce (S : Set (V⊕Bool))) :=
          Copy.ofLE _ _ (fun _ _ h => less.le h)
        have bound : inducedEdgeCount J S ≤ inducedEdgeCount H S :=
          Nat.card_le_card_of_injective _ inclusion.mapEdgeSet.injective
        apply bound.trans
        by_cases ends : Sum.inr false∈S ∧ Sum.inr true∈S
        · have crossing := cut_positive H (reaches D side connected.preconnected) S ⟨_,ends.1⟩ all
          have count := count_identity D side reg S ends.1 ends.2
          change (graphCutEdges H S).card+2*inducedEdgeCount H S+d=_ at count
          rw [half_size odd] at count
          omega
        · exact old_bound D side colors S ends
    · exact (LeanPool.Vizing.lineGraph_colorable J).mono (by omega)
  have neighbors (v) : ∃ w,H.Adj v w := by
    cases v with
    | inl z =>
      have p : 0<(H.neighborFinset (.inl z)).card := by rw [H.card_neighborFinset_eq_degree,norm]; exact positive
      obtain ⟨w,hw⟩ := card_pos.mp p
      exact ⟨w,(H.mem_neighborFinset ..).mp hw⟩
    | inr c => exact ⟨.inr (!c),by cases c <;> simp [H,graph]⟩
  exact ⟨maxD,by simpa only [Nat.cast_add,Nat.cast_one] using criticalH.chromaticIndex,
    criticalH,criticalH.colorable_proper_subgraph neighbors⟩

private noncomputable def chart {W : Type} (v : W) : Option {w : W // w≠v} ≃ W where
  toFun
    | none => v
    | some w => w.val
  invFun w := if h : w=v then none else some ⟨w,h⟩
  left_inv := by intro x; cases x with
                 | none => simp
                 | some w => simp [w.property]
  right_inv := by intro w; by_cases h : w=v <;> simp [h]

/-- Split a specified vertex of a graph with arbitrary finite vertex labels. -/
noncomputable def splitAt {W : Type} (D : SimpleGraph W) (v : W) (side : W→Bool) :
    SimpleGraph ({w : W // w≠v} ⊕ Bool) := graph (D.comap (chart v)) (fun w => side w.val)

end VertexSplitting

/-- Corollary 1.5 in the original vertex labels. Every partition of the
neighbours of `v` into two nonempty parts gives a critical graph. -/
theorem v60_vertex_splitting :
    ∃ n₀ : ℕ, 0<n₀ ∧ ∀ {W : Type} [Fintype W] (D : SimpleGraph W) [DecidableRel D.Adj]
      (v : W) (side : W→Bool) (d : ℕ), D.Connected → D.IsRegularOfDegree d → D.lineGraph.Colorable d →
      (∀ c, ∃ w, D.Adj v w ∧ side w=c) → n₀≤Fintype.card W+1 → 2*(Fintype.card W/8)≤d →
      let H := VertexSplitting.splitAt D v side
      H.maxDegree=d ∧ CriticalDischarging.Critical H := by
  classical
  obtain ⟨n₀,pos,main⟩ := VertexSplitting.critical
  refine ⟨n₀,pos,?_⟩
  intro W _ D _ v side d connected reg classOne split big threshold H
  let V := {w : W // w≠v}
  let e : Option V ≃ W := VertexSplitting.chart v
  let K := D.comap e
  let iso : K ≃g D := Iso.comap e D
  have eq : Fintype.card (V ⊕ Bool)=Fintype.card W+1 := by
    have card := Fintype.card_congr e
    rw [Fintype.card_option] at card
    rw [Fintype.card_sum,Fintype.card_bool]
    omega
  have haveSides (c : Bool) : ∃ w : V, K.Adj none (some w) ∧ side w.val=c := by
    obtain ⟨w,adj,value⟩ := split c
    exact ⟨⟨w,adj.ne.symm⟩,adj,value⟩
  have regular : K.IsRegularOfDegree d := fun w => (iso.degree_eq w).symm.trans (reg _)
  obtain ⟨maxD,index,_,proper⟩ := main K (fun w => side w.val) d (iso.connected_iff.mpr connected) regular
    (classOne.of_hom iso.toCopy.toLineGraphEmbedding.toHom) haveSides (eq ▸ big) (by rw [eq];simpa using threshold)
  change H.maxDegree=d at maxD
  change H.lineGraph.chromaticNumber=(d+1:ℕ) at index
  refine ⟨maxD,?_⟩
  change H.lineGraph.chromaticNumber=(H.maxDegree:ℕ∞)+1 ∧ _
  rw [maxD]
  exact ⟨by simpa only [Nat.cast_add,Nat.cast_one] using index,proper⟩

end Overfull
