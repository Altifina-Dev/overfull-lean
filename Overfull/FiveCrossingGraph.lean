import Overfull.FiveMatching
import Overfull.BoundaryApplication

/-! Physical crossing edges and their native contracted ports. A
coloring of all selected crossings by the selected palette extends to
the full crossing graph, retaining all other original color classes. -/

namespace Overfull.BoundaryCrossing

open Finset SimpleGraph ContractCircuit ColorCircuits FiveActual
open scoped Classical
open private edge_ends_spec from Overfull.BoundaryCuts
open private cut_pair from Overfull.BoundaryApplication

variable {V L C : Type*} (J : SimpleGraph V) (lab : V→L)

def graph : SimpleGraph V where
  Adj u v := J.Adj u v ∧ lab u≠lab v
  symm.symm _ _ h := ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl _ h := h.2 rfl

instance [DecidableRel J.Adj] [DecidableEq L] : DecidableRel (graph J lab).Adj :=
  fun _ _ => instDecidableAnd

theorem graph_le : graph J lab≤J := fun _ _ h => h.1

def original (e : (graph J lab).edgeSet) : J.edgeSet := ⟨e.val,edgeSet_mono (graph_le J lab) e.property⟩

theorem original_injective : Function.Injective (original J lab) := fun _ _ eq =>
  Subtype.ext (congrArg (fun e : J.edgeSet => e.val) eq)

noncomputable def system : System L V (graph J lab).edgeSet where
  left e := let v := (graphEdgeEnds (graph J lab) e).1; (lab v,v)
  right e := let v := (graphEdgeEnds (graph J lab) e).2; (lab v,v)

theorem loopless (e : (graph J lab).edgeSet) :
    ((system J lab).left e).1≠((system J lab).right e).1 := by
  have adjacent : (graph J lab).Adj (graphEdgeEnds (graph J lab) e).1 (graphEdgeEnds (graph J lab) e).2 := by
    apply (graph J lab).mem_edgeSet.mp
    rw [edge_ends_spec]; exact e.property
  exact adjacent.2

theorem hits (e : (graph J lab).edgeSet) (q : Port L V) :
    Hits (system J lab) q e ↔ q.1=lab q.2 ∧ q.2∈e.val := by
  obtain ⟨i,u⟩ := q
  rw [←edge_ends_spec (graph J lab) e,Sym2.mem_iff]
  change ((lab _,_)=(i,u) ∨ (lab _,_)=(i,u)) ↔ _
  constructor
  · rintro (h|h)
    · exact ⟨(congrArg Prod.fst h).symm.trans (congrArg lab (congrArg Prod.snd h)),Or.inl (congrArg Prod.snd h).symm⟩
    · exact ⟨(congrArg Prod.fst h).symm.trans (congrArg lab (congrArg Prod.snd h)),Or.inr (congrArg Prod.snd h).symm⟩
  · rintro ⟨label,h|h⟩
    · exact Or.inl (Prod.ext ((congrArg lab h.symm).trans label.symm) h.symm)
    · exact Or.inr (Prod.ext ((congrArg lab h.symm).trans label.symm) h.symm)

variable [Fintype V] [DecidableEq V] [DecidableRel J.Adj] [DecidableEq L]

noncomputable def selected (f : J.lineGraph.Coloring C) (K : Finset C) :=
  univ.filter fun e : (graph J lab).edgeSet => f (original J lab e)∈K

theorem class_matching (f : J.lineGraph.Coloring C) (c : C) :
    Matching (system J lab) (selected J lab f {c}) := by
  intro p a ha b hb hit₁ hit₂
  have ca : f (original J lab a)=c := by simpa [selected] using ha
  have cb : f (original J lab b)=c := by simpa [selected] using hb
  by_contra ne
  apply f.valid (lineGraph_adj_iff_exists.mpr ⟨(original_injective J lab).ne ne,p.2,
    ((hits J lab a p).mp hit₁).2,((hits J lab b p).mp hit₂).2⟩) (ca.trans cb.symm)

omit [DecidableEq V] in
theorem selected_iff (f : J.lineGraph.Coloring C) (K : Finset C) (e : (graph J lab).edgeSet) :
    e∈selected J lab f K ↔ f (original J lab e)∈K := by simp [selected]

/-- The selected classes are recolored as whole classes. Every other
crossing edge retains its original color. The final clause identifies
the complete physical selected edge set after recoloring. -/
theorem realize (f : J.lineGraph.Coloring C) (K : Finset C)
    (paint : selected J lab f K → K)
    (proper : ∀ e f : selected J lab f K, ∀ p : Port L V,
      Hits (system J lab) p e.val → Hits (system J lab) p f.val → paint e=paint f → e=f) :
    ∃ g : (graph J lab).lineGraph.Coloring C,
      (∀ e (h : e∈selected J lab f K), g e=(paint ⟨e,h⟩).val) ∧
      (∀ e, f (original J lab e)∉K → g e=f (original J lab e)) ∧
      ∀ e, g e∈K ↔ f (original J lab e)∈K := by
  classical
  let col (e : (graph J lab).edgeSet) := if h : e∈selected J lab f K then (paint ⟨e,h⟩).val else f (original J lab e)
  let g : (graph J lab).lineGraph.Coloring C := Coloring.mk col (by
    intro e a adj same
    obtain ⟨ne,u,ue,ua⟩ := lineGraph_adj_iff_exists.mp adj
    by_cases he : e∈selected J lab f K <;> by_cases ha : a∈selected J lab f K
    · have pe : Hits (system J lab) (lab u,u) e := (hits J lab e _).mpr ⟨rfl,ue⟩
      have pa : Hits (system J lab) (lab u,u) a := (hits J lab a _).mpr ⟨rfl,ua⟩
      have eq : paint ⟨e,he⟩=paint ⟨a,ha⟩ := Subtype.ext (by simpa [col,he,ha] using same)
      exact ne (congrArg Subtype.val (proper ⟨e,he⟩ ⟨a,ha⟩ _ pe pa eq))
    · have eq : (paint ⟨e,he⟩).val=f (original J lab a) := by simpa [col,he,ha] using same
      exact ha ((selected_iff J lab f K a).mpr (eq ▸ (paint ⟨e,he⟩).property))
    · have eq : f (original J lab e)=(paint ⟨a,ha⟩).val := by simpa [col,he,ha] using same
      exact he ((selected_iff J lab f K e).mpr (eq.symm ▸ (paint ⟨a,ha⟩).property))
    · apply f.valid (lineGraph_adj_iff_exists.mpr ⟨(original_injective J lab).ne ne,u,ue,ua⟩)
      simpa [col,he,ha] using same)
  refine ⟨g,fun e h => by change col e=_; simp [col,h],?_,?_⟩
  · intro e dead
    change col e=_
    simp [col,selected_iff,dead]
  · intro e
    change col e∈K ↔ _
    by_cases h : e∈selected J lab f K
    · simp [col,h,(selected_iff J lab f K e).mp h]
    · simp [col,h]

noncomputable def portion (s : L→Bool) : Finset V := univ.filter fun v => s (lab v)=true

/-- Original graph cuts of unions of assigned labels agree, as actual
edge sets, with the cuts of the crossing graph. -/
theorem cuts_equal (s : L→Bool) :
    graphCutEdges (graph J lab) (portion lab s)=graphCutEdges J (portion lab s) := by
  classical
  ext a
  induction a using Sym2.inductionOn with
  | _ x y =>
    rw [cut_pair,cut_pair]
    have inPart (v : V) : v∈portion lab s ↔ s (lab v)=true := by simp [portion]
    change (J.Adj x y ∧ lab x≠lab y) ∧ _ ↔ _
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨adj,diff⟩
      refine ⟨⟨adj,fun eq => diff ?_⟩,diff⟩
      rw [inPart,inPart,eq]

end Overfull.BoundaryCrossing
