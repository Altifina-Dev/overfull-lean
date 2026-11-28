import Overfull.BoundaryExtraBudget
import Overfull.BoundaryEligible
import Overfull.FiveAugment

/-! A degree bound on the precise original edges on which the circuit
painting can cause conflicts. A private auxiliary port has no such edges. -/

namespace Overfull.BoundaryCrossing

open Finset SimpleGraph ContractCircuit ColorCircuits BoundaryRecords
open scoped Classical
open private crossing_color from Overfull.BoundaryEligible

variable {V L T : Type} [Fintype V] [DecidableEq V] [DecidableEq L]
    (J : SimpleGraph V) [DecidableRel J.Adj] (lab : V→L) {d : ℕ}

theorem selected_degree (f : J.lineGraph.Coloring (Fin d)) (K : Finset (Fin d)) (p : Port L V) :
    ((selected J lab f K).filter (Hits (system J lab) p)).card≤(crossingColors f lab K p.2).card := by
  classical
  let F := (selected J lab f K).filter (Hits (system J lab) p)
  apply card_le_card_of_injOn (fun e=>(f (original J lab e)))
  · intro e he
    obtain ⟨selected,atPort⟩ := mem_filter.mp he
    exact crossing_color J lab f K e ((hits J lab e p).mp atPort).2 ((selected_iff J lab f K e).mp selected)
  · intro e he a ha eq
    by_contra ne
    have ev := ((hits J lab e p).mp (mem_filter.mp he).2).2
    have av := ((hits J lab a p).mp (mem_filter.mp ha).2).2
    exact f.valid (lineGraph_adj_iff_exists.mpr ⟨(original_injective J lab).ne ne,p.2,ev,av⟩) eq

theorem auxiliary_budget (f : J.lineGraph.Coloring (Fin d)) (pin : T→Bool→L) (R K : Finset (Fin d))
    (extra : (K\R).card≤33) (s : ℕ) {α : ℝ} (positive : 0≤α)
    (fraction : R.card≤3*s)
    (small : ∀ v,((crossingColors f lab R v).card:ℝ)≤max ((R.card:ℝ)/100) (10001*α*d)+500000)
    (room : ∀ q b : ℕ,R.card≤3*q → (b:ℝ)≤max ((R.card:ℝ)/100) (10001*α*d)+500000+41*α*d+1000 →
      20*b+31<q) :
    let A := system J lab
    let real := (selected J lab f K).map (Function.Embedding.inl :
      (graph J lab).edgeSet ↪ BoundaryAugment.AuxEdge (graph J lab).edgeSet T d)
    ∃ b : ℕ,20*b+31<s ∧ ∀ p,(real.filter (Hits (BoundaryAugment.system A pin d) p)).card≤b := by
  classical
  let A := system J lab
  let B := BoundaryAugment.system A pin d
  let real := (selected J lab f K).map (Function.Embedding.inl :
    (graph J lab).edgeSet ↪ BoundaryAugment.AuxEdge (graph J lab).edgeSet T d)
  let m (v : V) := (crossingColors f lab K v).card
  let cap := max ((R.card:ℝ)/100) (10001*α*d)+500000+41*α*d+1000
  let b := ⌊cap⌋₊
  have bound (v : V) : (m v:ℝ)≤cap := by
    have plus := crossing_after_extras f lab R K extra v
    have realPlus : (m v:ℝ)≤(crossingColors f lab R v).card+33 := by exact_mod_cast plus
    have inc : 0≤41*α*(d:ℝ) := by positivity
    dsimp [cap]
    linarith only [small v,realPlus,inc]
  have below (v : V) : m v≤b := Nat.le_floor (bound v)
  have c0 : 0≤cap := by dsimp [cap]; positivity
  have enough : 20*b+31<s := room s b fraction (Nat.floor_le c0)
  refine ⟨b,enough,?_⟩
  rintro ⟨i,v|v⟩
  · have eq : real.filter (Hits B (i,Sum.inl v))=
        ((selected J lab f K).filter (Hits A (i,v))).map Function.Embedding.inl := by
      ext e
      rcases e with e|e
      · simp [real,B,BoundaryAugment.system,BoundaryAugment.place,Hits,A,Prod.ext_iff]
      · simp [real]
    change (real.filter (Hits B (i,Sum.inl v))).card≤b
    rw [eq,card_map]
    exact (selected_degree J lab f K (i,v)).trans (below v)
  · have empty : real.filter (Hits B (i,Sum.inr v))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨realE,hit⟩ := mem_filter.mp he
      obtain ⟨e,_,rfl⟩ := mem_map.mp realE
      simp [B,BoundaryAugment.system,BoundaryAugment.place,Hits] at hit
    change (real.filter (Hits B (i,Sum.inr v))).card≤b
    simp [empty]

end Overfull.BoundaryCrossing
