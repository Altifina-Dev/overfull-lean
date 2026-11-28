import Overfull.FiveWeights
import Overfull.RepairClasses

/-! Counts and cut crossings of the actual compatible circuit used as a
donor for an exceptional five-label system. -/

namespace Overfull.FiveActual

open Finset ContractCircuit FiveCorners ColorCircuits
open private route_length from Overfull.ColorCircuits
open private cut_count from Overfull.RepairClasses

variable {P E : Type*} (A : System L P E)

def visited (c : Circuit A) := c.start.1 ::ₘ c.interior

theorem visited_card (c : Circuit A) : (visited A c).card=c.edges.card := by
  simp [visited,route_length A c.walk]

private noncomputable def incidenceCount (es : Multiset E) (v : L) : ℕ :=
  (es.map fun e => (if (A.left e).1=v then 1 else 0) + (if (A.right e).1=v then 1 else 0)).sum

private theorem route_counts {a b : Port L P} {es : Multiset E} {vs : Multiset L}
    (r : Route A a b es vs) (v : L) :
    incidenceCount A es v = 2*vs.count v + (if a.1=v then 1 else 0) + (if b.1=v then 1 else 0) := by
  induction r with
  | forward => simp [incidenceCount]
  | backward => simp [incidenceCount,add_comm]
  | @join a b c d es fs ks js _ _ eq _ ih jh =>
    have add : incidenceCount A (es+fs) v=incidenceCount A es v+incidenceCount A fs v := by simp [incidenceCount]
    rw [add,ih,jh]
    simp only [Multiset.count_add,Multiset.count_singleton,←eq]
    by_cases hit : b.1=v
    · simp [hit]; omega
    · simp [hit,Ne.symm hit]; omega

theorem circuit_incidences (c : Circuit A) (v : L) :
    incidenceCount A c.edges v = 2*(visited A c).count v := by
  rw [route_counts A c.walk,visited,Multiset.count_cons,c.closed]
  by_cases h : c.start.1=v
  · simp [h]; omega
  · simp [h,Ne.symm h]

private theorem incident_card (es : Multiset E) (loopless : ∀ e∈es, (A.left e).1≠(A.right e).1) (v : L) :
    (es.filter (incident A v)).card=incidenceCount A es v := by
  classical
  induction es using Multiset.induction_on with
  | empty => simp [incidenceCount]
  | cons e es ih =>
    have ne := loopless e (Multiset.mem_cons_self _ _)
    have rest := ih (fun x hx => loopless x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.filter_cons]
    have step : incidenceCount A (e ::ₘ es) v =
        ((if (A.left e).1=v then 1 else 0)+(if (A.right e).1=v then 1 else 0))+incidenceCount A es v := by
      simp only [incidenceCount,Multiset.map_cons,Multiset.sum_cons]
    rw [step]
    by_cases left : (A.left e).1=v <;> by_cases right : (A.right e).1=v
    · exact (ne (left.trans right.symm)).elim
    all_goals simp [incident,left,right,rest] <;> omega

theorem two_incidences (c : Circuit A) (loopless : ∀ e∈c.edges,(A.left e).1≠(A.right e).1)
    (v : L) (occurs : v∈visited A c) : (c.edges.filter (incident A v)).card=2 := by
  have one := Multiset.nodup_iff_count_le_one.mp c.simple v
  have pos := Multiset.count_pos.mpr occurs
  rw [incident_card A c.edges loopless,circuit_incidences]
  change (visited A c).count v ≤ 1 at one
  omega

private theorem unchanged_on_route {a b : Port L P} {es : Multiset E} {vs : Multiset L}
    (r : Route A a b es vs) (s : L→Bool) (same : ∀ e∈es, s (A.left e).1=s (A.right e).1) :
    s a.1=s b.1 ∧ ∀ u∈vs, s u=s a.1 := by
  induction r with
  | forward e => exact ⟨same e (by simp),by simp⟩
  | backward e => exact ⟨(same e (by simp)).symm,by simp⟩
  | @join a b c d es fs ks js first second eq _ ih jh =>
    obtain ⟨ab,vertices⟩ := ih (fun e he => same e (Multiset.mem_add.mpr (Or.inl he)))
    obtain ⟨cd,more⟩ := jh (fun e he => same e (Multiset.mem_add.mpr (Or.inr he)))
    refine ⟨ab.trans ((congrArg s eq).trans cd),?_⟩
    intro u hu
    simp only [Multiset.mem_add,Multiset.mem_singleton] at hu
    rcases hu with (h|rfl)|h
    · exact vertices _ h
    · exact ab.symm
    · exact (more _ h).trans ((congrArg s eq).symm.trans ab.symm)

/-- Two visited labels on different sides force at least two cut
edges in the native closed walk. -/
theorem crosses_twice (c : Circuit A) (s : L→Bool) {v w : L}
    (hv : v∈visited A c) (hw : w∈visited A c) (ne : s v≠s w) :
    2≤slack A c.edges s (fun _=>false) := by
  classical
  have actual : ∃ e∈c.edges, s (A.left e).1≠s (A.right e).1 := by
    by_contra! same
    have rest := (unchanged_on_route A c.walk s same).2
    have val (u : L) (hu : u∈visited A c) : s u=s c.start.1 := by
      rcases Multiset.mem_cons.mp hu with rfl|later
      · rfl
      · exact rest u later
    exact ne ((val _ hv).trans (val _ hw).symm)
  obtain ⟨e,he,cut⟩ := actual
  have pos : 0<(RepairClasses.cut A c.edges s).card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨e,Multiset.mem_filter.mpr ⟨he,cut⟩⟩
  obtain ⟨k,hk⟩ := FourLabel.circuit_even A c s
  rw [cut_count] at hk ⊢
  omega

end Overfull.FiveActual
