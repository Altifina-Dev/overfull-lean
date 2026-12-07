import Overfull.ContractCircuit
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! A path closed by one further edge is a compatible circuit. In the proof
of Theorem 4.1 (TeX lines 2444–2447): "In the quotient on the labels, the
auxiliary edge associated with each pair in `ℳ` closes the corresponding
path of `T₀`. Thus, in any color assigned to `T₀`, different auxiliary types
lie on separate circuits."

`F` is a graph on the labels, `ed u v` the edge of the forbidden system `A`
that realizes the edge `uv` of `F`, and `pt u v` its forbidden part at `u`.
Different edges of `F` at a label have different forbidden parts there. -/

namespace Overfull.V64

open ContractCircuit SimpleGraph

variable {X P E : Type*}

/-- The first vertices of the darts of a nonempty walk begin with its first
vertex. -/
theorem map_fst_darts_eq_cons {F : SimpleGraph X} {x y : X} (p : F.Walk x y) (notNil : ¬ p.Nil) :
    (p.darts.map fun d => d.fst) = x :: (p.darts.map fun d => d.fst).tail := by
  cases p with
  | nil => exact (notNil .nil).elim
  | cons _ _ => rfl

/-- The compatible route along a path. -/
theorem route_of_path (A : System X P E) (F : SimpleGraph X) (ed : X → X → E) (pt : X → X → P)
    (edge : ∀ u v, F.Adj u v →
      (A.left (ed u v) = (u,pt u v) ∧ A.right (ed u v) = (v,pt v u)) ∨
        (A.left (ed u v) = (v,pt v u) ∧ A.right (ed u v) = (u,pt u v)))
    (apart : ∀ v u w, F.Adj v u → F.Adj v w → u ≠ w → pt v u ≠ pt v w)
    {x y : X} (p : F.Walk x y) (path : p.IsPath) (notNil : ¬ p.Nil) :
    ∃ u w, F.Adj x u ∧ F.Adj y w ∧ u ∈ p.support ∧
      Route A (x,pt x u) (y,pt y w)
        (↑(p.darts.map fun d => ed d.fst d.snd) : Multiset E)
        (↑(p.darts.map fun d => d.fst).tail : Multiset X) := by
  induction p with
  | nil => exact (notNil .nil).elim
  | @cons x v y h q ih =>
    have step : Route A (x,pt x v) (v,pt v x) {ed x v} 0 := by
      rcases edge x v h with ⟨l,r⟩ | ⟨l,r⟩
      · have s := Route.forward (G := A) (ed x v)
        rw [l,r] at s
        exact s
      · have s := Route.backward (G := A) (ed x v)
        rw [l,r] at s
        exact s
    cases q with
    | nil =>
      refine ⟨v,x,h,h.symm,?_,?_⟩
      · rw [Walk.support_cons]
        exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
      · exact step
    | @cons _ v' _ h' q' =>
      obtain ⟨u,w,adjU,adjW,uMem,route⟩ := ih path.of_cons Walk.not_nil_cons
      have xNot : x ∉ (Walk.cons h' q').support := ((Walk.cons_isPath_iff h _).mp path).2
      have allowed : pt v x ≠ pt v u :=
        apart v x u h.symm adjU fun eq => xNot (eq ▸ uMem)
      have joined := Route.join step route rfl allowed
      refine ⟨v,w,h,adjW,?_,?_⟩
      · rw [Walk.support_cons]
        exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
      · have e1 : (↑((Walk.cons h (Walk.cons h' q')).darts.map fun d => ed d.fst d.snd) :
            Multiset E) =
            {ed x v} + ↑((Walk.cons h' q').darts.map fun d => ed d.fst d.snd) := by
          rw [Walk.darts_cons,List.map_cons,← Multiset.cons_coe,Multiset.singleton_add]
        have e2 : (↑(((Walk.cons h (Walk.cons h' q')).darts.map fun d => d.fst).tail) :
            Multiset X) =
            0 + {v} + ↑(((Walk.cons h' q').darts.map fun d => d.fst).tail) := by
          rw [zero_add,Multiset.singleton_add,Multiset.cons_coe]
          rfl
        rw [e1,e2]
        exact joined

/-- A path of `F` from `x` to `y`, closed by an edge `e₀` between `x` and `y`
whose forbidden parts at `x` and `y` are those of no edge of the path, is a
compatible circuit. -/
theorem circuit_of_path (A : System X P E) (F : SimpleGraph X) (ed : X → X → E) (pt : X → X → P)
    (edge : ∀ u v, F.Adj u v →
      (A.left (ed u v) = (u,pt u v) ∧ A.right (ed u v) = (v,pt v u)) ∨
        (A.left (ed u v) = (v,pt v u) ∧ A.right (ed u v) = (u,pt u v)))
    (apart : ∀ v u w, F.Adj v u → F.Adj v w → u ≠ w → pt v u ≠ pt v w)
    {x y : X} (p : F.Walk x y) (path : p.IsPath) (ne : x ≠ y) (e₀ : E) (α β : P)
    (left : A.left e₀ = (x,α)) (right : A.right e₀ = (y,β))
    (hα : ∀ u, F.Adj x u → pt x u ≠ α) (hβ : ∀ w, F.Adj y w → pt y w ≠ β)
    (fresh : ∀ d ∈ p.darts, ed d.fst d.snd ≠ e₀)
    (nodup : (p.darts.map fun d => ed d.fst d.snd).Nodup) :
    ∃ c : Circuit A, ∀ e, e ∈ c.edges ↔ e = e₀ ∨ ∃ d ∈ p.darts, ed d.fst d.snd = e := by
  have notNil : ¬ p.Nil := Walk.not_nil_of_ne ne
  obtain ⟨u,w,adjU,adjW,_,route⟩ := route_of_path A F ed pt edge apart p path notNil
  have back : Route A (y,β) (x,α) {e₀} 0 := by
    have s := Route.backward (G := A) e₀
    rw [left,right] at s
    exact s
  have all := Route.join route back rfl (hβ w adjW)
  have support : (x ::ₘ ((↑((p.darts.map fun d => d.fst).tail) : Multiset X) + {y} + 0)) =
      ↑p.support := by
    rw [add_zero,← Multiset.coe_singleton,Multiset.coe_add,Multiset.cons_coe,
      ← List.cons_append,← map_fst_darts_eq_cons p notNil,Walk.map_fst_darts_append]
  have simple : (x ::ₘ ((↑((p.darts.map fun d => d.fst).tail) : Multiset X) + {y} + 0)).Nodup := by
    rw [support]
    exact Multiset.coe_nodup.mpr path.support_nodup
  have edges : ((↑(p.darts.map fun d => ed d.fst d.snd) : Multiset E) + {e₀}) =
      e₀ ::ₘ ↑(p.darts.map fun d => ed d.fst d.snd) := by
    rw [add_comm,Multiset.singleton_add]
  have distinct : ((↑(p.darts.map fun d => ed d.fst d.snd) : Multiset E) + {e₀}).Nodup := by
    rw [edges,Multiset.nodup_cons]
    refine ⟨fun mem => ?_,Multiset.coe_nodup.mpr nodup⟩
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp (Multiset.mem_coe.mp mem)
    exact fresh d hd eq
  refine ⟨⟨(x,pt x u),(x,α),_,_,all,rfl,(hα u adjU).symm,simple,distinct⟩,fun e => ?_⟩
  change e ∈ (↑(p.darts.map fun d => ed d.fst d.snd) : Multiset E) + {e₀} ↔ _
  rw [edges,Multiset.mem_cons,Multiset.mem_coe,List.mem_map]

end Overfull.V64
