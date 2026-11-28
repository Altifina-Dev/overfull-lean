import Overfull.BoundaryEligible
import Overfull.BoundaryStarColors

/-! Actual internal small links, private stars, and deleted ordinary edges
of the detached boundary graph. -/

namespace Overfull.BoundaryInternal

open Finset SimpleGraph BoundaryRecords BoundaryCrossing BoundaryStars KempeSelection
open scoped Classical

variable {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lab : V→L) (part : V→Option (Fin 5)) (d : ℕ) (α : ℝ)

private def held (x y : V) : Prop :=
  part x=none ∧ ∃ i, part y=some i ∧ Large G d part α x i

private def intermediate : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (lab x≠lab y ∨ part x=none ∨ part y=none)
  symm.symm _ _ h := ⟨h.1.symm,h.2.elim (fun ne=>Or.inl ne.symm) (fun m=>Or.inr m.symm)⟩
  loopless.irrefl _ h := h.1.ne rfl

private def smallGraph : SimpleGraph V where
  Adj x y := (intermediate G lab part).Adj x y ∧ (lab x≠lab y ∨ ¬held G part d α x y ∧ ¬held G part d α y x)
  symm.symm _ _ h := ⟨h.1.symm,h.2.elim (fun ne=>Or.inl ne.symm) (fun m=>Or.inr m.symm)⟩
  loopless.irrefl _ h := h.1.ne rfl

private noncomputable instance : DecidableRel (intermediate G lab part).Adj := fun _ _ => Classical.propDecidable _
private noncomputable instance : DecidableRel (smallGraph G lab part d α).Adj := fun _ _ => Classical.propDecidable _

private theorem additions (U : Finset V) (ex : ∀ v, part v=none ↔ v∈U) (f : G.lineGraph.Coloring (Fin d))
    (ha : 0≤α) (size : (U.card:ℝ)≤α*d) (low : ∀ u∉U,(G.degree u:ℝ)≤α*d) (v : V) :
    ((((smallGraph G lab part d α).incidenceFinset v).filter
      (fun e => e∉(BoundaryCrossing.graph G lab).edgeSet)).card:ℝ)≤41*α*d := by
  let K := smallGraph G lab part d α
  let H := BoundaryCrossing.graph G lab
  let added := (K.incidenceFinset v).filter (fun e => e∉H.edgeSet)
  have sub : K≤G := fun _ _ near => near.1.1
  by_cases vu : v∈U
  · let P (w : V) := ¬∃ i, part w=some i ∧ Large G d part α v i
    let N := (G.neighborFinset v).filter P
    have inc : added⊆N.image (fun w => s(v,w)) := by
      intro e he
      obtain ⟨here,out⟩ := mem_filter.mp he
      obtain ⟨ground,ve⟩ := mem_incidenceFinset.mp here
      induction e using Sym2.inductionOn with
      | _ x y =>
        have showMem (w : V) (vw : K.Adj v w) (notH : ¬H.Adj v w) : w∈N := by
          have equal : lab v=lab w := by_contra (fun ne => notH ⟨sub vw,ne⟩)
          have no := (vw.2.resolve_left (not_not.mpr equal)).1
          exact mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr (sub vw),fun large => no ⟨(ex v).mpr vu,large⟩⟩
        obtain rfl|rfl := Sym2.mem_iff.mp ve
        · exact mem_image.mpr ⟨y,showMem y ground out,rfl⟩
        · exact mem_image.mpr ⟨x,showMem x (show K.Adj x v from ground).symm (fun h => out h.symm),Sym2.eq_swap⟩
    have count : (added.card:ℝ)≤N.card := by exact_mod_cast (card_le_card inc).trans card_image_le
    have bound := outside_large_links f part U ex v size ha
    rw [card_colorsAt] at bound
    exact count.trans bound
  · have inc : added⊆G.incidenceFinset v := fun e he => by
      obtain ⟨ground,ve⟩ := mem_incidenceFinset.mp (mem_filter.mp he).1
      exact mem_incidenceFinset.mpr ⟨edgeSet_mono sub ground,ve⟩
    have count : (added.card:ℝ)≤G.degree v := by
      exact_mod_cast (card_le_card inc).trans_eq (G.card_incidenceFinset_eq_degree v)
    have bound := low v vu
    nlinarith only [count,bound,mul_nonneg ha (Nat.cast_nonneg d (α:=ℝ))]

/-- Restore the graph from the colouring supplied by the five-label step.
The only numerical input is the common bound on all vertices of the chosen
palette. The internal graphs and all the edge-extension premises are derived. -/
theorem reinsert (U : Finset V) (ex : ∀ v, part v=none ↔ v∈U) (orig : G.lineGraph.Coloring (Fin d))
    (f : (BoundaryCrossing.graph G lab).lineGraph.Coloring (Fin d)) (Q : Finset (Fin d)) (dp : 0<d)
    (ha : 0≤α) (tiny : α≤1/4) (size : (U.card:ℝ)≤α*d)
    (full : ∀ u∈U,G.degree u=d) (low : ∀ u∉U,(G.degree u:ℝ)≤α*d)
    (privateEnd : HasPrivateLarge G d part α) (same : ∀ e, f e∈Q ↔ orig (original G lab e)∈Q)
    {M : ℝ} (bound : ∀ v, ((crossingColors orig lab Q v).card:ℝ)≤M)
    (space : ∀ b : ℕ,(b:ℝ)≤M+41*α*d → 2*b<Q.card) :
    ∃ g : G.lineGraph.Coloring (Fin d), ∀ i c,
      Even ((((univ.filter fun v => lab v=i).filter (fun v => hit g v c)).card:ℤ) -
        ((univ.filter fun v => lab v=i).filter (fun v => hit f v c)).card) := by
  classical
  let H := BoundaryCrossing.graph G lab
  let K := smallGraph G lab part d α
  let J := intermediate G lab part
  have hk : H≤K := fun _ _ h => ⟨⟨h.1,Or.inl h.2⟩,Or.inl h.2⟩
  have kj : K≤J := fun _ _ h => h.1
  have jg : J≤G := fun _ _ h => h.1
  let deg (v : V) := (eligibleAt H K f Q v).card
  have degBound (v) : (deg v:ℝ)≤M+41*α*d := by
    have natB := eligible_bound G lab K (kj.trans jg) orig f Q same v
    have realB : (deg v:ℝ)≤(crossingColors orig lab Q v).card+
        (((K.incidenceFinset v).filter (fun e => e∉H.edgeSet)).card:ℝ) := by exact_mod_cast natB
    linarith only [realB,bound v,additions G lab part d α U ex orig ha size low v]
  by_cases empty : IsEmpty V
  · let _ := empty
    let g : G.lineGraph.Coloring (Fin d) := Coloring.mk (fun e => isEmptyElim e.val.out.1) (fun {x} => isEmptyElim x.val.out.1)
    exact ⟨g,fun _ _ => by simp⟩
  have nv : Nonempty V := not_isEmpty_iff.mp empty
  obtain ⟨z,_,best⟩ := exists_max_image (univ : Finset V) deg (univ_nonempty_iff.mpr nv)
  have stars (e : J.edgeSet) (absent : e.val∉K.edgeSet) :
      ∃ u v,e.val=s(u,v) ∧ J.degree u≤d ∧ J.degree v=1 := by
    obtain ⟨e,ground⟩ := e
    induction e using Sym2.inductionOn with
    | _ x y =>
      have near : J.Adj x y := ground
      have out : ¬K.Adj x y := absent
      have split : held G part d α x y ∨ held G part d α y x := by
        by_contra neither
        exact out ⟨near,Or.inr (not_or.mp neither)⟩
      have oriented (u v : V) (uv : J.Adj u v) (heldHere : held G part d α u v) : J.degree u≤d ∧ J.degree v=1 := by
        obtain ⟨hu,i,vi,large⟩ := heldHere
        have one : J.neighborFinset v={u} := by
          ext w
          simp only [mem_singleton,(J.mem_neighborFinset v w)]
          exact ⟨fun edge => (privateEnd u hu i large v (jg uv) vi w).mp (jg edge),fun eq => eq ▸ uv.symm⟩
        have d1 := congrArg card one
        simp only [card_neighborFinset_eq_degree,card_singleton] at d1
        exact ⟨(show J.degree u≤G.degree u from degree_le_of_le jg).trans_eq (full u ((ex u).mp hu)),d1⟩
      rcases split with xy|yx
      · exact ⟨x,y,rfl,oriented x y near xy⟩
      · exact ⟨y,x,Sym2.eq_swap,oriented y x near.symm yx⟩
  have light (u v : V) (uv : G.Adj u v) (gone : ¬J.Adj u v) : G.degree u+G.degree v<d := by
    have a := low u (fun m => gone ⟨uv,Or.inr (Or.inl ((ex u).mpr m))⟩)
    have b := low v (fun m => gone ⟨uv,Or.inr (Or.inr ((ex v).mpr m))⟩)
    have realLt : (G.degree u:ℝ)+G.degree v<d := by
      nlinarith only [a,b,mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg d (α:=ℝ)),(by exact_mod_cast dp : 0<(d:ℝ))]
    exact_mod_cast realLt
  obtain ⟨g,_,parity⟩ := restore_parts H K J G hk kj jg f Q dp (deg z) (fun v => best v (mem_univ v))
    (space _ (degBound z)) stars light (fun i : L => univ.filter (fun v => lab v=i)) (fun _ u v uv absent => by
      have eq : lab u=lab v := by_contra (fun ne => absent ⟨uv,ne⟩)
      simp [eq])
  exact ⟨g,parity⟩

end Overfull.BoundaryInternal
