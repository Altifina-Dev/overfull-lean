import Overfull.V64BoundaryCompletionSelectedColors

/-! The selected colors on compatible circuits of a forbidden system, in the
completion of the proof of Theorem 4.1 (TeX lines 2576–2623), for no, one or
two auxiliary types.

`A` is the quotient system on at most five labels, `cs` the family of
edge-disjoint compatible circuits (the decomposition of `H` together with the
separate circuits of the reserve colors), `real` the set of their edges that
are not auxiliary, and each auxiliary type is a set of edges through one
port, the auxiliary vertex at an endpoint label. The type `C` consists of the
selected colors. The result is a color for every circuit and the induced
coloring of the edges of `real`, in which two edges through a common port,
that is, at a common vertex of `J⁺`, have different colors
(`ColorCircuits.Realizes`). -/

namespace Overfull.V64

open Finset ContractCircuit ColorCircuits
open scoped Classical

namespace SelectedColors

variable {X P E T C : Type*}

/-- The circuits with an edge of an auxiliary type are as many as the edges
of the type: a circuit "contains at most one edge of each auxiliary type,
since two edges of that type would use the same forbidden part at its
endpoint label" (TeX lines 2583–2585). -/
private theorem card_with_type (A : System X P E) (cs : T → Circuit A)
    (unique : ∀ i j e, e ∈ (cs i).edges → e ∈ (cs j).edges → i = j) (aux : Finset E)
    (port : ∃ p, ∀ e ∈ aux, Hits A p e) (on : ∀ e ∈ aux, ∃ i, e ∈ (cs i).edges)
    (S : Finset T) (hS : ∀ i, i ∈ S ↔ ∃ e ∈ aux, e ∈ (cs i).edges) : S.card = aux.card := by
  obtain ⟨p,hp⟩ := port
  choose owner hOwner using on
  symm
  apply card_bij (fun e he => owner e he)
  · intro e he
    exact (hS _).mpr ⟨e,he,hOwner e he⟩
  · intro e he e' he' same
    have h1 := hOwner e he
    have h2 := hOwner e' he'
    rw [← same] at h2
    exact circuit_matching A (cs (owner e he)) p h1 h2 (hp e he) (hp e' he')
  · intro i hi
    obtain ⟨e,he,ei⟩ := (hS i).mp hi
    exact ⟨e,he,unique _ _ e (hOwner e he) ei⟩

/-- No auxiliary type (TeX lines 2610–2623): every circuit is inserted into
a selected color, using `10d < s`. -/
theorem color_circuits_none [Fintype X] [Fintype T] [Fintype C] (A : System X P E)
    (five : Fintype.card X ≤ 5) (cs : T → Circuit A)
    (unique : ∀ i j e, e ∈ (cs i).edges → e ∈ (cs j).edges → i = j) (real : Finset E)
    (cover : ∀ e ∈ real, ∃ i, e ∈ (cs i).edges) (d s : ℕ)
    (degree : ∀ p, (real.filter (Hits A p)).card ≤ d) (hs : s ≤ Fintype.card C)
    (ten : 10 * d < s) :
    ∃ (paint : T → C) (edgeColor : real → C), Realizes A real cs paint edgeColor := by
  obtain ⟨paint,proper⟩ := assign_no_type (C := C) (fun i => footprint A real (cs i)) d
    (fun p => by
      refine le_trans (le_of_eq ?_) ((footprint_degree A real cs unique p).trans (degree p))
      congr 1
      ext i
      simp only [mem_filter,mem_univ,true_and])
    (fun i => footprint_ten A real (cs i) five) (by omega)
  obtain ⟨edgeColor,assign,legal⟩ := realize_edges A real cs cover unique paint proper
  exact ⟨paint,edgeColor,assign,legal⟩

/-- One auxiliary type (TeX lines 2585–2588 and 2614–2623): "If there is one
type, give its `s+t` circuits distinct selected colors", so that "every
selected color receives exactly one edge of each auxiliary type"; then every
remaining circuit is inserted into a selected color. -/
theorem color_circuits_one [Fintype X] [Fintype T] [Fintype C] (A : System X P E)
    (five : Fintype.card X ≤ 5) (cs : T → Circuit A)
    (unique : ∀ i j e, e ∈ (cs i).edges → e ∈ (cs j).edges → i = j) (real aux : Finset E)
    (cover : ∀ e ∈ real, ∃ i, e ∈ (cs i).edges) (port : ∃ p, ∀ e ∈ aux, Hits A p e)
    (on : ∀ e ∈ aux, ∃ i, e ∈ (cs i).edges) (cardAux : aux.card = Fintype.card C) (d s : ℕ)
    (degree : ∀ p, (real.filter (Hits A p)).card ≤ d) (hs : s ≤ Fintype.card C)
    (ten : 10 * d < s) :
    ∃ (paint : T → C) (edgeColor : real → C), Realizes A real cs paint edgeColor ∧
      ∀ a, ∃! i, (∃ e ∈ aux, e ∈ (cs i).edges) ∧ paint i = a := by
  obtain ⟨first,hfirst⟩ : ∃ first : Finset T, ∀ i, i ∈ first ↔ ∃ e ∈ aux, e ∈ (cs i).edges :=
    ⟨univ.filter fun i => ∃ e ∈ aux, e ∈ (cs i).edges,fun i => by simp⟩
  have cardFirst : first.card = Fintype.card C :=
    (card_with_type A cs unique aux port on first hfirst).trans cardAux
  obtain ⟨paint,proper,exact⟩ := assign_one_type (fun i => footprint A real (cs i)) d
    (fun p => by
      refine le_trans (le_of_eq ?_) ((footprint_degree A real cs unique p).trans (degree p))
      congr 1
      ext i
      simp only [mem_filter,mem_univ,true_and])
    first cardFirst (fun i _ => footprint_ten A real (cs i) five) (by omega)
  obtain ⟨edgeColor,assign,legal⟩ := realize_edges A real cs cover unique paint proper
  refine ⟨paint,edgeColor,⟨assign,legal⟩,fun a => ?_⟩
  obtain ⟨i,⟨iF,pa⟩,uniq⟩ := exact a
  exact ⟨i,⟨(hfirst i).mp iF,pa⟩,fun j hj => uniq j ⟨(hfirst j).mpr hj.1,hj.2⟩⟩

/-- Two auxiliary types (TeX lines 2585–2623). The hypothesis `separate` is
the sentence "The separate paths of `T₀` give `g ≥ s`": at least `s` circuits
contain an edge of the first type and none of the second. The inequality
`16d < s` is that of (4.4); it gives `10d < s`, which the insertion of the
remaining circuits uses. Every selected color receives exactly one circuit,
hence exactly one edge, of each auxiliary type. -/
theorem color_circuits_two [Fintype X] [Fintype T] [Fintype C] (A : System X P E)
    (five : Fintype.card X ≤ 5) (cs : T → Circuit A)
    (unique : ∀ i j e, e ∈ (cs i).edges → e ∈ (cs j).edges → i = j)
    (real aux₁ aux₂ : Finset E) (cover : ∀ e ∈ real, ∃ i, e ∈ (cs i).edges)
    (notReal₁ : ∀ e ∈ aux₁, e ∉ real) (notReal₂ : ∀ e ∈ aux₂, e ∉ real)
    (port₁ : ∃ p, ∀ e ∈ aux₁, Hits A p e) (port₂ : ∃ p, ∀ e ∈ aux₂, Hits A p e)
    (on₁ : ∀ e ∈ aux₁, ∃ i, e ∈ (cs i).edges) (on₂ : ∀ e ∈ aux₂, ∃ i, e ∈ (cs i).edges)
    (card₁ : aux₁.card = Fintype.card C) (card₂ : aux₂.card = Fintype.card C) (d s : ℕ)
    (degree : ∀ p, (real.filter (Hits A p)).card ≤ d) (hs : s ≤ Fintype.card C)
    (sixteen : 16 * d < s)
    (separate : s ≤ (univ.filter fun i =>
      (∃ e ∈ aux₁, e ∈ (cs i).edges) ∧ ¬ ∃ e ∈ aux₂, e ∈ (cs i).edges).card) :
    ∃ (paint : T → C) (edgeColor : real → C), Realizes A real cs paint edgeColor ∧
      (∀ a, ∃! i, (∃ e ∈ aux₁, e ∈ (cs i).edges) ∧ paint i = a) ∧
      ∀ a, ∃! i, (∃ e ∈ aux₂, e ∈ (cs i).edges) ∧ paint i = a := by
  obtain ⟨first,hfirst⟩ : ∃ first : Finset T, ∀ i, i ∈ first ↔ ∃ e ∈ aux₁, e ∈ (cs i).edges :=
    ⟨univ.filter fun i => ∃ e ∈ aux₁, e ∈ (cs i).edges,fun i => by simp⟩
  obtain ⟨second,hsecond⟩ : ∃ second : Finset T,
      ∀ i, i ∈ second ↔ ∃ e ∈ aux₂, e ∈ (cs i).edges :=
    ⟨univ.filter fun i => ∃ e ∈ aux₂, e ∈ (cs i).edges,fun i => by simp⟩
  have cardFirst : first.card = Fintype.card C :=
    (card_with_type A cs unique aux₁ port₁ on₁ first hfirst).trans card₁
  have cardSecond : second.card = Fintype.card C :=
    (card_with_type A cs unique aux₂ port₂ on₂ second hsecond).trans card₂
  have large : 16 * d < (first \ second).card := by
    refine sixteen.trans_le (separate.trans (card_le_card ?_))
    intro i hi
    obtain ⟨h1,h2⟩ := (mem_filter.mp hi).2
    exact mem_sdiff.mpr ⟨(hfirst i).mpr h1,fun h => h2 ((hsecond i).mp h)⟩
  obtain ⟨paint,proper,exact₁,exact₂⟩ := assign_two_types (fun i => footprint A real (cs i)) d
    (fun p => by
      refine le_trans (le_of_eq ?_) ((footprint_degree A real cs unique p).trans (degree p))
      congr 1
      ext i
      simp only [mem_filter,mem_univ,true_and])
    first second cardFirst cardSecond large
    (fun i hi => by
      obtain ⟨e,he,ei⟩ := (hfirst i).mp (mem_sdiff.mp hi).1
      exact footprint_eight A real (cs i) five ei (notReal₁ e he))
    (fun i hi => by
      obtain ⟨e,he,ei⟩ := (hsecond i).mp (mem_sdiff.mp hi).1
      exact footprint_eight A real (cs i) five ei (notReal₂ e he))
    (fun i _ _ => footprint_ten A real (cs i) five) (by omega)
  obtain ⟨edgeColor,assign,legal⟩ := realize_edges A real cs cover unique paint proper
  refine ⟨paint,edgeColor,⟨assign,legal⟩,fun a => ?_,fun a => ?_⟩
  · obtain ⟨i,⟨iF,pa⟩,uniq⟩ := exact₁ a
    exact ⟨i,⟨(hfirst i).mp iF,pa⟩,fun j hj => uniq j ⟨(hfirst j).mpr hj.1,hj.2⟩⟩
  · obtain ⟨i,⟨iF,pa⟩,uniq⟩ := exact₂ a
    exact ⟨i,⟨(hsecond i).mp iF,pa⟩,fun j hj => uniq j ⟨(hsecond j).mpr hj.1,hj.2⟩⟩

end SelectedColors

end Overfull.V64
