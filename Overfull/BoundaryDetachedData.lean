import Overfull.BoundaryLargePlan
import Overfull.BoundaryDetachParity
import Overfull.FiveAssignedTargets

/-! The detached graph has the same exceptional set, smaller ordinary
degrees, the same whole-part cuts and the same original parity data. -/

namespace Overfull.BoundaryDetach

open Finset SimpleGraph BoundaryStars BoundaryCrossing PaletteBounds
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj]
    {d : ℕ} (part : V → Option (Fin 5)) {α : ℝ}

omit [DecidableEq V] in
private theorem exception_unique :
    let D := largePlan J d part α
    ∀ x : D.Vertex, part (D.parent x)=none → x=.inl (D.parent x) := by
  intro D x h
  cases x with
  | inl u => rfl
  | inr e =>
    obtain ⟨i,tag,_⟩ := (largePlan_roles J d part α e).2
    have eq : (none : Option (Fin 5))=some i := h.symm.trans tag
    cases eq

theorem original_pulled (i : Fin 5) :
    let D := largePlan J d part α
    originalPart (part ∘ D.parent) i=D.pull (originalPart part i) := by
  intro D
  ext v
  simp only [originalPart,Plan.pull,mem_filter,mem_univ,true_and,Function.comp_apply]

/-- The actual assigned label of a private copy agrees with its original
parent. Thus every assigned cut, including the exceptional donor shore,
is the literal pullback of the corresponding original shore. -/
theorem assigned_pull {L : Type*} (component : Fin 5→L) :
    let D := largePlan J d part α
    ∀ (lab : D.Vertex→L), (∀ x i,part (D.parent x)=some i → lab x=component i) →
      (∀ x,lab x=lab (.inl (D.parent x))) ∧
      ∀ s : L→Bool,portion lab s=D.pull (portion (fun v => lab (.inl v)) s) := by
  intro D lab fixed
  have value (x : D.Vertex) : lab x=lab (.inl (D.parent x)) := by
    cases tag : part (D.parent x) with
    | none => exact congrArg lab (exception_unique part x tag)
    | some i => exact (fixed x i tag).trans (fixed (.inl (D.parent x)) i tag).symm
  refine ⟨value,fun s => ?_⟩
  ext x
  simp only [portion,Plan.pull,mem_filter,mem_univ,true_and]
  rw [value x]

theorem largePlan_degrees (U : Finset V) (ex : ∀ v,part v=none ↔ v∈U)
    (full : ∀ v∈U,J.degree v=d) (low : ∀ v∉U,(J.degree v:ℝ)≤α*d) :
    let D := largePlan J d part α
    let U' : Finset D.Vertex := U.map Function.Embedding.inl
    (∀ x,part (D.parent x)=none ↔ x∈U') ∧
    (∀ x∈U',(D.graph univ).degree x=d) ∧
    ∀ x∉U',((D.graph univ).degree x:ℝ)≤α*d := by
  intro D U'
  have newEx (x : D.Vertex) : part (D.parent x)=none ↔ x∈U' := by
    constructor
    · intro h
      exact mem_map.mpr ⟨D.parent x,(ex _).mp h,(exception_unique part x h).symm⟩
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_map.mp h
      exact (ex _).mpr hv
  refine ⟨newEx,?_,?_⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    have untouched (e : D.edges) (_ : e∈(univ:Finset D.edges)) : D.tip e≠v := by
      rintro eq
      obtain ⟨i,tag,_⟩ := (largePlan_roles J d part α e).2
      have diff : (none : Option (Fin 5))=some i := ((ex _).mpr hv).symm.trans (eq ▸ tag)
      cases diff
    exact (D.exceptional_degree univ v untouched).trans (full v hv)
  · intro x outside
    have orig : D.parent x∉U := fun h => outside ((newEx x).mp ((ex _).mpr h))
    exact (by exact_mod_cast D.degree_le univ x : ((D.graph univ).degree x:ℝ) ≤ J.degree (D.parent x)).trans (low _ orig)

theorem largePlan_cuts (p : Fin 5→ℕ)
    (base : ∀ (T : Finset V) (I : Finset (Fin 5)), (∀ v∈T,part v=none) →
      let B := graphCutEdges J (unionParts part T I)
      ((T.card+∑ i∈I,p i)%2=1 → d≤B.card) ∧
      ((T.card+∑ i∈I,p i)%2=0 → ∀ v,2*(B.filter (fun e=>v∈e)).card≤B.card)) :
    let D := largePlan J d part α
    ∀ (T : Finset D.Vertex) (I : Finset (Fin 5)), (∀ v∈T,part (D.parent v)=none) →
      let B := graphCutEdges (D.graph univ) (unionParts (part ∘ D.parent) T I)
      ((T.card+∑ i∈I,p i)%2=1 → d≤B.card) ∧
      ((T.card+∑ i∈I,p i)%2=0 → ∀ v,2*(B.filter (fun e=>v∈e)).card≤B.card) := by
  classical
  intro D T I exceptional B
  let A := T.image D.parent
  let S := unionParts part A I
  have proj (x : D.Vertex) : D.parent x∈A ↔ x∈T := by
    constructor
    · intro m
      obtain ⟨y,hy,eq⟩ := mem_image.mp m
      have ex := exceptional y hy
      have xe := exception_unique part x (eq ▸ ex)
      have ye := exception_unique part y ex
      have xy : x=y := xe.trans ((congrArg Sum.inl eq.symm).trans ye.symm)
      exact xy ▸ hy
    · exact mem_image_of_mem _
  have cardEq : A.card=T.card := card_image_of_injOn (fun x hx y hy eq =>
    (exception_unique part x (exceptional x hx)).trans
      ((congrArg Sum.inl eq).trans (exception_unique part y (exceptional y hy)).symm))
  have shore : unionParts (part ∘ D.parent) T I=D.pull S := by
    ext x
    simp only [unionParts,S,Plan.pull,mem_filter,mem_union,mem_univ,true_and,Function.comp_apply,proj x]
  have total : B.card=(graphCutEdges J S).card := by
    change (graphCutEdges (D.graph univ) _).card=_
    rw [shore,D.cut_card]
  have marked (v : D.Vertex) : (B.filter (fun e=>v∈e)).card ≤ ((graphCutEdges J S).filter fun e => D.parent v∈e).card := by
    change ((graphCutEdges (D.graph univ) _).filter _).card≤_
    rw [shore]
    exact D.cut_incidence univ S v
  have before := base A I (fun x hx => by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact exceptional y hy)
  rw [cardEq] at before
  exact ⟨fun odd => (before.1 odd).trans_eq total.symm,fun even v =>
    (Nat.mul_le_mul_left 2 (marked v)).trans ((before.2 even (D.parent v)).trans_eq total.symm)⟩

end Overfull.BoundaryDetach
