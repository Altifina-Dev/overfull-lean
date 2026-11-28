import Overfull.FiveOriginalShores
import Overfull.FiveCrossingGraph

/-! The four component cuts are literal lifts of original-vertex shores.
The cut of the fifth component is the cut of the complementary lift. -/

namespace Overfull.BoundaryCrossing

open Finset SimpleGraph FiveCorners ContractCircuit BoundaryApplication
open scoped Classical

variable {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (component : L→L) (base : LabelVertices G d→L)

private theorem tag_ne (i : Fin 4) : partLabel (by decide) i≠4 := by
  intro eq
  have h := congrArg (fun j : L=>j.val) eq
  change i.val=4 at h
  omega

theorem core_lift (inject : Function.Injective component)
    (leaves : ∀ l,base (.inr l)=component 4) (i : Fin 4) :
    portion base (atLabel (component (partLabel (by decide) i)))=
      originalLift (originalShore G component base i) := by
  classical
  ext x
  cases x with
  | inl x => simp [portion,atLabel,originalLift,originalShore]
  | inr l => simp [portion,atLabel,originalLift,leaves,inject.eq_iff,Ne.symm (tag_ne i)]

theorem fifth_lift (perm : Function.Bijective component)
    (leaves : ∀ l,base (.inr l)=component 4) :
    (portion base (atLabel (component 4)))ᶜ=
      originalLift (univ.biUnion (originalShore G component base)) := by
  classical
  ext x
  cases x with
  | inr l => simp [portion,atLabel,originalLift,leaves]
  | inl x =>
    have chart (w : L) : w≠component 4 ↔ ∃ i : Fin 4,w=component (partLabel (by decide) i) := by
      obtain ⟨a,rfl⟩ := perm.2 w
      constructor
      · intro ne
        have bound : a.val<4 := by
          by_contra! big
          exact ne (congrArg component (Fin.ext (by change a.val=4; omega)))
        exact ⟨⟨a.val,bound⟩,congrArg component (Fin.ext rfl)⟩
      · rintro ⟨i,eq⟩ same
        exact tag_ne i (perm.1 (eq.symm.trans same))
    simpa [portion,atLabel,originalLift,originalShore] using chart (base (.inl x))

theorem singleton_slack {part : Fin n→Option (Fin 4)}
    (perm : Function.Bijective component) (leaves : ∀ l,base (.inr l)=component 4)
    (h : FiveShoreSlack G d part)
    (whole : ∀ i,WholeParts part (originalShore G component base i))
    (dis : ∀ i j,i≠j → Disjoint (originalShore G component base i) (originalShore G component base j))
    (sizes : ∀ i,12<(originalShore G component base i).card ∧ Even (originalShore G component base i).card)
    (proper : univ.biUnion (originalShore G component base)≠univ)
    (M : L→Finset (LabelVertices G d)) (small : ∀ i,(M i).card≤3)
    (here : ∀ i,∀ x∈M i,base x=i) :
    ∃ q,let B := graphCutEdges (boundaryGraph G d part) (portion base (atLabel q))
      0<(B.card:ℤ)-2*∑ x∈M q,((B.filter fun e=>x∈e).card:ℤ) := by
  classical
  let S := originalShore G component base
  let X := univ.biUnion S
  let B := boundaryGraph G d part
  rcases h S whole dis sizes proper with ⟨i,good⟩|good
  · let q := component (partLabel (by decide) i)
    let Y := univ.filter fun v : Fin n=>(Sum.inl v : LabelVertices G d)∈M q
    have image : Y.map Function.Embedding.inl=M q := by
      ext v
      cases v with
      | inl x => simp [Y]
      | inr l =>
        have nope : Sum.inr l∉M q := by
          intro hl
          exact tag_ne i (perm.1 ((here q (.inr l) hl).symm.trans (leaves l)))
        simp [nope]
    have sub : Y⊆S i := fun v hv=>mem_filter.mpr ⟨mem_univ _,here q (.inl v) ((mem_filter.mp hv).2)⟩
    have few : Y.card≤3 := by simpa [←image] using small q
    refine ⟨q,?_⟩
    dsimp only
    rw [core_lift G component base perm.1 leaves i,←image,sum_map]
    exact good Y sub few
  · let q := component 4
    let Y := univ.filter fun v : Fin n=>(Sum.inl v : LabelVertices G d)∈M q
    let Z := univ.filter fun l : (Σ v,Fin (d-G.degree v))=>(Sum.inr l : LabelVertices G d)∈M q
    have split : Y.disjSum Z=M q := by ext x; cases x <;> simp [Y,Z]
    have few : Y.card+Z.card≤3 := by simpa [←split] using small q
    have outside : Disjoint Y X := by
      apply Finset.disjoint_left.mpr
      intro x hy hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      have a := here q (.inl x) (mem_filter.mp hy).2
      exact tag_ne i (perm.1 ((mem_filter.mp hi).2.symm.trans a))
    have hs := good Y outside Z few
    have cut : graphCutEdges B (portion base (atLabel q))=graphCutEdges B (originalLift X) := by
      rw [←fifth_lift G component base perm leaves,cut_compl]
    refine ⟨q,?_⟩
    dsimp only
    change 0<((graphCutEdges B _).card:ℤ)-2*_
    rw [cut,←split,sum_disjSum]
    dsimp only [B,X] at *
    omega

end Overfull.BoundaryCrossing
