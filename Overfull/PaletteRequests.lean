import Overfull.PaletteFinish
import Overfull.PaletteResidual

/-! Interpret resource counts after deletion on the original vertex set. -/
namespace Overfull.PaletteRequests
open Finset SimpleGraph PalettePacking PaletteBalance PaletteFinish PaletteResidual PhysicalPieces SwitchAssembly
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
 (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def old (H : SimpleGraph V) : Finset G.edgeSet := univ.filter fun e => e.val∈H.edgeSet
noncomputable def entries (P : V → Finset C) := (univ : Finset (V×C)).filter fun p => p.2∈P p.1

theorem star_size (H : SimpleGraph V) [DecidableRel H.Adj] (sub : H≤G) (v : V) :
    ((old G H).filter fun e => v∈e.val).card=H.degree v := by
  have eq : (((old G H).filter fun e => v∈e.val).image Subtype.val)=H.incidenceFinset v := by
    ext e
    simp only [old,mem_image,mem_filter,mem_univ,true_and,mem_incidenceFinset]
    change _ ↔ e∈H.edgeSet ∧ v∈e
    constructor
    · rintro ⟨a,⟨ha,hv⟩,rfl⟩
      exact ⟨ha,hv⟩
    · rintro ⟨ha,hv⟩
      exact ⟨⟨e,edgeSet_mono sub ha⟩,⟨ha,hv⟩,rfl⟩
  rw [←card_image_of_injective _ Subtype.val_injective,eq,H.card_incidenceFinset_eq_degree]

theorem entry_row (P : V → Finset C) (v : V) :
    ((entries P).filter fun p => p.1=v).card=(P v).card := by
  let f (c : C) := (v,c)
  have eq : (entries P).filter (fun p => p.1=v)=(P v).image f := by
    ext ⟨w,c⟩
    by_cases h : w=v
    · subst w; simp [entries,f]
    · simp [entries,f,h,Ne.symm h]
  rw [eq,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]

theorem entry_col (P : V → Finset C) (c : C) (A : Finset V) :
    ((entries P).filter fun p => p.1∈A ∧ p.2=c).card=(A.filter fun v => c∈P v).card := by
  let f (v : V) := (v,c)
  have eq : (entries P).filter (fun p => p.1∈A ∧ p.2=c)=(A.filter fun v => c∈P v).image f := by
    ext ⟨v,d⟩
    by_cases h : c=d
    · subst d; simp [entries,f,and_comm]
    · simp [entries,f,h,Ne.symm h]
  rw [eq,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]

theorem row_condition (H : SimpleGraph V) [DecidableRel H.Adj] (P : V → Finset C) (sub : H≤G) :
    (∀ v, ((old G H).filter fun e => v∈e.val).card=((entries P).filter fun z => z.1=v).card) ↔
    ∀ v, (P v).card=H.degree v := by
  simp only [star_size G H sub,entry_row]
  exact ⟨fun h v => (h v).symm,fun h v => (h v).symm⟩

theorem ordinary (H : SimpleGraph V) [DecidableRel H.Adj] (P : V → Finset C) (sub : H≤G) :
    Balanced G none ((old G H).disjSum (entries P)) ↔ (∀ v, (P v).card=H.degree v) ∧
      ∀ c, Even ((univ.filter fun v => c∈P v).card) := by
  rw [ordinary_iff,row_condition G H P sub]
  simp only [←entry_col P _ univ,mem_univ,true_and]

theorem bipartite (H : SimpleGraph V) [DecidableRel H.Adj] (P : V → Finset C) (sub : H≤G) (A : Finset V) :
    Balanced G (some A) ((old G H).disjSum (entries P)) ↔ (∀ v, (P v).card=H.degree v) ∧
      ∀ c, (A.filter fun v => c∈P v).card=(Aᶜ.filter fun v => c∈P v).card := by
  rw [bipartite_iff,row_condition G H P sub]
  simp only [←entry_col P _ A,←entry_col P _ Aᶜ,mem_compl]

theorem residual_resources (P : V → Finset C) (F : Finset (Sym2 (V ⊕ C))) :
    resources G ((host G P).edgeFinset \ F) =
      (old G (remainder G F)).disjSum (entries (remainingPalette P F)) := by
  ext x
  rcases x with e|⟨v,c⟩
  · obtain ⟨⟨a,b⟩,eq⟩ := Sym2.mk_surjective e.val
    change s(a,b)=e.val at eq
    have adj : G.Adj a b := G.mem_edgeSet.mp (by rw [eq]; exact e.property)
    simp only [resources,mem_filter,mem_univ,true_and,mem_sdiff,SimpleGraph.mem_edgeFinset,
      physical,Finset.inl_mem_disjSum,old]
    rw [←eq]
    change ((host G P).Adj (.inl a) (.inl b) ∧ s(.inl a,.inl b)∉F) ↔ (remainder G F).Adj a b
    simp [remainder,missingGraph,restricted,host,hostAdj,adj]
  · simp [resources,entries,remainingPalette,physical]
    intro _
    rfl

end Overfull.PaletteRequests
