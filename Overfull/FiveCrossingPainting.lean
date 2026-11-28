import Overfull.FiveCompleteInventory
import Overfull.FivePaintInventory
import Overfull.FivePortBudget
import Overfull.FiveRealizeTargets
import Overfull.FiveOneDefect
import Overfull.FiveEmptyDonor

/-! Native whole-class correction of all crossings. The only
host-specific input is the actual donor in a zero-target exception. -/

namespace Overfull.BoundaryCrossing

open Finset SimpleGraph ContractCircuit ColorCircuits FiveActual FiveCorners BoundaryRecords KempeSelection
open scoped Classical
open private edge_unique from Overfull.KempeSelection

variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] (J : SimpleGraph V) [DecidableRel J.Adj]
  (old : V→Option B) (component : B→L) (lab : V→L) (p : B→ℕ) {d : ℕ}

omit [DecidableEq V] in
private theorem degree_from_coloring (f : J.lineGraph.Coloring (Fin d)) (v : V) : J.degree v≤d := by
  classical
  let S := J.incidenceFinset v
  let lift (e : S) : J.edgeSet := ⟨e.val,(mem_incidenceFinset.mp e.property).1⟩
  let tag (e : S) := f (lift e)
  have inj : Function.Injective tag := by
    intro e a eq
    have same := edge_unique f (v:=v) (e:=lift e) (e':=lift a)
      (mem_incidenceFinset.mp e.property).2 (mem_incidenceFinset.mp a.property).2 eq
    exact Subtype.ext (congrArg (fun u : J.edgeSet=>u.val) same)
  simpa [S] using Fintype.card_le_of_injective tag inj

theorem paint_crossings (f : J.lineGraph.Coloring (Fin d)) (R bad : Finset (Fin d)) (few : bad.card≤2)
    (dis : Disjoint R bad) (pos : 0<d) {α : ℝ} (alpha : 0≤α)
    (num : ∀ q b : ℕ,R.card≤3*q → (b:ℝ)≤max ((R.card:ℝ)/100) (10001*α*d)+500000+41*α*d+1000 →20*b+31<q)
    (cap : ∀ v,((crossingColors f lab R v).card:ℝ)≤max ((R.card:ℝ)/100) (10001*α*d)+500000)
    (degreeParity : ∀ s,(graphCutEdges J (portion lab s)).card%2=(d*target old component lab p s)%2)
    (cuts : ∀ s,let C := graphCutEdges J (portion lab s)
      ((target old component lab p s)%2=1 → d≤C.card) ∧
      ((target old component lab p s)%2=0 → ∀ v,2*(C.filter (fun e=>v∈e)).card≤C.card))
    (good : ∀ c,c∉bad → ∀ s,(RepairClasses.cut (system J lab) (selected J lab f {c}).val s).card%2=
      (target old component lab p s)%2)
    (zero : (∀ s,target old component lab p s%2=0) → ∀ {I : Type} [Fintype I]
      {F : Finset (graph J lab).edgeSet} (_ex : Exceptional (system J lab) F) (cs : I→Circuit (system J lab)),
      (∀ e : (graph J lab).edgeSet,e∈F ∨ ∃ i,e∈(cs i).edges) →
      (∀ i j e,e∈(cs i).edges → e∈(cs j).edges → i=j) →
      (∀ i,Disjoint F.val (cs i).edges) →
      ∃ i,HasDecomposition (system J lab) (F.val+(cs i).edges)) :
    ∃ (Q : Finset (Fin d)) (s : ℕ) (g : (graph J lab).lineGraph.Coloring (Fin d)),
      R.card≤3*s ∧ s≤Q.card ∧ (Q\R).card≤33 ∧
      (∀ e,g e∈Q ↔ f (original J lab e)∈Q) ∧
      ∀ c s,((portion lab s).filter (fun v=>hit g v c)).card%2=target old component lab p s%2 := by
  classical
  let A := system J lab
  let t := target old component lab p
  let tag (e : (graph J lab).edgeSet) := f (original J lab e)
  let row (c : Fin d) := selected J lab f {c}
  have tagged (K : Finset (Fin d)) : (univ.filter fun e=>tag e∈K)=selected J lab f K := by
    ext e
    rw [mem_filter,selected_iff]
    simp [tag]
  have raw (c : Fin d) : BoundaryAugment.realClass univ tag c=row c := by
    ext e
    simp [BoundaryAugment.realClass,row,selected_iff,tag]
  have matching (c : Fin d) : Matching A (row c) := class_matching J lab f c
  by_cases one : bad.card≤1
  · obtain all := at_most_one_bad J lab f bad one t degreeParity good
    let g := restrict J lab f
    refine ⟨R,R.card,g,by omega,le_rfl,by simp,fun _=>Iff.rfl,?_⟩
    intro c s
    rw [colored_portion]
    have same : PaletteBounds.colorClass g c=row c := by
      ext e
      change e∈univ.filter (fun e=>g e=c) ↔ _
      rw [mem_filter]
      simp [g,row,selected_iff,restrict_value]
    rw [same]
    exact all c s
  obtain ⟨a,b,ab,eqBad⟩ := card_eq_two.mp (by omega : bad.card=2)
  have aR : a∉R := fun h=>Finset.disjoint_left.mp dis h (by simp [eqBad])
  have bR : b∉R := fun h=>Finset.disjoint_left.mp dis h (by simp [eqBad])
  have number := odd_label_count old component lab p J d pos (fun s=>(cuts s).1)
  obtain ⟨r,pair,keep,sub,pool,recorded⟩ := BoundaryAugment.prepare old component lab p A row R
    (fun c _=>matching c) (fun _ _ e _=>loopless J lab e) (fun c hc=>good c (Finset.disjoint_left.mp dis hc)) number
  let pin (u : BoundaryAugment.Kind r) (b : Bool) := (pair (u,b)).val
  have different (u : BoundaryAugment.Kind r) : pin u false≠pin u true := by
    intro eq
    have h := congrArg Prod.snd (pair.injective (Subtype.ext eq))
    cases h
  have pairTargets (s : L→Bool) : (BoundaryAugment.splitTypes pin s).card%2=t s%2 :=
    pairs_target old component lab p pair s
  obtain ⟨allEven,allValid⟩ := augmented_valid J lab pin d t pairTargets (degree_from_coloring J f)
    degreeParity (fun s=>(cuts s).1) (fun s=>(cuts s).2)
  have smallKeep : (keep\R).card≤33 := by simp [sdiff_eq_empty_iff_subset.mpr sub]
  obtain ⟨dk,enough,degree⟩ := auxiliary_budget J lab f pin R keep smallKeep keep.card alpha pool cap num
  have zero' (empty : IsEmpty (BoundaryAugment.Kind r)) (F) (ex : Exceptional (BoundaryAugment.system A pin d) F)
      (cs : List (Circuit (BoundaryAugment.system A pin d)))
      (eq : FiveInventory.bag (BoundaryAugment.system A pin d) cs+F.val=(BoundaryAugment.inventory (T:=BoundaryAugment.Kind r)
        (d:=d) (univ : Finset (graph J lab).edgeSet)).val) :
      ∃ D∈cs,HasDecomposition (BoundaryAugment.system A pin d) (F.val+D.edges) := by
    let _ : IsEmpty (BoundaryAugment.Kind r) := empty
    have targets (s) : t s%2=0 := (pairTargets s).symm.trans (by simp [BoundaryAugment.splitTypes])
    obtain ⟨cover,unique,sep⟩ := FiveInventory.all_owners _ cs _ F eq
    obtain ⟨i,works⟩ := empty_donor J lab pin d (zero targets) ex cs.get
      (fun e=>cover e (by rcases e with e|⟨t,_⟩; simp [BoundaryAugment.inventory];exact isEmptyElim t)) unique sep
    exact ⟨cs.get i,List.get_mem cs i,works⟩
  obtain ⟨Q,lost,cs,aQ,bQ,keepQ,added,missing,all,intact⟩ := BoundaryAugment.complete_inventory A pin tag R keep sub
    a b ab aR bR (fun c=>by rw [raw]; exact matching c) (loopless J lab) different
    (fun c ca cb s=>by rw [raw];exact (good c (by simp [eqBad,ca,cb]) s).trans (pairTargets s).symm)
    allEven allValid (fun c hc=>by rw [raw]; exact recorded c hc) dk (fun p=>by rw [tagged]; exact degree p)
    enough (fun e {_}=>zero' e _)
  obtain ⟨dg,room,dgBound⟩ := auxiliary_budget J lab f pin R Q added keep.card alpha pool cap num
  have coloring := BoundaryAugment.paint_inventory A r pin tag Q keep lost keepQ missing cs all intact dg
    (fun p=>by rw [tagged]; exact dgBound p) room
  dsimp only at coloring
  rw [tagged] at coloring
  obtain ⟨paint,color,works,mark⟩ := coloring
  obtain ⟨unique,cover,_,ordinary,_⟩ := BoundaryAugment.final_owners A pin univ tag Q cs all
  obtain ⟨g,keepEdge,_,correct⟩ := realize_targets J lab f Q pin t pairTargets
    (fun c cn=>good c (by rw [eqBad];simp only [mem_insert,mem_singleton];rintro (rfl|rfl);exact cn aQ;exact cn bQ))
    cs.get paint color works (fun e he=>((cover e).mp ⟨mem_univ _,(selected_iff J lab f Q e).mp he⟩).exists)
    unique (fun i e hi=>(selected_iff J lab f Q e).mpr (ordinary i e hi).2) mark
  exact ⟨Q,keep.card,g,pool,card_le_card keepQ,added,keepEdge,correct⟩

end Overfull.BoundaryCrossing
