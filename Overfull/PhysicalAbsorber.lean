import Overfull.PhysicalPieceCover
import Overfull.OrdinaryLift

/-! The fixed physical absorber for all balanced lifts. The walk hypothesis
is required only between distinct vertices on the designated shores. -/
namespace Overfull.PhysicalAbsorber
open Finset SimpleGraph
open Overfull.Cube Overfull.FormalCirculation Overfull.FormalCirculation.Endpoints
open PhysicalPieces CirculationPieces SwitchAssembly
open scoped Classical

def supportSize (l : ℕ) := 5*(2*l+2)+6
def trailDegree (initial formalDegree trailLoad : ℕ) := initial+6*(2*formalDegree+trailLoad)
def fixedCharges (formalDegree trailLoad : ℕ) := 4*(2*formalDegree+trailLoad)
def finalDegree (l initial formalDegree trailLoad switchLoad : ℕ) :=
  trailDegree initial formalDegree trailLoad+supportSize l*(fixedCharges formalDegree trailLoad+switchLoad)
def busy (l vertices formalDegree switchLoad : ℕ) := supportSize l*(4*(vertices*formalDegree))/switchLoad
def walkLoss (l m occupied missing busyVertices : ℕ) :=
  (2*l)*(busyVertices+2*(missing+occupied)+10+5*(2*l+2))*m^(2*l-1)+
    (2*l+1)*occupied*m^(2*l-1)+(2*l)*(2*l+1)*m^(2*l-1)

variable {E U V C : Type} [Fintype E] [Fintype U] [Fintype V] [Fintype C]
  [DecidableEq V] [DecidableEq C] {k r : ℕ}
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Finset C)
  (tail head : E → U) (g : U → Point k) (c : E → Fin r) (oldMark : U → Mark V C)
  (newColor : Point k ⊕ Label r → C) {M W : ℝ} (ex : Extension tail head g c W M)

def projects (Y : Set (Resource G C)) : Prop :=
  let edge (e : E) := s((oldMark (tail e)).physical,(oldMark (head e)).physical)
  ∃ Q : Finset E, Balanced tail head Q ∧ Set.InjOn edge (Q : Set E) ∧ edge '' (Q : Set E)=physical G '' Y

private theorem edge_in_box {Z : Type*} [DecidableEq Z] {s : Finset Z} (e : Sym2 Z)
    (h : ∀ z∈e, z∈s) : e∈clique s := by
  induction e using Sym2.inductionOn with
  | _ u v => exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨h u (Sym2.mem_mk_left _ _),h v (Sym2.mem_mk_right _ _)⟩,rfl⟩

include ex in
/-- One fixed set of allowed physical resources absorbs every remainder with
a balanced lift. Its occupied host edges and all forbidden-neighbor degrees
are controlled in the same construction. -/
theorem universal (valid : ∀ e, Step G P (oldMark (tail e)) (oldMark (head e)))
    (A B : Finset V) (D : Finset C) (oldInj : Function.Injective oldMark) (newInj : Function.Injective newColor)
    (oldAvailable : ∀ u, available A B D (oldMark u)) (newAvailable : ∀ n, newColor n∈D)
    {gain missing gap d d₀ q t l m : ℕ} (F : Finset (Sym2 (V ⊕ C))) (X : Set (Resource G C))
    (initial : ∀ z, (HostTrails.forbiddenNeighbors F z).card≤d₀) (old : ∀ x∈X, physical G x∈F)
    (den : HostTrails.Density (host G P) (A.image Sum.inl) (B.image Sum.inl) (D.image Sum.inr) gain gap)
    (cap : M≤d) (hq : 0<q) (ht : 0<t) (hl : 1≤l)
    (rowMiss : ∀ v, (P v)ᶜ.card≤missing) (colMiss : ∀ a, (univ.filter (fun v => a∉P v)).card≤missing)
    (maxdeg : ∀ v, G.degree v≤m)
    (space : 4*(Fintype.card (Vertex U k r)*d)/q+72+6+2*trailDegree d₀ d q<gain)
    (colors : busy l (Fintype.card (Vertex U k r)) d t+5+10*(missing+finalDegree l d₀ d q t)<Fintype.card C)
    (walks : ∀ a∈A, ∀ b∈B, a≠b →
      walkLoss l m (finalDegree l d₀ d q t) missing (busy l (Fintype.card (Vertex U k r)) d t) <
        (G.finsetWalkLength (2*l+1) a b).card) :
    ∃ R : Set (Resource G C), ∃ occupiedEdges : Finset (Sym2 (V ⊕ C)),
      Disjoint R X ∧ (∀ x∈R, physical G x∈occupiedEdges) ∧
      (∀ z, (HostTrails.forbiddenNeighbors occupiedEdges z).card≤finalDegree l d₀ d q t) ∧
      Decomposable (triangleSupport G) (allowedTriangle G (fun v => P v)) R ∧
      ∀ Y⊆X, projects G tail head oldMark Y →
        Decomposable (triangleSupport G) (allowedTriangle G (fun v => P v)) (R∪Y) := by
  let rr (a : Copy tail head g c) := (row tail head g c oldMark newColor ex a).kind
  obtain ⟨ys,f,layout,degree,small,foot,sides⟩ := realize_sided G P tail head g c oldMark newColor ex valid
    A B D oldInj newInj oldAvailable newAvailable den initial cap hq space
  let H := F ∪ HostTrails.usedEdges rr ys univ
  let fp (j : Part tail head g c) := (f j).paired G
  have need := part_card tail head g c ex d cap
  have busyBound : supportSize l*(univ : Finset (Part tail head g c)).card/t ≤
      busy l (Fintype.card (Vertex U k r)) d t := by
    rw [card_univ]
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ need)
  have sz (j) : (fp j).pairs≤5 := small j
  have jobs (j) : (fp j).pairs*(2*l+2)+(fp j).pairs+1≤supportSize l := by
    unfold supportSize
    have := sz j
    have prod := Nat.mul_le_mul_right (2*l+2) (sz j)
    omega
  have charges := prescribed_degree G P tail head g c ex oldMark newColor A B D oldInj newInj d cap layout f foot
  have cols (j) : supportSize l*(univ : Finset (Part tail head g c)).card/t+
      (fp j).pairs+((fp j).pairs*2)*(missing+(trailDegree d₀ d q+supportSize l*(fixedCharges d q+t)))<Fintype.card C := by
    apply lt_of_le_of_lt _ colors
    have pairs := sz j
    change _≤_+5+(5*2)*(missing+(trailDegree d₀ d q+supportSize l*(fixedCharges d q+t)))
    gcongr
  have walks' (j) (i : Fin (fp j).pairs) :
      (2*l)*(supportSize l*(univ : Finset (Part tail head g c)).card/t+
        2*(missing+(trailDegree d₀ d q+supportSize l*(fixedCharges d q+t)))+(fp j).pairs*2+(fp j).pairs*(2*l+2))*m^(2*l-1)+
      (2*l+1)*(trailDegree d₀ d q+supportSize l*(fixedCharges d q+t))*m^(2*l-1)+(2*l)*(2*l+1)*m^(2*l-1) <
      (G.finsetWalkLength (2*l+1) ((fp j).ends (i,false)) ((fp j).ends (i,true))).card := by
    have left : (fp j).ends (i,false)∈A := (sides j i).1
    have right : (fp j).ends (i,true)∈B := (sides j ((f j).next.symm i)).2
    have ne : (fp j).ends (i,false) ≠ (fp j).ends (i,true) := by
      intro eq
      exact Bool.false_ne_true (congrArg Prod.snd ((fp j).ends.injective eq))
    apply lt_of_le_of_lt _ (walks _ left _ right ne)
    unfold walkLoss finalDegree
    have pairs := sz j
    have ten : (fp j).pairs*2≤10 := by omega
    gcongr
  obtain ⟨S,L,packed,occupied⟩ := pack G P univ fp H t (supportSize l) (fixedCharges d q) l m
    missing (trailDegree d₀ d q) ht hl maxdeg degree rowMiss colMiss (fun j _ => jobs j)
    charges (fun j _ => cols j) (fun j _ => walks' j)
  let aux : Set (Resource G C) := {e | physical G e∈HostTrails.usedEdges rr ys univ}
  let R := (⋃ j,L j) ∪ aux
  have image := auxiliary_image G P tail head g c ex oldMark newColor A B D layout
  have all := absorb_lifts G P (host G P) layout (fun e => s((oldMark (tail e)).physical,(oldMark (head e)).physical))
    (parts tail head g c) f foot X aux old image (projects G tail head oldMark)
    (fun Y _ h => by
      obtain ⟨Q,bal,inj,proj⟩ := h
      obtain ⟨chosen,cov⟩ := query tail head g c ex Q bal
      exact ⟨Q,chosen,inj,proj,cov⟩) packed
  have off : projects G tail head oldMark ∅ := by
    exact ⟨∅,fun _ => by simp,by simp,by simp⟩
  refine ⟨R,SwitchAssembly.occupied H univ S,Set.disjoint_left.mpr ?_,?_,occupied,?_,all⟩
  · intro x hx hX
    rcases hx with lifted | he
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp lifted
      exact (packed.localSwitch j (mem_univ _)).avoids x hj (mem_union_left _ (old x hX))
    · obtain ⟨i,hi,h⟩ := mem_biUnion.mp he
      exact layout.initial i hi (physical G x) (List.mem_toFinset.mp h) (old x hX)
  · intro x hx
    rcases hx with lifted | h
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp lifted
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,edge_in_box (physical G x)
        ((packed.localSwitch j (mem_univ _)).located x hj)⟩)
    · exact mem_union_left _ (mem_union_right _ h)
  · simpa only [Set.union_empty] using all ∅ (Set.empty_subset _) off

end Overfull.PhysicalAbsorber

namespace Overfull.OrdinaryAbsorberInput
open Finset SimpleGraph PhysicalPieces SwitchAssembly
open scoped Classical

variable {V C : Type} (G : SimpleGraph V) (P : V → Finset C)

def mark : OrdinaryLift.Vertex V C ≃ Mark V C where
  toFun := Sum.elim Mark.a (Sum.elim Mark.b Mark.c)
  invFun
    | .a v => .inl v
    | .b v => .inr (.inl v)
    | .c c => .inr (.inr c)
  left_inv := by rintro (u|v|c) <;> rfl
  right_inv := by rintro (u|v|c) <;> rfl

private theorem ordered (e : G.edgeSet) : s(OrdinaryLift.endpoint G e false,OrdinaryLift.endpoint G e true)=e.val :=
  e.val.out_eq

private theorem edge_order (e : G.edgeSet) (b : Bool) :
    s(OrdinaryLift.endpoint G e b,OrdinaryLift.endpoint G e (!b))=e.val := by
  cases b
  · exact ordered G e
  · exact Sym2.eq_swap.trans (ordered G e)

/-- Every old directed alternative has precisely the source physical edge,
including the two alternative directions of a color incidence. -/
theorem project_edge (e : OrdinaryLift.Alternative (C:=C) G) :
    s((mark (OrdinaryLift.tail G e)).physical,(mark (OrdinaryLift.head G e)).physical)=physical G e.1 := by
  rcases e with ⟨e | ⟨v,c⟩,b⟩
  · exact congrArg (Sym2.map Sum.inl) (edge_order G e b)
  · cases b
    · exact Sym2.eq_swap
    · rfl

variable [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [DecidableRel G.Adj]
    (O : Finset G.edgeSet) (F : Finset (V × C))

abbrev Arc := (OrdinaryLift.alternatives G O F : Type)
noncomputable def tail (a : Arc G O F) := OrdinaryLift.tail G a.val
noncomputable def head (a : Arc G O F) := OrdinaryLift.head G a.val

omit [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [DecidableRel G.Adj] in
theorem valid (allowed : ∀ z∈F, z.2∈P z.1) (a : Arc G O F) : Step G P (mark (tail G O F a)) (mark (head G O F a)) := by
  rcases a with ⟨⟨e | ⟨v,c⟩,b⟩,ha⟩
  · exact G.mem_edgeSet.mp ((edge_order G e b).symm ▸ e.property)
  · have hv := allowed (v,c) (inr_mem_disjSum.mp (mem_product.mp ha).1)
    cases b <;> exact hv

omit [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [DecidableRel G.Adj] in
theorem loopless (a : Arc G O F) : tail G O F a≠head G O F a := by
  rcases a with ⟨⟨e | ⟨v,c⟩,b⟩,ha⟩
  · exact Sum.inl_ne_inr
  · cases b
    · exact Sum.inr_ne_inl
    · exact fun eq => Sum.inl_ne_inr (Sum.inr.inj eq)

private theorem restrict_lift {T X : Type*} [DecidableEq T] (base Q : Finset T) (sub : Q⊆base)
    (f g : T → X) (bal : FormalCirculation.Balanced f g Q) :
    ∃ S : Finset base, S.image Subtype.val=Q ∧
      FormalCirculation.Balanced (fun z : base => f z.val) (fun z : base => g z.val) S := by
  let S := base.attach.filter (fun z => z.val∈Q)
  have rep {z : base} : z∈S ↔ z.val∈Q := by simp [S]
  have project : S.image Subtype.val=Q := by
    ext z
    constructor
    · rintro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact rep.mp hy
    · intro hz
      exact mem_image.mpr ⟨⟨z,sub hz⟩,rep.mpr hz,rfl⟩
  have count (h : T → X) (x : X) :
      (S.filter (fun z => h z.val=x)).card=(Q.filter (fun z => h z=x)).card := by
    have eq : (S.filter (fun z => h z.val=x)).image Subtype.val=Q.filter (fun z => h z=x) := by
      ext z
      constructor
      · intro hz
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
        exact mem_filter.mpr ⟨rep.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
      · intro hz
        obtain ⟨hq,hx⟩ := mem_filter.mp hz
        exact mem_image.mpr ⟨⟨z,sub hq⟩,mem_filter.mpr ⟨rep.mpr hq,hx⟩,rfl⟩
    rw [←eq,card_image_of_injective _ Subtype.val_injective]
  exact ⟨S,project,fun x => (count f x).trans ((bal x).trans (count g x).symm)⟩

private theorem transport_balance {T X : Type*} (f g : T → X) (Q : Finset T) (D₁ D₂ : DecidableEq X)
    (h : @FormalCirculation.Balanced T X D₁ f g Q) : @FormalCirculation.Balanced T X D₂ f g Q := by
  rw [Subsingleton.elim D₂ D₁]
  exact h

omit [Fintype V] [DecidableRel G.Adj] in
/-- The true row-balance and color-parity conditions give exactly the query
needed by the fixed physical absorber on the old reserve alternatives. -/
theorem query (Y : Finset G.edgeSet) (Z : Finset (V × C)) (ys : Y⊆O) (zs : Z⊆F)
    (rows : ∀ v, (Y.filter (fun e => v∈e.val)).card=(Z.filter (fun z => z.1=v)).card)
    (colors : ∀ c, Even ((Z.filter (fun z => z.2=c)).card)) :
    PhysicalAbsorber.projects G (tail G O F) (head G O F) mark ((Y.disjSum Z : Finset _) : Set _) := by
  obtain ⟨Q,sub,inj,project,bal⟩ := OrdinaryLift.balanced_lift_within G O Y F Z ys zs rows colors
  obtain ⟨S,img,balanced⟩ := restrict_lift (OrdinaryLift.alternatives G O F) Q sub (OrdinaryLift.tail G) (OrdinaryLift.head G)
    (transport_balance _ _ _ _ _ bal)
  let edge (e : Arc G O F) := s((mark (tail G O F e)).physical,(mark (head G O F e)).physical)
  have eproj (e : Arc G O F) : edge e=physical G e.val.1 := project_edge G _
  have on {a : Arc G O F} (h : a∈S) : a.val∈Q := img ▸ mem_image_of_mem Subtype.val h
  refine ⟨S,balanced,?_,?_⟩
  · intro a ha b hb h
    apply Subtype.ext
    exact inj (on ha) (on hb) (physical_injective G ((eproj a).symm.trans (h.trans (eproj b))))
  · ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.val.1,project ▸ mem_image_of_mem Prod.fst (on ha),(eproj a).symm⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨a,ha,rfl⟩ := mem_image.mp (project.symm ▸ hz)
      obtain ⟨b,hb,eq⟩ := mem_image.mp (img.symm ▸ ha)
      exact ⟨b,hb,(eproj b).trans (congrArg (fun e : OrdinaryLift.Alternative (C:=C) G => physical G e.1) eq)⟩

end Overfull.OrdinaryAbsorberInput

namespace Overfull.PhysicalAbsorber
open Finset SimpleGraph PhysicalPieces
open scoped Classical

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Finset C)

private theorem native_neighbors (S : Finset V) (v : V) :
    HostTrails.nbr (host G P) (S.image Sum.inl) (Sum.inl v)=(S.filter (G.Adj v)).image Sum.inl := by
  classical
  ext z
  rw [HostTrails.nbr,mem_filter]
  cases z <;> simp [host,hostAdj]

omit [DecidableRel G.Adj] in
private theorem native_palette (D : Finset C) (v : V) :
    HostTrails.nbr (host G P) (D.image Sum.inr) (Sum.inl v)=(D.filter (fun c => c∈P v)).image Sum.inr := by
  classical
  ext z
  rw [HostTrails.nbr,mem_filter]
  cases z <;> simp [host,hostAdj]

omit [DecidableRel G.Adj] in
private theorem native_missing (S : Finset V) (c : C) :
    ((S.image Sum.inl).filter (fun x => ¬(host G P).Adj (.inr c) x))=(S.filter (fun v => c∉P v)).image Sum.inl := by
  classical
  ext z
  rw [mem_filter]
  cases z <;> simp [host,hostAdj]

open scoped Classical in
/-- Primitive inequalities on the two original shores and their actual
palette convert to all eight hypotheses of the native trail layout. -/
theorem density (A B : Finset V) (D : Finset C) (gain missing : ℕ)
    (a : gain+missing≤A.card) (b : gain+missing≤B.card)
    (ab : ∀ v∈A, gain+missing≤(B.filter (G.Adj v)).card)
    (ba : ∀ v∈B, gain+missing≤(A.filter (G.Adj v)).card)
    (pa : ∀ v∈A, gain≤(D.filter (fun c => c∈P v)).card)
    (pb : ∀ v∈B, gain≤(D.filter (fun c => c∈P v)).card)
    (ma : ∀ c∈D, (A.filter (fun v => c∉P v)).card≤missing)
    (mb : ∀ c∈D, (B.filter (fun v => c∉P v)).card≤missing) :
    HostTrails.Density (host G P) (A.image Sum.inl) (B.image Sum.inl) (D.image Sum.inr) gain missing := by
  have liftIn (S : Finset V) : (S.image (Sum.inl (β:=C))).card=S.card := card_image_of_injective _ Sum.inl_injective
  have liftCol (S : Finset C) : (S.image (Sum.inr (α:=V))).card=S.card := card_image_of_injective _ Sum.inr_injective
  refine ⟨by rwa [liftIn],by rwa [liftIn],?_,?_,?_,?_,?_,?_⟩
  · intro x h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    rw [native_neighbors,liftIn]
    exact ab v hv
  · intro x h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    rw [native_neighbors,liftIn]
    exact ba v hv
  · intro x h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    rw [native_palette,liftCol]
    exact pa v hv
  · intro x h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    rw [native_palette,liftCol]
    exact pb v hv
  · intro x h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    rw [native_missing,liftIn]
    exact ma v hv
  · intro x h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    rw [native_missing,liftIn]
    exact mb v hv

end Overfull.PhysicalAbsorber
