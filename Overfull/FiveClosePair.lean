import Overfull.FiveMatchAugment
import Overfull.FiveOddPaths

/-! Closing the recorded path of a retained color. The first
auxiliary type is reserved to its short path. The remaining class
has only the other auxiliary edge and is decomposed independently. -/

namespace Overfull.FiveActual

open Finset ContractCircuit FiveCorners ColorCircuits
open scoped Classical
open private mem_bank oriented from Overfull.FiveActual
open private entry from Overfull.FourContract

variable {P E : Type} (A : System L P E)

private theorem direction (es : Finset E) {e : E} {x y : L} (he : e∈es) (xy : x≠y) (pos : joins A e x y) :
    Route A (x,partAt A x e) (y,partAt A y e) {e} 0 :=
  oriented A es ((mem_bank A es x y e).mpr ⟨he,xy,pos⟩)

private theorem hit_at {x : L} {e : E} (atX : incident A x e) : Hits A (x,partAt A x e) e := by
  by_cases h : (A.left e).1=x
  · exact Or.inl (Prod.ext h (by simp [partAt,h]))
  · exact Or.inr (Prod.ext (atX.resolve_left h) (by simp [partAt,h]))

private theorem different (es : Finset E) (m : Matching A es) {x : L} {e f : E}
    (he : e∈es) (hf : f∈es) (ne : e≠f) (hx : incident A x e) (hy : incident A x f) :
    partAt A x e≠partAt A x f := fun eq =>
  ne (m (x,partAt A x e) e he f hf (hit_at A hx) (eq.symm ▸ hit_at A hy))

private theorem both_incident {e : E} {x y : L} (pos : joins A e x y) :
    incident A x e ∧ incident A y e := by
  rcases pos with ⟨l,r⟩|⟨l,r⟩
  · exact ⟨Or.inl l,Or.inr r⟩
  · exact ⟨Or.inr r,Or.inl l⟩

private theorem close_two (es : Finset E) (m : Matching A es) {e f : E} {x y : L}
    (he : e∈es) (hf : f∈es) (ne : e≠f) (xy : x≠y) (lo : joins A e x y) (hi : joins A f x y) :
    ∃ c : Circuit A, c.edges={e}+{f} := by
  have p := both_incident A lo
  have q := both_incident A hi
  have first := direction A es he xy lo
  have last := (direction A es hf xy hi).reverse
  exact ⟨⟨_,_,_,_,.join first last rfl (different A es m he hf ne p.2 q.2),rfl,
    (different A es m he hf ne p.1 q.1).symm,by simp [xy],by simp [Multiset.singleton_add,ne]⟩,rfl⟩

private theorem close_three (es : Finset E) (m : Matching A es) {e f g : E} {x z y : L}
    (he : e∈es) (hf : f∈es) (hg : g∈es) (ef : e≠f) (eg : e≠g) (fg : f≠g)
    (xz : x≠z) (zy : z≠y) (xy : x≠y) (lo : joins A e x z) (mid : joins A f z y) (hi : joins A g x y) :
    ∃ c : Circuit A, c.edges=({e}+{f})+{g} := by
  have p := both_incident A lo
  have q := both_incident A mid
  have r := both_incident A hi
  have first := direction A es he xz lo
  have second := direction A es hf zy mid
  have last := (direction A es hg xy hi).reverse
  have route := Route.join (Route.join first second rfl (different A es m he hf ef p.2 q.1))
    last rfl (different A es m hf hg fg q.2 r.2)
  exact ⟨⟨_,_,_,_,route,rfl,(different A es m he hg eg p.1 r.1).symm,
    by simp [Multiset.singleton_add,xz,zy,xy],by simp [Multiset.singleton_add,ef,eg,fg]⟩,rfl⟩

open BoundaryAugment (AuxEdge)

/-- Both artificial edge types are present in the whole class. Its
actual circuit decomposition uses them in two distinct circuits. -/
theorem separate_types (R : Finset E) {d : ℕ} (c : Fin d) (pin : Bool→Bool→L)
    (O : Finset L) (x y : L) (hx : x∈O) (hy : y∈O) (xy : x≠y)
    (ph : pin false false=x ∧ pin false true=y) (pairs : ∀ t, pin t false≠pin t true)
    (m : Matching A R) (loopless : ∀ e∈R,(A.left e).1≠(A.right e).1)
    (parity : ∀ s,(RepairClasses.cut A R.val s).card%2=(BoundaryAugment.splitTypes pin s).card%2)
    (path : ShortPath A R O x y) :
    let B := BoundaryAugment.system A pin d
    ∃ cs : List (Circuit B), (cs.map Circuit.edges).sum=(BoundaryAugment.classEdges (T:=Bool) R c).val ∧
      ∀ C∈cs, ¬((Sum.inr (false,c) : AuxEdge E Bool d)∈C.edges ∧ .inr (true,c)∈C.edges) := by
  classical
  let B := BoundaryAugment.system A pin d
  let all := BoundaryAugment.classEdges (T:=Bool) R c
  let bot : AuxEdge E Bool d := .inr (false,c)
  let top : AuxEdge E Bool d := .inr (true,c)
  have mB := BoundaryAugment.class_matching A pin R c m
  have base : joins B bot x y := Or.inl ph
  have hb : bot∈all := (BoundaryAugment.class_inr R c c false).mpr rfl
  have raw (e : E) (he : e∈R) : Sum.inl e∈all := (BoundaryAugment.class_inl R c e).mpr he
  have one : ∃ C : Circuit B, bot∈C.edges ∧ top∉C.edges ∧ (∀ e∈C.edges,e∈all) := by
    rcases path with ⟨e,he,both⟩|⟨z,hz,e,he,f,hf,ne,one,two⟩
    · obtain ⟨C,shape⟩ := close_two B all mB (raw e he) hb (by simp [bot]) xy both base
      exact ⟨C,by simp [shape],by simp [shape,bot,top],fun v hv => by
        rw [shape] at hv; rcases (by simpa using hv : v=.inl e ∨ v=bot) with rfl|rfl
        · exact raw e he
        · exact hb⟩
    · have xz : x≠z := fun eq=>hz (eq ▸ hx)
      have zy : z≠y := fun eq=>hz (eq.symm ▸ hy)
      obtain ⟨C,shape⟩ := close_three B all mB (raw e he) (raw f hf) hb
        (Sum.inl_injective.ne ne) (by simp [bot]) (by simp [bot]) xz zy xy one two base
      exact ⟨C,by simp [shape],by simp [shape,bot,top],fun v hv => by
        rw [shape] at hv; rcases (by simpa [or_assoc] using hv : v=.inl e ∨ v=.inl f ∨ v=bot) with rfl|rfl|rfl
        · exact raw e he
        · exact raw f hf
        · exact hb⟩
  obtain ⟨C,atBot,noTop,used⟩ := one
  have sub : C.edges≤all.val := (Multiset.le_iff_subset C.distinctEdges).mpr used
  let rest := all.val-C.edges
  have total : rest+C.edges=all.val := tsub_add_cancel_of_le sub
  have nd := all.nodup
  rw [←total] at nd
  let restSet : Finset (AuxEdge E Bool d) := ⟨rest,(Multiset.nodup_add.mp nd).1⟩
  have inc {a} (ha : a∈restSet) : a∈all := show a∈all.val from total ▸ Multiset.mem_add.mpr (Or.inl ha)
  have even : EvenCuts B restSet.val := by
    intro s
    obtain ⟨i,hi⟩ := BoundaryAugment.class_even A pin R c parity s
    change slack B all.val s (fun _=>false)=_ at hi
    rw [←total] at hi
    obtain ⟨j,hj⟩ := FourLabel.circuit_even B C s
    refine ⟨i-j,?_⟩
    change slack B rest s (fun _=>false)=_
    simp only [slack,Multiset.map_add,Multiset.sum_add] at hi hj ⊢
    omega
  have loop (a) (ha : a∈restSet) : (B.left a).1≠(B.right a).1 := by
    rcases a with e|⟨t,k⟩
    · exact loopless e ((BoundaryAugment.class_inl R c e).mp (inc ha))
    · exact pairs t
  obtain ⟨ds,dsProof⟩ := matching_circuits B restSet univ (by simp)
    (fun _ _=>⟨mem_univ _,mem_univ _⟩) loop (fun p e he f hf=>mB p e (inc he) f (inc hf)) even
  refine ⟨C::ds,?_,?_⟩
  · change C.edges+(ds.map Circuit.edges).sum=all.val
    rw [dsProof]; exact (add_comm ..).trans total
  · intro D hd bad
    rcases List.mem_cons.mp hd with rfl|dmem
    · exact noTop bad.2
    · have h := entry Circuit.edges ds dmem
      rw [dsProof] at h
      exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp nd).2.2 (Multiset.mem_of_le h bad.1) atBot

end Overfull.FiveActual
