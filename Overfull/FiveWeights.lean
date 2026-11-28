import Overfull.FivePentagons
import Overfull.FiveNative

/-! The correspondence between a physical five-label edge inventory and
the ten class weights in the standard pentagon order. -/

namespace Overfull.FiveActual

open Finset ContractCircuit FiveCorners
open RepairFive (Label Edge tail head red cut part cutSlack)
open private mem_bank from Overfull.FiveActual
open private linear_slack linear_mass coeff bit from Overfull.CircuitReduction

variable {P E : Type*}

/-- A pentagon order and a physical part for each color at each label. -/
structure Chart (A : System L P E) (es : Finset E) where
  perm : L ≃ L
  port : L → Bool → P
  separate : ∀ i, port i true ≠ port i false
  physical : ∀ e : Edge, inPart (actual A es) (perm (tail e)) (perm (head e)) (port (tail e) (red e)) ∧
    inPart (actual A es) (perm (head e)) (perm (tail e)) (port (head e) (red e))

theorem chart_exists {P E : Type} (A : System L P E) (es : Finset E)
    (loopless : ∀ f ∈ es, (A.left f).1 ≠ (A.right f).1)
    (complete : ∀ v u : L, v≠u → ∃ f ∈ es, joins A f v u)
    (adm : Admissible A es.val) (even : EvenCuts A es.val) (irr : ¬Reducible A es) :
    Nonempty (Chart (FourLabel.normalized A es.val) es) := by
  obtain ⟨σ,p,separate,physical⟩ := pentagon_banks _ (normalized_terminal A es loopless complete adm even irr)
  exact ⟨⟨σ,p,separate,physical⟩⟩

namespace Chart

variable {A : System L P E} {es : Finset E} (C : Chart A es)

noncomputable def bank (i : Edge) := (actual A es).bank (C.perm (tail i)) (C.perm (head i))
noncomputable def weight (i : Edge) := (C.bank i).card

private theorem canon_exists : ∀ x y : L, x≠y → ∃ e : Edge,
    (tail e=x ∧ head e=y) ∨ (tail e=y ∧ head e=x) := by decide

private theorem canon_unique : ∀ e f : Edge,
    (tail e=tail f ∧ head e=head f) ∨ (tail e=head f ∧ head e=tail f) → e=f := by decide

private theorem canon_loopless : ∀ e : Edge, tail e ≠ head e := by decide

theorem positive_weight (complete : ∀ v u : L, v≠u → ∃ f ∈ es, joins A f v u) (e : Edge) :
    0<C.weight e := by
  obtain ⟨f,hf,hj⟩ := complete _ _ (C.perm.injective.ne (canon_loopless e))
  exact card_pos.mpr ⟨f,(mem_bank _ _ _ _ _).mpr ⟨hf,C.perm.injective.ne (canon_loopless e),hj⟩⟩

theorem separated (i j : Edge) (ne : i≠j) : Disjoint (C.bank i) (C.bank j) := by
  apply disjoint_left.mpr
  intro e hi hj
  have ai := ((mem_bank _ _ _ _ _).mp hi).2.2
  have aj := ((mem_bank _ _ _ _ _).mp hj).2.2
  unfold joins at ai aj
  apply ne; apply canon_unique
  rcases ai with ⟨a,b⟩|⟨a,b⟩ <;> rcases aj with ⟨x,y⟩|⟨x,y⟩
  · exact Or.inl ⟨C.perm.injective (a.symm.trans x),C.perm.injective (b.symm.trans y)⟩
  · exact Or.inr ⟨C.perm.injective (a.symm.trans x),C.perm.injective (b.symm.trans y)⟩
  · exact Or.inr ⟨C.perm.injective (b.symm.trans y),C.perm.injective (a.symm.trans x)⟩
  · exact Or.inl ⟨C.perm.injective (b.symm.trans y),C.perm.injective (a.symm.trans x)⟩

theorem cover [DecidableEq E] (loopless : ∀ e ∈ es, (A.left e).1≠(A.right e).1) :
    univ.biUnion C.bank = es := by
  classical
  ext f
  constructor
  · rintro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact ((mem_bank _ _ _ _ _).mp hi).1
  · intro hf
    let x := C.perm.symm (A.left f).1
    let y := C.perm.symm (A.right f).1
    have xy : x≠y := C.perm.symm.injective.ne (loopless f hf)
    obtain ⟨i,hi⟩ := canon_exists x y xy
    refine mem_biUnion.mpr ⟨i,mem_univ _,(mem_bank _ _ _ _ _).mpr
      ⟨hf,C.perm.injective.ne (canon_loopless i),?_⟩⟩
    rcases hi with ⟨a,b⟩ | ⟨a,b⟩
    · exact Or.inl ⟨by simp [a,x],by simp [b,y]⟩
    · exact Or.inr ⟨by simp [b,x],by simp [a,y]⟩

theorem partition_sum {M : Type*} [AddCommMonoid M]
    (loopless : ∀ e ∈ es, (A.left e).1≠(A.right e).1) (F : E → M) :
    ∑ e ∈ es, F e = ∑ i : Edge, ∑ e ∈ C.bank i, F e := by
  classical
  conv_lhs => rw [← C.cover loopless]
  exact sum_biUnion (fun i _ j _ ne => C.separated i j ne)

def endpoint (v : L) (b : Bool) : Port L P := (C.perm v,C.port v b)

theorem endpoints {i : Edge} {f : E} (hf : f∈C.bank i) :
    (A.left f = C.endpoint (tail i) (red i) ∧ A.right f = C.endpoint (head i) (red i)) ∨
    (A.left f = C.endpoint (head i) (red i) ∧ A.right f = C.endpoint (tail i) (red i)) := by
  have hi := C.physical i
  have l := hi.1 f hf
  have r := hi.2 f ((actual A es).symm _ _ ▸ hf)
  change partAt A _ f = _ at l r
  obtain ⟨_,ne,hits⟩ := (mem_bank _ _ _ _ _).mp hf
  rcases hits with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · exact Or.inl ⟨Prod.ext hl (by simpa [endpoint,partAt,hl] using l),Prod.ext hr (by simpa [endpoint,partAt,hl,ne] using r)⟩
  · exact Or.inr ⟨Prod.ext hl (by simpa [endpoint,partAt,hl] using r),Prod.ext hr (by simpa [endpoint,partAt,hl,ne.symm] using l)⟩

private theorem endpoint_eq (v u : L) (b a : Bool) :
    C.endpoint v b=C.endpoint u a ↔ v=u ∧ b=a := by
  constructor
  · intro eq
    have vu := C.perm.injective (congrArg Prod.fst eq)
    subst u
    have ba := congrArg Prod.snd eq
    change C.port v b=C.port v a at ba
    exact ⟨rfl,by cases b <;> cases a <;> simp_all [C.separate v,Ne.symm (C.separate v)]⟩
  · rintro ⟨rfl,rfl⟩; rfl

def side (s : L → Bool) (v : L) : Bool := s (C.perm.symm v)

private theorem mark {i : Edge} {f : E} (hf : f∈C.bank i) (v : L) (b : Bool) :
    portMark A (C.endpoint v b) f = part v b i := by
  apply Bool.eq_iff_iff.mpr
  rcases C.endpoints hf with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;>
    simp [portMark,hl,hr,C.endpoint_eq,part,RepairFive.touches] <;> tauto

theorem score_copy {i : Edge} {f : E} (hf : f∈C.bank i) (s : L → Bool) (v : L) (b : Bool) :
    score (C.side s (A.left f).1) (C.side s (A.right f).1) (portMark A (C.endpoint v b) f) =
      score (s (tail i)) (s (head i)) (part v b i) := by
  rw [C.mark hf]
  rcases C.endpoints hf with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · simp [hl,hr,side,endpoint]
  · have sw : ∀ x y z : Bool, score x y z=score y x z := by decide
    simpa only [hl,hr,side,endpoint,Equiv.symm_apply_apply] using sw (s (head i)) (s (tail i)) (part v b i)

/-- Every canonical weighted cut is the actual cut at its indicated
physical part. In particular its admissibility is inherited. -/
theorem physical_slack (loopless : ∀ f ∈ es, (A.left f).1≠(A.right f).1)
    (s : L → Bool) (v : L) (b : Bool) :
    slack A es.val (C.side s) (portMark A (C.endpoint v b)) = cutSlack C.weight s v b := by
  let m := portMark A (C.endpoint v b)
  let F (f : E) := score (C.side s (A.left f).1) (C.side s (A.right f).1) (m f)
  change (∑ f ∈ es, F f) = _
  rw [C.partition_sum loopless F,linear_slack]
  apply sum_congr rfl
  intro i _
  have same (f) (hf : f∈C.bank i) : F f = score (s (tail i)) (s (head i)) (part v b i) := C.score_copy hf s v b
  have arith : ∀ x y z : Bool, score x y z = bit (x != y) - 2*bit ((x != y) && z) := by decide
  rw [sum_congr rfl same]
  simp [weight,arith,coeff,cut,Int.mul_sub]

/-- The singleton cut at each of the two physical parts gives both
directions of the equality of their weighted degrees. -/
theorem balanced (loopless : ∀ f ∈ es, (A.left f).1≠(A.right f).1) (adm : Admissible A es.val) (v : L) :
    RepairFive.mass C.weight (part v true) = RepairFive.mass C.weight (part v false) := by
  have singleton : ∀ j : L, ∀ b : Bool, ∀ i : Edge,
      coeff (fun x => x==j) j b i = bit (part j (!b) i) - bit (part j b i) := by decide
  have inequality (b : Bool) : 0 ≤ (RepairFive.mass C.weight (part v (!b)) : ℤ)
      - RepairFive.mass C.weight (part v b) := by
    have good := adm (C.side (fun x => x==v)) (C.endpoint v b)
    rw [C.physical_slack loopless,linear_slack] at good
    simp only [singleton,Int.mul_sub, sum_sub_distrib,←linear_mass] at good
    exact good
  have h0 := inequality false
  have h1 := inequality true
  simp at h0 h1
  omega

end Chart
end Overfull.FiveActual
