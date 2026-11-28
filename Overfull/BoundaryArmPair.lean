import Overfull.BoundaryArms
import Overfull.BoundaryLeafSwitch

/-! Preparing the two prescribed colours at a common hub while preserving
all original part parities. -/

namespace Overfull.BoundaryParity

open Finset SimpleGraph KempeSelection
open scoped Classical

variable {V L : Type*} [DecidableEq V] {J : SimpleGraph V} {d : ℕ}

private theorem pair_count (P : Finset V) {x y : V} (ne : x≠y) :
    (({x,y}:Finset V).filter (fun v => v∈P)).card =
      (if x∈P then 1 else 0) + (if y∈P then 1 else 0) := by
  rw [card_filter,sum_insert (by simpa using ne),sum_singleton]

variable [Fintype V] [DecidableRel J.Adj]

/-- The two paths have the same ordered pair of endpoint labels. When the
second centre is outside the first path, a simultaneous switch on both paths
preserves all original parity entries and interchanges both colours at the
first exceptional centre. -/
theorem prepare_color (f : J.lineGraph.Coloring (Fin d)) {a b : Fin d} (ab : a≠b) (U : Finset V)
    {u v x y z t : V} (A : Arm f a b U u x y) (B : Arm f a b U v z t) (free : v∉A.vertices)
    (P : L → Finset V) (target : L → Bit) (starts : ∀ i, x∈P i ↔ z∈P i) (ends : ∀ i, y∈P i ↔ t∈P i) :
    ∃ g : J.lineGraph.Coloring (Fin d), (∀ i c, partDefect P target g i c=partDefect P target f i c) ∧
      (∀ e : J.edgeSet, u∈e.val → g e=Equiv.swap a b (f e)) ∧
      ∀ c, c≠a → c≠b → ∀ e : J.edgeSet, g e=c ↔ f e=c := by
  classical
  let S := A.vertices∪B.vertices
  have dis : Disjoint A.vertices B.vertices := disjoint_left.mpr (fun w wa wb => free (B.connected A.vertices A.closed w wb wa))
  have leftEnd : ({x,y}:Finset V)⊆A.vertices := by
    intro w hw
    have which : w=x ∨ w=y := by simpa using hw
    exact ((A.ends w).mpr which).1
  have rightEnd : ({z,t}:Finset V)⊆B.vertices := by
    intro w hw
    have which : w=z ∨ w=t := by simpa using hw
    exact ((B.ends w).mpr which).1
  have closed : Closed f a b S := by
    intro e act w we q qe
    simp only [S,mem_union,A.closed e act w we q qe,B.closed e act w we q qe]
  have neutral (i : L) : ((P i).filter (fun w => w∈S ∧ ¬(hit f w a ↔ hit f w b))).card % 2=0 := by
    let p (w : V) := w∈P i
    have eq : (P i).filter (fun w => w∈S ∧ ¬(hit f w a ↔ hit f w b)) =
        (({x,y}:Finset V).filter p) ∪ (({z,t}:Finset V).filter p) := by
      ext w
      simp only [S,mem_filter,mem_union,mem_insert,mem_singleton,p]
      constructor
      · rintro ⟨pw,(wa|wb),odd⟩
        · exact Or.inl ⟨(A.ends w).mp ⟨wa,odd⟩,pw⟩
        · exact Or.inr ⟨(B.ends w).mp ⟨wb,odd⟩,pw⟩
      · rintro (⟨ea,pw⟩|⟨eb,pw⟩)
        · obtain ⟨wa,odd⟩ := (A.ends w).mpr ea
          exact ⟨pw,Or.inl wa,odd⟩
        · obtain ⟨wb,odd⟩ := (B.ends w).mpr eb
          exact ⟨pw,Or.inr wb,odd⟩
    rw [eq,card_union_of_disjoint (dis.mono ((filter_subset ..).trans leftEnd) ((filter_subset ..).trans rightEnd))]
    change ((({x,y}:Finset V).filter (fun w => w∈P i)).card +
      (({z,t}:Finset V).filter (fun w => w∈P i)).card) % 2=0
    rw [pair_count _ A.distinct,pair_count _ B.distinct]
    simp only [starts i,ends i]
    omega
  obtain ⟨g,value,preserve⟩ := neutral_switch f ab S closed P target neutral
  refine ⟨g,preserve,fun e ue => by simpa [S,A.centre] using value e u ue,?_⟩
  intro c ca cb e
  let w := e.val.out.1
  have we : w∈e.val := by exact (congrArg (fun q => w∈q) e.val.out_eq) ▸ Sym2.mem_mk_left ..
  rw [value e w we]
  by_cases m : w∈S
  · simp only [m,ite_true]
    constructor
    · intro h
      have inv := congrArg (Equiv.swap a b) h
      simpa [Equiv.swap_apply_of_ne_of_ne ca cb] using inv
    · rintro h
      simp [h,Equiv.swap_apply_of_ne_of_ne ca cb]
  · simp [m]

/-- A switch on two other colours preserves the entire physical alternating
arm for each of the unaffected colours. -/
def Arm.transport {f g : J.lineGraph.Coloring (Fin d)} {a b : Fin d} {U : Finset V} {u x y : V}
    (A : Arm f a b U u x y) (sameA : ∀ e, g e=a ↔ f e=a) (sameB : ∀ e, g e=b ↔ f e=b) : Arm g a b U u x y := by
  have act (e) : active g a b e ↔ active f a b e := or_congr (sameA e) (sameB e)
  have swapClosed (S : Finset V) : Closed g a b S ↔ Closed f a b S :=
    ⟨fun closed e h => closed e ((act e).mpr h),fun closed e h => closed e ((act e).mp h)⟩
  have hits (v c) (same : ∀ e, g e=c ↔ f e=c) : hit g v c ↔ hit f v c := by
    constructor
    · rintro ⟨e,ve,h⟩; exact ⟨e,ve,(same e).mp h⟩
    · rintro ⟨e,ve,h⟩; exact ⟨e,ve,(same e).mpr h⟩
  exact ⟨A.vertices,(swapClosed _).mpr A.closed,fun T closed => A.connected T ((swapClosed T).mp closed),
    A.centre,fun v => by rw [hits v a sameA,hits v b sameB]; exact A.ends v,A.distinct,A.exceptional⟩

/-- The two pairs of helpers prepare a private two-edge path. The final
leaf exchange therefore exhibits the requested switch on the two original
labels in a proper colouring of the graph. -/
theorem two_helpers (f : J.lineGraph.Coloring (Fin d)) {a b h k : Fin d} (ab : a≠b)
    (ah : a≠h) (bk : b≠k) (ka : k≠a) (bh : b≠h) (kh : k≠h) (U : Finset V)
    {u v x y x' y' p q p' q' : V} (A₁ : Arm f a h U u x p) (A₂ : Arm f a h U v x' p')
    (B₁ : Arm f b k U u y q) (B₂ : Arm f b k U v y' q') (freeA : v∉A₁.vertices) (freeB : v∉B₁.vertices)
    (P : L → Finset V) (target : L → Bit) {i j : L} (locX : ∀ l, x∈P l ↔ l=i)
    (locY : ∀ l, y∈P l ↔ l=j) (pairX : ∀ l, x∈P l ↔ x'∈P l) (pairY : ∀ l, y∈P l ↔ y'∈P l)
    (pairP : ∀ l, p∈P l ↔ p'∈P l) (pairQ : ∀ l, q∈P l ↔ q'∈P l)
    (first : ∀ w, J.Adj x w ↔ w=u) (second : ∀ w, J.Adj y w ↔ w=u)
    (hx : f ⟨s(x,u),(first u).mpr rfl⟩=h) (ky : f ⟨s(y,u),(second u).mpr rfl⟩=k) :
    ∃ g : J.lineGraph.Coloring (Fin d), Switch (partDefect P target) f g i j a b := by
  classical
  have xy : x≠y := by rintro rfl; exact kh (ky.symm.trans hx)
  obtain ⟨f₁,keep₁,at₁,unmoved⟩ := prepare_color f ah U A₁ A₂ freeA P target pairX pairP
  let D₁ := B₁.transport (unmoved b ab.symm bh) (unmoved k ka kh)
  let D₂ := B₂.transport (unmoved b ab.symm bh) (unmoved k ka kh)
  obtain ⟨f₂,keep₂,at₂,other⟩ := prepare_color f₁ bk U D₁ D₂ freeB P target pairY pairQ
  have x₁ : f₁ ⟨s(x,u),(first u).mpr rfl⟩=a := by rw [at₁ _ (Sym2.mem_mk_right ..),hx]; simp
  have x₂ := (other a ab ka.symm _).mpr x₁
  have y₁ := (unmoved k ka kh _).mpr ky
  have y₂ : f₂ ⟨s(y,u),(second u).mpr rfl⟩=b := by rw [at₂ _ (Sym2.mem_mk_right ..),y₁]; simp
  obtain ⟨g,step⟩ := private_leaf_switch f₂ xy first second P target locX locY ab x₂ y₂
  exact ⟨g,fun l c => by rw [step l c,keep₂,keep₁]⟩

end Overfull.BoundaryParity
