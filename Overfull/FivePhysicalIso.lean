import Overfull.FiveExceptionalSizes
import Overfull.FiveAugment

/-! Erasing the empty auxiliary type preserves the actual exceptional
presentation and the edge and port identities in every circuit. -/

namespace Overfull.FivePhysicalIso

open Finset FiveCorners FiveActual ContractCircuit
open scoped Classical
open private mem_bank from Overfull.FiveActual

variable {V P Q E F : Type} (A : System V P E) (B : System V Q F)

structure Iso where
  part : P ≃ Q
  edge : E ≃ F
  left : ∀ e : E,B.left (edge e)=((A.left e).1,part (A.left e).2)
  right : ∀ e : E,B.right (edge e)=((A.right e).1,part (A.right e).2)

namespace Iso

variable {A B} (f : Iso A B)

def move (p : Port V P) : Port V Q := (p.1,f.part p.2)

def symm : Iso B A where
  part := f.part.symm
  edge := f.edge.symm
  left e := by
    obtain ⟨e,rfl⟩ := f.edge.surjective e
    simp [f.left]
  right e := by
    obtain ⟨e,rfl⟩ := f.edge.surjective e
    simp [f.right]

private theorem route {p q : Port V P} {s : Multiset E} {v : Multiset V} (w : Route A p q s v) :
    Route B (f.move p) (f.move q) (s.map f.edge) v := by
  induction w with
  | forward e => simpa [move,f.left,f.right] using Route.forward (G:=B) (f.edge e)
  | backward e => simpa [move,f.left,f.right] using Route.backward (G:=B) (f.edge e)
  | join _ _ eq ne left right =>
    simpa only [Multiset.map_add, move] using Route.join left right eq (f.part.injective.ne ne)

def circuit (C : Circuit A) : Circuit B where
  start := f.move C.start
  finish := f.move C.finish
  edges := C.edges.map f.edge
  interior := C.interior
  walk := f.route C.walk
  closed := C.closed
  allowed := f.part.injective.ne C.allowed
  simple := C.simple
  distinctEdges := C.distinctEdges.map f.edge.injective

theorem decomp {s : Multiset E} (good : HasDecomposition A s) : HasDecomposition B (s.map f.edge) := by
  obtain ⟨cs,rfl⟩ := good
  refine ⟨cs.map f.circuit,?_⟩
  induction cs with
  | nil => simp
  | cons C cs ih => simpa [circuit,Multiset.map_add] using congrArg ((C.edges.map f.edge)+·) ih

end Iso

variable {X : System L P E} {Y : System L Q F} (f : Iso X Y) (R : Finset E)

private theorem bank (u v : L) :
    (actual Y (R.map f.edge.toEmbedding)).bank u v=((actual X R).bank u v).map f.edge.toEmbedding := by
  classical
  ext e
  obtain ⟨e,rfl⟩ := f.edge.surjective e
  simp [mem_bank,joins,f.left,f.right]

private theorem part (u : L) (e : E) : partAt Y u (f.edge e)=f.part (partAt X u e) := by
  classical
  by_cases h : (X.left e).1=u <;> simp [partAt,f.left,f.right,h]

def exceptional (ex : Exceptional X R) : Exceptional Y (R.map f.edge.toEmbedding) where
  order := ex.order
  single u v uv := by rw [bank,card_map]; exact ex.single u v uv
  colorOfPart u p := ex.colorOfPart u (f.part.symm p)
  refines u i e he atU := by
    obtain ⟨e,rfl⟩ := f.edge.surjective e
    rw [bank] at he
    rw [part,f.part.symm_apply_apply]
    exact ex.refines u i e (by simpa using he) atU
  paired u := by
    obtain ⟨b,p,pair⟩ := ex.paired u
    refine ⟨b,f.part p,?_⟩
    intro i e he h color
    obtain ⟨e,rfl⟩ := f.edge.surjective e
    rw [bank] at he
    rw [part,pair i e (by simpa using he) h color]

def noAux (T : Type) [IsEmpty T] (pin : T→Bool→V) (d : ℕ) :
    Iso (BoundaryAugment.system A pin d) A where
  part := Equiv.sumEmpty _ _
  edge := Equiv.sumEmpty _ _
  left e := by rcases e with e|⟨t,_⟩; exact Prod.ext rfl rfl; exact isEmptyElim t
  right e := by rcases e with e|⟨t,_⟩; exact Prod.ext rfl rfl; exact isEmptyElim t

end Overfull.FivePhysicalIso
