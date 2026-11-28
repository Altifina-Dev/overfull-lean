import Overfull.FiveLabelDecomposition
import Overfull.FiveResidualCuts

/-! Every Eulerian matching on at most five contracted labels splits
into compatible simple circuits on its actual edges. -/

namespace Overfull.FiveActual

open Finset ContractCircuit ColorCircuits FiveCorners
open RepairFive (Edge tail head touches red)
open private mem_bank from Overfull.FiveActual
open private at_coordinate from Overfull.FiveLabelDecomposition

variable {V P E : Type*}

def Matching (A : System V P E) (es : Finset E) :=
  ∀ (p : Port V P) (a : E), a∈es → ∀ b∈es, Hits A p a → Hits A p b → a=b

theorem matching_admissible (A : System V P E) (es : Finset E) (m : Matching A es)
    (even : EvenCuts A es.val) : Admissible A es.val := by
  classical
  intro s p
  have atMost : (es.val.filter (Hits A p)).card≤1 := by
    change (es.filter (Hits A p)).card≤1
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact m p a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 (mem_filter.mp ha).2 (mem_filter.mp hb).2
  by_contra! neg
  obtain ⟨_,size,allHit⟩ := RepairClasses.failed A es.val s p (by omega) even neg
  have sub := Multiset.le_filter.mpr ⟨Multiset.filter_le (fun e => s (A.left e).1≠s (A.right e).1) es.val,allHit⟩
  have le := Multiset.card_le_card sub
  change (RepairClasses.cut A es.val s).card≤(es.val.filter (Hits A p)).card at le
  omega

/-- Every label of an exceptional system has two distinct native
edges sharing one physical vertex there. -/
theorem Exceptional.same_port {A : System L P E} {R : Finset E} (X : Exceptional A R) (v : L) :
    ∃ (q : P) (e f : E), e∈R ∧ f∈R ∧ e≠f ∧ Hits A (X.order v,q) e ∧ Hits A (X.order v,q) f := by
  classical
  obtain ⟨b,p,same⟩ := X.paired v
  have pairs : ∀ (i : L) (b : Bool), ∃ j k : Edge, j≠k ∧ touches i j=true ∧ touches i k=true ∧ red j=b ∧ red k=b := by decide
  obtain ⟨j,k,jk,hj,hk,rj,rk⟩ := pairs v b
  let C := X.chart
  have bank (i : Edge) : C.bank i=(actual A R).bank (X.order (tail i)) (X.order (head i)) := by
    apply coarsen_bank
  have existsEdge (i : Edge) : (C.bank i).Nonempty := by
    rw [bank]; apply card_pos.mp
    have distinct : ∀ i : Edge, tail i≠head i := by decide
    rw [X.single _ _ (X.order.injective.ne (distinct i))]; decide
  obtain ⟨e,he⟩ := existsEdge j
  obtain ⟨f,hf⟩ := existsEdge k
  have hit (i : Edge) (g : E) (hg : g∈C.bank i) (t : touches v i=true) (r : red i=b) :
      g∈R ∧ Hits A (X.order v,p) g := by
    rw [bank] at hg
    have info := (mem_bank _ _ _ _ _).mp hg
    have eq := same i g hg t r
    have physical : incident A (X.order v) g := by
      have ab : tail i=v ∨ head i=v := by simpa [touches] using t
      rcases ab with tailEq|headEq <;> rcases info.2.2 with ⟨l,r⟩|⟨l,r⟩
      · exact Or.inl (l.trans (congrArg X.order tailEq))
      · exact Or.inr (r.trans (congrArg X.order tailEq))
      · exact Or.inr (r.trans (congrArg X.order headEq))
      · exact Or.inl (l.trans (congrArg X.order headEq))
    refine ⟨info.1,?_⟩
    by_cases l : (A.left g).1=X.order v
    · exact Or.inl (Prod.ext l (by simpa [partAt,l] using eq))
    · exact Or.inr (Prod.ext (physical.resolve_left l) (by simpa [partAt,l] using eq))
  have he' := hit j e he hj rj
  have hf' := hit k f hf hk rk
  exact ⟨p,e,f,he'.1,hf'.1,fun eq => disjoint_left.mp (C.separated j k jk) he (eq ▸ hf),he'.2,hf'.2⟩

theorem matching_circuits {V P E : Type} (A : System V P E) (es : Finset E) (T : Finset V)
    (size : T.card≤5) (supported : ∀ e∈es,(A.left e).1∈T ∧ (A.right e).1∈T)
    (loopless : ∀ e∈es,(A.left e).1≠(A.right e).1)
    (m : Matching A es) (even : EvenCuts A es.val) : HasDecomposition A es.val := by
  classical
  obtain ⟨cs,R,all,zero|⟨order,⟨X⟩⟩⟩ := at_most_five_labels A es T size
    ⟨supported,loopless,even,matching_admissible A es m even⟩
  · exact ⟨cs,by simpa [zero] using all⟩
  have incl (e : E) (h : e∈R) : e∈es := show e∈es.val from all ▸ Multiset.mem_add.mpr (Or.inr h)
  obtain ⟨p,e,f,he,hf,ne,le,ri⟩ := X.same_port 0
  let q : Port V P := ((order (X.order 0)).val,p)
  have lift {g : E} (hg : g∈es) (h : Hits (FourContract.rename (coordinate order) A) (X.order 0,p) g) : Hits A q g := by
    have eq {z : Port V P} (hz : z.1∈T) (eq : FourContract.movePort (coordinate order) z=(X.order 0,p)) : z=q := by
      refine Prod.ext ((at_coordinate order z.1 hz).symm.trans ?_) (congrArg (fun w : Port L P => w.2) eq)
      exact congrArg (fun i => (order i).val) (congrArg Prod.fst eq)
    exact h.elim (fun a => Or.inl (eq (supported g hg).1 a)) (fun a => Or.inr (eq (supported g hg).2 a))
  exact (ne (m q e (incl e he) f (incl f hf) (lift (incl e he) le) (lift (incl f hf) ri))).elim

end Overfull.FiveActual
