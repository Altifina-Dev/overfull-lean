import Overfull.FiveNative
import Overfull.SuppressionPairs

/-! Apply the elementary star suppression to an actual five-label
inventory. Edges may have either orientation at the suppressed center. -/

namespace Overfull.FiveActual

open Finset ContractCircuit FiveCorners

open private mem_bank from Overfull.FiveActual
open private reindex_slack from Overfull.FourLabel

/-- The center has at most three possible neighboring labels and every
edge class is uniform at its far label. Unoccupied slots may pad the list. -/
structure Suppressor {E P : Type*} (G : Banks E P) where
  center : L
  neighbors : Fin 3 → L
  injective : Function.Injective neighbors
  outside : ∀ i, neighbors i≠center
  covers : ∀ u, (G.bank center u).Nonempty → ∃ i, neighbors i=u
  far : ∀ i, uniform G (neighbors i) center

private def undirected {V P E : Type*} (A B : System V P E) (e : E) :=
  (A.left e=B.left e ∧ A.right e=B.right e) ∨ (A.left e=B.right e ∧ A.right e=B.left e)

private theorem transport_route {V P E : Type*} (A B : System V P E) {a b : Port V P}
    {es : Multiset E} {vs : Multiset V} (r : Route A a b es vs)
    (agree : ∀ e∈es, undirected A B e) : Route B a b es vs := by
  induction r with
  | forward e =>
    rcases agree e (by simp) with ⟨l,r⟩ | ⟨l,r⟩
    · rw [l,r]; exact .forward _
    · rw [l,r]; exact .backward _
  | backward e =>
    rcases agree e (by simp) with ⟨l,r⟩ | ⟨l,r⟩
    · rw [l,r]; exact .backward _
    · rw [l,r]; exact .forward _
  | join _ _ same different ih jh =>
    exact .join (ih (fun e h => agree e (Multiset.mem_add.mpr (Or.inl h))))
      (jh (fun e h => agree e (Multiset.mem_add.mpr (Or.inr h)))) same different

private theorem transport_list {V P E : Type*} (A B : System V P E) (cs : List (Circuit A))
    (agree : ∀ e ∈ (cs.map Circuit.edges).sum, undirected A B e) :
    HasDecomposition B (cs.map Circuit.edges).sum := by
  induction cs with
  | nil => exact ⟨[],rfl⟩
  | cons c cs ih =>
    change ∀ e ∈ c.edges+(cs.map Circuit.edges).sum, _ at agree
    obtain ⟨ds,hd⟩ := ih (fun e h => agree e (Multiset.mem_add.mpr (Or.inr h)))
    let d : Circuit B := ⟨c.start,c.finish,c.edges,c.interior,
      transport_route A B c.walk (fun e h => agree e (Multiset.mem_add.mpr (Or.inl h))),c.closed,c.allowed,c.simple,c.distinctEdges⟩
    exact ⟨d::ds,by simp [d,hd]⟩

private theorem transport_slacks {V P E : Type*} (A B : System V P E) (es : Multiset E)
    (agree : ∀ e∈es, undirected A B e) (s : V→Bool) (p : Port V P) :
    slack A es s (portMark A p) = slack B es s (portMark B p) ∧
    slack A es s (fun _=>false) = slack B es s (fun _=>false) := by
  classical
  have sw : ∀ a b k : Bool, score a b k=score b a k := by decide
  constructor <;> unfold slack <;> apply congrArg Multiset.sum <;> apply Multiset.map_congr rfl <;>
    intro e he <;> rcases agree e he with ⟨l,r⟩ | ⟨l,r⟩
  · simp [portMark,l,r]
  · simp only [l,r,portMark,Bool.or_comm (decide (B.right e=p))]; apply sw
  · simp [l,r]
  · simp only [l,r]; apply sw

/-- An actual star with at most three neighbors, uniform at the far
ends, can be suppressed; the lifted compatible circuits decompose
the original edge occurrences and retain their original port identities. -/
theorem decompose_suppressor {P E : Type} (A : System L P E) (es : Finset E)
    (nonempty : es.Nonempty) (loopless : ∀ e∈es, (A.left e).1≠(A.right e).1)
    (even : EvenCuts A es.val) (adm : Admissible A es.val) (S : Suppressor (actual A es)) :
    HasDecomposition A es.val := by
  classical
  let z := S.center
  let arms := es.filter (incident A z)
  let base := es.filter (fun e => ¬incident A z e)
  obtain ⟨someEdge,_⟩ := nonempty
  have partExists (i : Fin 3) : ∃ p : P, inPart (actual A es) (S.neighbors i) z p := by
    by_cases h : ((actual A es).bank (S.neighbors i) z).Nonempty
    · obtain ⟨e,he⟩ := h
      exact ⟨_,fun f hf => S.far i f hf e he⟩
    · exact ⟨(A.left someEdge).2,fun f hf => (h ⟨f,hf⟩).elim⟩
  choose part farPart using partExists
  have location (e : E) : ∃ i : Fin 3, e∈arms → e∈(actual A es).bank z (S.neighbors i) := by
    by_cases h : e∈arms
    · obtain ⟨he,inc⟩ := mem_filter.mp h
      obtain ⟨u,hu⟩ : ∃ u, e∈(actual A es).bank z u := by
        have ne := loopless e he
        rcases inc with atLeft|atRight
        · exact ⟨_,(mem_bank _ _ _ _ _).mpr ⟨he,atLeft ▸ ne,Or.inl ⟨atLeft,rfl⟩⟩⟩
        · exact ⟨_,(mem_bank _ _ _ _ _).mpr ⟨he,atRight ▸ ne.symm,Or.inr ⟨rfl,atRight⟩⟩⟩
      obtain ⟨i,eq⟩ := S.covers u ⟨e,hu⟩
      exact ⟨i,fun _ => eq.symm ▸ hu⟩
    · exact ⟨0,fun he => (h he).elim⟩
  choose slot hslot using location
  let star : SuppressionPairs.Star L P E :=
    ⟨z,fun i => (S.neighbors i,part i),S.injective,S.outside,slot,partAt A z⟩
  let K := SuppressionPairs.before A star
  let bag := SuppressionPairs.originalEdges base.val arms.val
  let ident : E ⊕ E → E := Sum.elim id id
  let B := FourLabel.reindex A ident
  have mapped : bag.map ident=es.val := by
    simp only [bag,SuppressionPairs.originalEdges,Multiset.map_add,Multiset.map_map,ident,Function.comp_def,
      id_eq,Sum.elim_inl,Sum.elim_inr,Multiset.map_id']
    change es.val.filter (fun e => ¬incident A z e) + es.val.filter (incident A z) = es.val
    rw [add_comm]; exact Multiset.filter_add_not _ _
  have agreement : ∀ e∈bag, undirected K B e := by
    rintro (e|e) he
    · exact Or.inl ⟨rfl,rfl⟩
    · have active : e∈arms := by simpa [bag,SuppressionPairs.originalEdges] using he
      have bank := hslot e active
      have far := farPart (slot e) e ((actual A es).symm _ _ ▸ bank)
      change partAt A (S.neighbors (slot e)) e = part (slot e) at far
      obtain ⟨_,ne,⟨l,r⟩|⟨l,r⟩⟩ := (mem_bank _ _ _ _ _).mp bank
      · right
        exact ⟨Prod.ext r.symm (by simpa [K,star,SuppressionPairs.before,B,FourLabel.reindex,ident,partAt,l,ne] using far.symm),
          Prod.ext l.symm (by simp [K,star,SuppressionPairs.before,B,FourLabel.reindex,ident,partAt,l])⟩
      · left
        exact ⟨Prod.ext l.symm (by simpa [K,star,SuppressionPairs.before,B,FourLabel.reindex,ident,partAt,l] using far.symm),
          Prod.ext r.symm (by simp [K,star,SuppressionPairs.before,B,FourLabel.reindex,ident,partAt,l,ne.symm])⟩
  have good (s : L→Bool) (p : Port L P) :
      slack B bag s (portMark B p)=slack A es.val s (portMark A p) ∧
      slack B bag s (fun _=>false)=slack A es.val s (fun _=>false) := by
    constructor
    · have copy := reindex_slack A ident bag s (portMark A p)
      rw [mapped] at copy; exact copy
    · have copy := reindex_slack A ident bag s (fun _=>false)
      rw [mapped] at copy; exact copy
  have admK : Admissible K bag := fun s p => by
    rw [(transport_slacks K B bag agreement s p).1,(good s p).1]; exact adm s p
  have evenK : EvenCuts K bag := fun s => by
    let p := A.left someEdge
    rw [(transport_slacks K B bag agreement s p).2,(good s p).2]; exact even s
  have nd : bag.Nodup := Multiset.Nodup.of_map ident (mapped.symm ▸ es.nodup)
  let T := (univ : Finset L).erase z
  have outside {e : E} (he : e∈base) : (A.left e).1≠z ∧ (A.right e).1≠z := by
    have h := (mem_filter.mp he).2; simpa [incident] using h
  have solve := SuppressionPairs.suppress_uniform_star A star base.val arms T (by simp [T])
    (fun e he => outside he) (fun e he => ⟨mem_erase_of_ne_of_mem (outside he).1 (mem_univ _),
      mem_erase_of_ne_of_mem (outside he).2 (mem_univ _)⟩)
    (fun e _ => mem_erase_of_ne_of_mem (S.outside (slot e)) (mem_univ _))
    (fun e he => loopless e (mem_filter.mp he).1) nd evenK admK
  obtain ⟨cs,hcs⟩ := solve
  have same := transport_list K B cs (hcs.symm ▸ agreement)
  rw [hcs] at same
  exact mapped ▸ FourLabel.forget_occurrences A ident bag same

end Overfull.FiveActual
