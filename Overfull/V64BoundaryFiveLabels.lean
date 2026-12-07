import Overfull.V64FiveLabelsHalfParts
import Overfull.V64BoundaryCompletionQuotient

/-! The consequence of Lemma 4.3 in the form in which the completion of the
proof of Theorem 4.1 uses it: "If `H` has no compatible circuit
decomposition, Lemma 4.3 gives five labels. At each label it gives a
half-degree forbidden part and its complement, each meeting two distinct
neighbors." The numbers of incidences are numbers of edges, because no edge
of the system is a loop. -/

namespace Overfull.V64

open Finset ContractCircuit
open scoped Classical

theorem fiveLabelAlternative {X P E : Type} (A : System X P E) (es : Multiset E)
    (T : Finset X) : Forbidden.FiveLabelAlternative A es T := by
  intro small supported loopless even adm none
  obtain ⟨five,all⟩ :=
    five_label_half_parts_counts A es T small supported loopless even adm none
  refine ⟨five,fun v hv => ?_⟩
  obtain ⟨p,half,through,around⟩ := all v hv
  refine ⟨p,?_,?_,?_⟩
  · have ports : (es.filter (Forbidden.Through A (v,p))).card =
        es.countP (fun e => A.left e = (v,p)) + es.countP (fun e => A.right e = (v,p)) := by
      have both : es.filter (fun e => A.left e = (v,p) ∧ A.right e = (v,p)) = 0 :=
        Multiset.filter_eq_nil.mpr fun e he h =>
          loopless e he ((congrArg Prod.fst h.1).trans (congrArg Prod.fst h.2).symm)
      have h := congrArg Multiset.card (Multiset.filter_add_filter
        (fun e => A.left e = (v,p)) (fun e => A.right e = (v,p)) es)
      rw [Multiset.card_add,Multiset.card_add,both,Multiset.card_zero,Nat.add_zero] at h
      rw [Multiset.countP_eq_card_filter,Multiset.countP_eq_card_filter,h]
      exact congrArg Multiset.card (Multiset.filter_congr fun e _ => Iff.rfl)
    have labels : (es.filter (Forbidden.Meets A v)).card =
        es.countP (fun e => (A.left e).1 = v) + es.countP (fun e => (A.right e).1 = v) := by
      have both : es.filter (fun e => (A.left e).1 = v ∧ (A.right e).1 = v) = 0 :=
        Multiset.filter_eq_nil.mpr fun e he h => loopless e he (h.1.trans h.2.symm)
      have h := congrArg Multiset.card (Multiset.filter_add_filter
        (fun e => (A.left e).1 = v) (fun e => (A.right e).1 = v) es)
      rw [Multiset.card_add,Multiset.card_add,both,Multiset.card_zero,Nat.add_zero] at h
      rw [Multiset.countP_eq_card_filter,Multiset.countP_eq_card_filter,h]
      exact congrArg Multiset.card (Multiset.filter_congr fun e _ => Iff.rfl)
    rw [ports,labels]
    exact half
  · obtain ⟨u,w,uw,_,_,⟨e,he,eu⟩,⟨f,hf,fw⟩⟩ := through
    refine ⟨u,w,uw,⟨e,he,?_⟩,⟨f,hf,?_⟩⟩
    · rcases eu with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact Or.inl ⟨congrArg Prod.fst h1,congrArg Prod.snd h1,h2⟩
      · exact Or.inr ⟨congrArg Prod.fst h1,congrArg Prod.snd h1,h2⟩
    · rcases fw with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact Or.inl ⟨congrArg Prod.fst h1,congrArg Prod.snd h1,h2⟩
      · exact Or.inr ⟨congrArg Prod.fst h1,congrArg Prod.snd h1,h2⟩
  · obtain ⟨u,w,uw,_,_,⟨e,he,eu⟩,⟨f,hf,fw⟩⟩ := around
    exact ⟨u,w,uw,⟨e,he,eu⟩,⟨f,hf,fw⟩⟩

end Overfull.V64
