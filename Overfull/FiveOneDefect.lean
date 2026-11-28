import Overfull.FiveClassTargets
import Overfull.FiveCrossingCuts

/-! A single apparently exceptional colour already has the prescribed
parity. This handles the native input with fewer than two marked colours
without adding any new marked colour or losing a retained class. -/

namespace Overfull.BoundaryCrossing

open Finset SimpleGraph ContractCircuit
open scoped Classical
open private sum_mod from Overfull.FiveAssignedTargets

variable {V L : Type} [Fintype V] [DecidableEq V] [DecidableEq L]
    (J : SimpleGraph V) [DecidableRel J.Adj] (lab : V→L) {d : ℕ}

theorem sum_class_cuts (f : J.lineGraph.Coloring (Fin d)) (s : L→Bool) :
    (∑ c : Fin d,(RepairClasses.cut (system J lab) (selected J lab f {c}).val s).card)=
      (graphCutEdges J (portion lab s)).card := by
  classical
  let A := system J lab
  let cross (e : (graph J lab).edgeSet) := s (A.left e).1≠s (A.right e).1
  let B := univ.filter cross
  let tag (e : (graph J lab).edgeSet) := f (original J lab e)
  have fiber (c : Fin d) : (RepairClasses.cut A (selected J lab f {c}).val s).card=
      (B.filter (fun e=>tag e=c)).card := by
    change ((selected J lab f {c}).filter cross).card=_
    congr 1
    ext e
    simp [B,selected_iff,tag,and_comm]
  simp_rw [show ∀ c,(RepairClasses.cut (system J lab) (selected J lab f {c}).val s).card=
    (B.filter (fun e=>tag e=c)).card from fiber]
  have split : B.card=∑ c : Fin d,(B.filter (fun e=>tag e=c)).card :=
    card_eq_sum_card_fiberwise (fun _ _=>mem_univ _)
  rw [←split]
  have eq := congrArg Multiset.card (physical_cut J lab s)
  rw [Multiset.card_map] at eq
  exact eq

theorem at_most_one_bad (f : J.lineGraph.Coloring (Fin d)) (bad : Finset (Fin d)) (few : bad.card≤1)
    (t : (L→Bool)→ℕ)
    (total : ∀ s,(graphCutEdges J (portion lab s)).card%2=(d*t s)%2)
    (good : ∀ c,c∉bad → ∀ s,(RepairClasses.cut (system J lab) (selected J lab f {c}).val s).card%2=t s%2) :
    ∀ c s,(RepairClasses.cut (system J lab) (selected J lab f {c}).val s).card%2=t s%2 := by
  classical
  intro c s
  by_cases badC : c∈bad
  · let n (c : Fin d) := (RepairClasses.cut (system J lab) (selected J lab f {c}).val s).card
    let others := univ.erase c
    have rest : (∑ i∈others,n i)%2=(∑ _i∈others,t s)%2 := by
      apply sum_mod
      intro i hi
      exact good i (fun badI => (mem_erase.mp hi).1 ((card_le_one.mp few) i badI c badC)) s
    have all : (∑ i : Fin d,n i)%2=(∑ _i : Fin d,t s)%2 := by
      change (∑ i : Fin d,(RepairClasses.cut (system J lab) (selected J lab f {i}).val s).card)%2=_
      rw [sum_class_cuts,total]
      simp
    have a := add_sum_erase univ n (mem_univ c)
    have b := add_sum_erase univ (fun _ : Fin d=>t s) (mem_univ c)
    change n c%2=_
    rw [←a,←b] at all
    change ((n c)+(∑ i∈others,n i))%2=(t s+(∑ _i∈others,t s))%2 at all
    omega
  · exact good c badC s

end Overfull.BoundaryCrossing
