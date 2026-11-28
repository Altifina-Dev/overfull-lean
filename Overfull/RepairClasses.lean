import Overfull.ColorCircuits
import Overfull.FourContract
import Mathlib.Tactic.FinCases

/-! Adding at most thirty complete unmarked color classes to the two
marked classes in Step 3 of the boundary correction. -/

namespace Overfull.RepairClasses

open Finset ContractCircuit ColorCircuits
open scoped Classical
open private marked_parity flip_slack from Overfull.FourLabel

variable {X P E I : Type*}

noncomputable def cut (A : System X P E) (es : Multiset E) (s : X → Bool) : Multiset E :=
  es.filter (fun e => s (A.left e).1 ≠ s (A.right e).1)

private theorem cut_count (A : System X P E) (es : Multiset E) (s : X → Bool) :
    slack A es s (fun _ => false) = ((cut A es s).card : ℤ) := by
  classical
  induction es using Multiset.induction_on with
  | empty => simp [slack,cut]
  | cons e es ih =>
    by_cases h : s (A.left e).1 = s (A.right e).1 <;>
      simp [slack,cut,score,h] at ih ⊢ <;> omega

private theorem cut_score (A : System X P E) (es : Multiset E) (s : X → Bool) (p : Port X P) :
    slack A es s (portMark A p) =
      ((cut A es s).card : ℤ) - 2*((cut A es s).filter (Hits A p)).card := by
  classical
  induction es using Multiset.induction_on with
  | empty => simp [slack,cut]
  | cons e es ih =>
    have mark : portMark A p e = decide (Hits A p e) := by
      by_cases hl : A.left e = p <;> by_cases hr : A.right e = p <;> simp [portMark,Hits,hl,hr]
    by_cases h : s (A.left e).1 = s (A.right e).1 <;> by_cases hit : Hits A p e <;>
      simp [slack,cut,score,h,hit,mark] at ih ⊢ <;> omega

/-- At a failed inequality of the union of two matchings, both crossing
edges meet the tested port. The signed deficit is exactly two. -/
theorem failed (A : System X P E) (es : Multiset E) (s : X → Bool) (p : Port X P)
    (bounded : (es.filter (Hits A p)).card ≤ 2) (even : EvenCuts A es)
    (neg : slack A es s (portMark A p) < 0) :
    slack A es s (portMark A p) = -2 ∧ (cut A es s).card = 2 ∧
      ∀ e ∈ cut A es s, Hits A p e := by
  classical
  let B := cut A es s
  have localLe := Multiset.card_le_card (Multiset.filter_le (Hits A p) B)
  have total := Multiset.card_le_card (Multiset.filter_le_filter (Hits A p)
    (Multiset.filter_le (fun e => s (A.left e).1 ≠ s (A.right e).1) es))
  change (B.filter (Hits A p)).card ≤ _ at total
  obtain ⟨k,hk⟩ := even s
  rw [cut_count] at hk
  change (B.card : ℤ) = _ at hk
  have scoreEq := cut_score A es s p
  change slack A es s (portMark A p) = (B.card : ℤ) - 2*(B.filter (Hits A p)).card at scoreEq
  have same : B.filter (Hits A p) = B :=
    Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) (by omega)
  refine ⟨by omega,by change B.card = 2; omega,?_⟩
  intro e he
  change e ∈ B at he
  exact (Multiset.mem_filter.mp (show e ∈ B.filter (Hits A p) by rw [same]; exact he)).2

private theorem circuit_admissible (A : System X P E) (c : Circuit A) : Admissible A c.edges := by
  classical
  intro s p
  have atMost : (c.edges.filter (Hits A p)).card ≤ 1 := by
    rw [← Multiset.toFinset_card_of_nodup (c.distinctEdges.filter _)]
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,hp⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp ha)
    obtain ⟨hb,hq⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hb)
    exact circuit_matching A c p ha hb hp hq
  by_contra! neg
  obtain ⟨_,size,allHit⟩ := failed A c.edges s p (by omega) (FourLabel.circuit_even A c) neg
  have sub := Multiset.le_filter.mpr ⟨Multiset.filter_le (fun e => s (A.left e).1 ≠ s (A.right e).1) c.edges,allHit⟩
  have le := Multiset.card_le_card sub
  change (cut A c.edges s).card ≤ (c.edges.filter (Hits A p)).card at le
  omega

private theorem slack_add (A : System X P E) (es fs : Multiset E) (s : X → Bool) (m : E → Bool) :
    slack A (es+fs) s m = slack A es s m + slack A fs s m := by simp [slack]

private theorem class_good (A : System X P E) (cs : List (Circuit A)) :
    Admissible A (cs.map Circuit.edges).sum ∧ EvenCuts A (cs.map Circuit.edges).sum := by
  induction cs with
  | nil => exact ⟨fun _ _ => by simp [slack],fun _ => ⟨0,by simp [slack]⟩⟩
  | cons c cs ih =>
    refine ⟨fun s p => ?_,fun s => ?_⟩
    · simpa only [List.map_cons,List.sum_cons,slack_add] using add_nonneg (circuit_admissible A c s p) (ih.1 s p)
    · simpa only [List.map_cons,List.sum_cons,slack_add] using (FourLabel.circuit_even A c s).add (ih.2 s)

private theorem slack_sum (A : System X P E) (S : Finset I) (b : I → Multiset E) (s : X → Bool) (m : E → Bool) :
    slack A (∑ i ∈ S, b i) s m = ∑ i ∈ S, slack A (b i) s m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [slack]
  | insert i S hi ih => simp [hi,slack_add,ih]

private abbrev Mask := Bool × Bool × Bool × Bool

private def side (m : Mask) (v : Fin 5) : Bool := match v.val with
  | 0 => false
  | 1 => m.1
  | 2 => m.2.1
  | 3 => m.2.2.1
  | _ => m.2.2.2

private def code (s : Fin 5 → Bool) : Mask := (s 1,s 2,s 3,s 4)
private def emptyMask : Mask := (false,false,false,false)

private theorem encode (s : Fin 5 → Bool) (fixed : s 0 = false) : side (code s) = s := by
  funext i
  fin_cases i <;> first | exact fixed.symm | rfl

private theorem side_empty : side emptyMask = fun _ => false := by funext i; fin_cases i <;> rfl

def classBag (A : System X P E) (cs : List (Circuit A)) := (cs.map Circuit.edges).sum

/-- Add entire unmarked classes to the union of the two marked classes.
There are at most fifteen nontrivial cut masks and at most two possible
failing physical ports in each. Each chosen donor fixes its own deficit
without decreasing the slack of another cut. -/
private theorem choose_masks [Fintype I] (A : System X P E) (marked : Multiset E)
    (side : Mask → X → Bool) (flat : side emptyMask = fun _ => false)
    (covers : ∀ s : X → Bool, ∃ m, side m = s ∨ side m = (fun x => !s x))
    (groups : I → List (Circuit A)) (bounded : ∀ p, (marked.filter (Hits A p)).card ≤ 2)
    (even : EvenCuts A marked) (admissible : Admissible A (marked + ∑ i, classBag A (groups i))) :
    ∃ keep : Finset I, keep.card ≤ 30 ∧
      Admissible A (marked + ∑ i ∈ keep, classBag A (groups i)) ∧
      EvenCuts A (marked + ∑ i ∈ keep, classBag A (groups i)) := by
  classical
  let b i := classBag A (groups i)
  have good i := class_good A (groups i)
  have evenUnion (S : Finset I) : EvenCuts A (marked + ∑ i ∈ S, b i) := by
    intro s
    rw [slack_add,slack_sum]
    apply (even s).add
    induction S using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | insert i S hi ih => rw [sum_insert hi]; exact ((good i).2 s).add ih
  by_cases valid : Admissible A marked
  · exact ⟨∅,by simp,by simpa using valid,by simpa using even⟩
  have failure : ∃ s p, slack A marked s (portMark A p) < 0 := by
    by_contra! h
    exact valid h
  obtain ⟨t,q,negQ⟩ := failure
  have posDonor (s : X → Bool) (p : Port X P) (bad : slack A marked s (portMark A p) < 0) :
      ∃ i, 2 ≤ slack A (b i) s (portMark A p) := by
    have total := admissible s p
    change 0 ≤ slack A (marked + ∑ i, b i) s (portMark A p) at total
    rw [slack_add,slack_sum] at total
    have pos : 0 < ∑ i, slack A (b i) s (portMark A p) := by omega
    obtain ⟨i,hi⟩ : ∃ i, 0 < slack A (b i) s (portMark A p) := by
      by_contra! h
      have nonpos := sum_nonpos (s := (univ : Finset I)) (fun i _ => h i)
      omega
    obtain ⟨z,hz⟩ := marked_parity A (b i) s (portMark A p) ((good i).2 s)
    exact ⟨i,by omega⟩
  obtain ⟨fallback,_⟩ := posDonor t q negQ
  obtain ⟨_,qSize,_⟩ := failed A marked t q (bounded q) even negQ
  obtain ⟨eDefault,_⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (cut A marked t).card)
  let edge (m : Mask) : E := if h : ∃ e, e ∈ cut A marked (side m) then h.choose else eDefault
  have edge_mem (m : Mask) (two : (cut A marked (side m)).card = 2) :
      edge m ∈ cut A marked (side m) := by
    have h := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (cut A marked (side m)).card)
    simpa [edge,h] using h.choose_spec
  let port (z : Mask × Bool) := if z.2 then A.left (edge z.1) else A.right (edge z.1)
  let donor (z : Mask × Bool) : I :=
    if h : slack A marked (side z.1) (portMark A (port z)) < 0 then (posDonor _ _ h).choose else fallback
  let slots : Finset (Mask × Bool) := (univ.erase emptyMask) ×ˢ univ
  let keep := slots.image donor
  have budget : keep.card ≤ 30 := by
    have num : slots.card = 30 := by decide
    exact card_image_le.trans num.le
  refine ⟨keep,budget,?_,evenUnion keep⟩
  have byMask (m : Mask) (p : Port X P) : 0 ≤ slack A (marked + ∑ i ∈ keep, b i) (side m) (portMark A p) := by
    rw [slack_add,slack_sum]
    by_cases neg : slack A marked (side m) (portMark A p) < 0
    · obtain ⟨deficit,two,hits⟩ := failed A marked (side m) p (bounded p) even neg
      have genuine : m ≠ emptyMask := by
        intro eq
        rw [eq,flat] at neg
        simp [slack,score] at neg
      obtain ⟨bit,hbit⟩ : ∃ bit : Bool, port (m,bit) = p := by
        obtain left | right := hits (edge m) (edge_mem m two)
        · exact ⟨true,left⟩
        · exact ⟨false,right⟩
      let z := (m,bit)
      have occurs : z ∈ slots := mem_product.mpr ⟨mem_erase.mpr ⟨genuine,mem_univ _⟩,mem_univ _⟩
      have zk : donor z ∈ keep := mem_image_of_mem _ occurs
      have other : slack A marked (side z.1) (portMark A (port z)) < 0 := hbit.symm ▸ neg
      have gain : 2 ≤ slack A (b (donor z)) (side m) (portMark A p) := by
        have h : 2 ≤ slack A (b (donor z)) (side z.1) (portMark A (port z)) := by
          unfold donor; rw [dite_eq_left other]
          exact (posDonor _ _ other).choose_spec
        change port z = p at hbit
        rw [hbit] at h
        exact h
      have le := single_le_sum (f := fun i => slack A (b i) (side m) (portMark A p))
        (fun i _ => (good i).1 _ _) zk
      omega
    · exact add_nonneg (le_of_not_gt neg) (sum_nonneg (fun i _ => (good i).1 _ _))
  intro s p
  obtain ⟨m,hm | hm⟩ := covers s
  · simpa only [hm] using byMask m p
  · simpa only [hm,flip_slack] using byMask m p

/-- The thirty-class correction holds for every label set of order at
most five, including smaller quotients with merged parts. -/
theorem choose_thirty [Fintype I] [Fintype X] (A : System X P E) (small : Fintype.card X ≤ 5)
    (marked : Multiset E) (groups : I → List (Circuit A)) (bounded : ∀ p, (marked.filter (Hits A p)).card ≤ 2)
    (even : EvenCuts A marked) (admissible : Admissible A (marked + ∑ i, classBag A (groups i))) :
    ∃ keep : Finset I, keep.card ≤ 30 ∧ Admissible A (marked + ∑ i ∈ keep, classBag A (groups i)) ∧
      EvenCuts A (marked + ∑ i ∈ keep, classBag A (groups i)) := by
  classical
  let tag : X ↪ Fin 5 := (Fintype.equivFin X).toEmbedding.trans (Fin.castLEEmb small)
  apply choose_masks A marked (fun m x => side m (tag x)) (by simp only [side_empty]) _ groups bounded even admissible
  intro s
  let all (i : Fin 5) : Bool := if h : ∃ x, tag x = i then s h.choose else false
  have agrees (x : X) : all (tag x) = s x := by
    simp [all]
  by_cases fixed : all 0 = false
  · exact ⟨code all, Or.inl (funext (fun x => (congrFun (encode all fixed) (tag x)).trans (agrees x)))⟩
  · let other (i : Fin 5) := !all i
    have ft : other 0 = false := by cases h : all 0 <;> simp_all [other]
    refine ⟨code other, Or.inr (funext (fun x => ?_))⟩
    rw [encode other ft]
    exact congrArg Bool.not (agrees x)

/-- Input form used for the two marked crossing color classes.
Their two-incidence bound follows from their being matchings on the
physical ports. Evenness of their union follows by subtracting all
unmarked circuit classes from the full Eulerian inventory. -/
theorem choose_for_two [Fintype I] [Fintype X] (A : System X P E) (small : Fintype.card X ≤ 5) (first second : Finset E)
    (groups : I → List (Circuit A))
    (one : ∀ p, ∀ a ∈ first, ∀ b ∈ first, Hits A p a → Hits A p b → a = b)
    (two : ∀ p, ∀ a ∈ second, ∀ b ∈ second, Hits A p a → Hits A p b → a = b)
    (even : EvenCuts A (first.val + second.val + ∑ i, classBag A (groups i)))
    (adm : Admissible A (first.val + second.val + ∑ i, classBag A (groups i))) :
    ∃ keep : Finset I, keep.card ≤ 30 ∧
      Admissible A (first.val + second.val + ∑ i ∈ keep, classBag A (groups i)) ∧
      EvenCuts A (first.val + second.val + ∑ i ∈ keep, classBag A (groups i)) := by
  classical
  have atMost (es : Finset E) (p : Port X P)
      (h : ∀ a ∈ es, ∀ b ∈ es, Hits A p a → Hits A p b → a = b) :
      (es.val.filter (Hits A p)).card ≤ 1 := by
    rw [← Multiset.toFinset_card_of_nodup (es.nodup.filter _)]
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ma,hp⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp ha)
    obtain ⟨mb,hq⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hb)
    exact h _ ma _ mb hp hq
  apply choose_thirty A small (first.val + second.val) groups _ _ adm
  · intro p
    rw [Multiset.filter_add,Multiset.card_add]
    have i := atMost first p (one p)
    have j := atMost second p (two p)
    omega
  · intro s
    obtain ⟨k,hk⟩ := even s
    rw [slack_add,slack_sum] at hk
    have evenSum (S : Finset I) : Even (∑ i ∈ S, slack A (classBag A (groups i)) s (fun _ => false)) := by
      induction S using Finset.induction_on with
      | empty => exact ⟨0,by simp⟩
      | insert i S hi ih => rw [sum_insert hi]; exact ((class_good A (groups i)).2 s).add ih
    obtain ⟨j,hj⟩ := evenSum univ
    exact ⟨k-j,by omega⟩

/-- With at most four assigned labels, the selected whole classes have
an actual compatible decomposition by the four-label theorem. Every
unselected class retains its given circuits. -/
theorem decompose_two {X P E : Type} [Fintype I] [Fintype X] (A : System X P E)
    (small : Fintype.card X ≤ 4) (loopless : ∀ e, (A.left e).1 ≠ (A.right e).1)
    (first second : Finset E) (groups : I → List (Circuit A))
    (one : ∀ p, ∀ a ∈ first, ∀ b ∈ first, Hits A p a → Hits A p b → a = b)
    (two : ∀ p, ∀ a ∈ second, ∀ b ∈ second, Hits A p a → Hits A p b → a = b)
    (even : EvenCuts A (first.val + second.val + ∑ i, classBag A (groups i)))
    (adm : Admissible A (first.val + second.val + ∑ i, classBag A (groups i))) :
    ∃ (keep : Finset I) (cs : List (Circuit A)), keep.card ≤ 30 ∧
      (cs.map Circuit.edges).sum = first.val + second.val + ∑ i ∈ keep, classBag A (groups i) := by
  classical
  obtain ⟨keep,hk,valid,parity⟩ := choose_for_two A (by omega) first second groups one two even adm
  obtain ⟨cs,hcs⟩ := FourContract.four_label_decomposition A _ univ (by simpa using small)
    (fun _ _ => ⟨mem_univ _,mem_univ _⟩) (fun e _ => loopless e) parity valid
  exact ⟨keep,cs,hk,hcs⟩

end Overfull.RepairClasses
