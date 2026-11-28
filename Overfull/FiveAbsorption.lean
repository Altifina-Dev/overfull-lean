import Overfull.FiveAbsorbAnchor
import Overfull.FiveResidualCuts
import Overfull.FivePeeling

/-! The exceptional absorption lemma on original edge occurrences.
Removing an alternating four-cycle leaves a missing support pair. Its
only possibly negative cut tests are repaired by the donor circuit. -/

namespace Overfull.FiveActual

open Finset ContractCircuit FiveCorners ColorCircuits
open RepairFive (Edge tail head red cutSlack residual)
open private cut_count cut_score circuit_admissible from Overfull.RepairClasses
open private cut_bounds from Overfull.FourLabel
open private canon_unique from Overfull.FiveWeights
open private leg legs_injective from Overfull.FiveDeletion
open private one from Overfull.FiveResidualCuts

variable {P E : Type*} {A : System L P E} {R : Finset E}

private theorem slack_empty_at (bag : Multiset E) (s : L→Bool) (p : Port L P)
    (no : ∀ f∈bag, ¬Hits A p f) : slack A bag s (portMark A p)=slack A bag s (fun _=>false) := by
  unfold slack; apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro f hf
  have neither : A.left f≠p ∧ A.right f≠p := by simpa [Hits] using no f hf
  simp [portMark,neither.1,neither.2]

namespace Exceptional

variable (X : Exceptional A R)

private theorem donor_misses (c : Circuit A) (i : L)
    (few : (c.edges.filter (fun e => ¬incident A (X.order i) e)).card≤3) :
    ∃ k : Fin 4, ∀ f∈c.edges, ¬joins A f (X.order (tail (leg i k))) (X.order (head (leg i k))) := by
  classical
  by_contra! covers
  choose edges inside position using covers
  let outside := (c.edges.filter (fun e => ¬incident A (X.order i) e)).toFinset
  have unused : ∀ (i : L) (k : Fin 4), tail (leg i k)≠i ∧ head (leg i k)≠i := by decide
  have ok (k : Fin 4) : edges k∈outside := by
    apply Multiset.mem_toFinset.mpr
    refine Multiset.mem_filter.mpr ⟨inside k,?_⟩
    have left := X.order.injective.ne (unused i k).1
    have right := X.order.injective.ne (unused i k).2
    rcases position k with ⟨a,b⟩|⟨a,b⟩ <;> simp [incident,a,b,left,right]
  let tag (k : Fin 4) : outside := ⟨edges k,ok k⟩
  have inj : Function.Injective tag := by
    intro j k eq
    have e : edges j=edges k := congrArg Subtype.val eq
    have a := position j
    have b := position k
    rw [←e] at b
    apply legs_injective i
    apply canon_unique
    rcases a with ⟨l,r⟩|⟨l,r⟩ <;> rcases b with ⟨x,y⟩|⟨x,y⟩
    · exact Or.inl ⟨X.order.injective (l.symm.trans x),X.order.injective (r.symm.trans y)⟩
    · exact Or.inr ⟨X.order.injective (l.symm.trans x),X.order.injective (r.symm.trans y)⟩
    · exact Or.inr ⟨X.order.injective (r.symm.trans y),X.order.injective (l.symm.trans x)⟩
    · exact Or.inl ⟨X.order.injective (r.symm.trans y),X.order.injective (l.symm.trans x)⟩
  have n := Fintype.card_le_of_injective tag inj
  have le : outside.card≤(c.edges.filter (fun e => ¬incident A (X.order i) e)).card := Multiset.toFinset_card_le _
  have q : outside.card≤3 := le.trans few
  simp at n
  omega

include X in
private theorem even_original (loopless : ∀ f∈R,(A.left f).1≠(A.right f).1) : EvenCuts A R.val := by
  classical
  intro s
  let t (j : L) := s (X.order j)
  have ts : X.chart.side t=s := by funext j; simp [Chart.side,chart,t]
  have unit : X.chart.weight=fun _=>1 := funext (one X)
  have balanced : ∀ i : L, RepairFive.mass (fun _=>1) (RepairFive.part i true)=RepairFive.mass (fun _=>1) (RepairFive.part i false) := by decide
  obtain ⟨k,hk⟩ := CircuitReduction.even_slack (fun _=>1) balanced t 0 true
  have physical := X.chart.physical_slack loopless t 0 true
  rw [unit,ts] at physical
  let port := X.chart.endpoint 0 true
  have count := cut_score X.coarsened R.val s port
  have total := cut_count X.coarsened R.val s
  change slack X.coarsened R.val s (fun _=>false) = _ at total
  change Even (slack X.coarsened R.val s (fun _=>false))
  refine ⟨k+((RepairClasses.cut X.coarsened R.val s).filter (Hits X.coarsened port)).card,?_⟩
  change slack X.coarsened R.val s (portMark X.coarsened port)=_ at physical
  omega

/-- The compatible circuit either has length two or three, or visits a
label at which its physical ports are disjoint from all exceptional
incidences. The union has a full compatible circuit decomposition. -/
theorem absorb {P E : Type} {A : System L P E} {R : Finset E} (X : Exceptional A R) (c : Circuit A)
    (disjoint : Disjoint R.val c.edges)
    (loopless : ∀ f∈R.val+c.edges,(A.left f).1≠(A.right f).1)
    (eligible : c.edges.card≤3 ∨ ∃ v∈visited A c, Fresh A R c v) :
    HasDecomposition A (R.val+c.edges) := by
  classical
  have lr (f) (hf : f∈R) := loopless f (Multiset.mem_add.mpr (Or.inl hf))
  have lc (f) (hf : f∈c.edges) := loopless f (Multiset.mem_add.mpr (Or.inr hf))
  obtain ⟨i,clean,few,cross⟩ := X.anchor c lc eligible
  obtain ⟨d,keep,orig,holes,slacks⟩ := X.delete_four lr i
  have sub {e : E} (he : e∈keep.val) : e∈R.val := orig ▸ Multiset.mem_add.mpr (Or.inl he)
  have nd : (keep.val+c.edges).Nodup := Multiset.nodup_add.mpr
    ⟨keep.nodup,c.distinctEdges,Multiset.disjoint_left.mpr (fun h h' => Multiset.disjoint_left.mp disjoint (sub h) h')⟩
  let remaining : Finset E := ⟨keep.val+c.edges,nd⟩
  have loop (f) (hf : f∈remaining) : (A.left f).1≠(A.right f).1 := by
    rcases Multiset.mem_add.mp hf with hk|hc
    · exact lr _ (sub hk)
    · exact lc _ hc
  have sum (x y : Multiset E) (s : L→Bool) (p : E→Bool) :
      slack A (x+y) s p=slack A x s p+slack A y s p := by simp [slack]
  have even : EvenCuts A remaining.val := by
    intro s
    obtain ⟨r,hr⟩ := X.even_original lr s
    obtain ⟨j,hj⟩ := FourLabel.circuit_even A d s
    obtain ⟨k,hk⟩ := FourLabel.circuit_even A c s
    rw [←orig,sum] at hr
    change Even (slack A (keep.val+c.edges) s _)
    rw [sum]; exact ⟨r-j+k,by omega⟩
  have adm : Admissible A remaining.val := by
    intro native p
    let s (j : L) := native (X.order j)
    let v := X.order.symm p.1
    let b := X.group p.1 p.2
    have ns : X.chart.side s=native := by funext j; simp [Chart.side,chart,s]
    have ep : FourLabel.partMap X.group p=X.chart.endpoint v b := Prod.ext (X.order.apply_symm_apply _).symm rfl
    have ge := refined_slack A X.group keep.val native p
    rw [ep,←ns] at ge
    change slack X.coarsened keep.val (X.chart.side s) (portMark X.coarsened (X.chart.endpoint v b))≤_ at ge
    rw [slacks] at ge
    rw [ns] at ge
    have base := circuit_admissible A c native p
    change 0≤slack A (keep.val+c.edges) native (portMark A p)
    rw [sum]
    have calculation := RepairFive.residual_slack i s v b
    split at calculation
    · rename_i special
      obtain ⟨atI,iso⟩ := Bool.and_eq_true_iff.mp special
      have vi : v=i := beq_iff_eq.mp atI
      have pv : p.1=X.order i := by rw [←vi]; exact (X.order.apply_symm_apply _).symm
      by_cases used : ∃ f∈R, Hits A p f
      · obtain ⟨f,hf,hit⟩ := used
        have clear : ∀ e∈c.edges, ¬Hits A p e := fun e he has => clean p pv e he has f hf hit
        have positive := cross s b iso
        change 2 ≤ slack A c.edges (X.chart.side s) (fun _=>false) at positive
        rw [ns] at positive
        rw [slack_empty_at c.edges native p clear]; omega
      · have clear : ∀ f∈keep.val, ¬Hits A p f := fun f hf hit => used ⟨f,sub hf,hit⟩
        have zero := (cut_bounds A keep.val native (fun _=>false)).2.1
        rw [slack_empty_at keep.val native p clear]; omega
    · omega
  obtain ⟨k,miss⟩ := X.donor_misses c i few
  have distinct : ∀ e : Edge, tail e≠head e := by decide
  have hole : ∃ v u : L,v≠u ∧ ∀ f∈remaining, ¬joins A f v u := by
    refine ⟨_,_,X.order.injective.ne (distinct (leg i k)),?_⟩
    intro f hf
    rcases Multiset.mem_add.mp hf with hk|hc
    · exact holes k f hk
    · exact miss f hc
  obtain ⟨cs,cover⟩ := missing_pair_decomposes A remaining loop even adm hole
  refine ⟨d::cs,?_⟩
  simp only [List.map_cons,List.sum_cons,cover]
  change d.edges+(keep.val+c.edges)=R.val+c.edges
  rw [←orig]; ac_rfl

end Exceptional
end Overfull.FiveActual
