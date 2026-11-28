import Overfull.RepairClasses
import Mathlib.Tactic.Positivity

/-! The physical auxiliary edges of Step 3. Every pair has one private
vertex at each end and one copy for every original color. All port-cut
inequalities and Euler parity follow from the two original cut tests. -/

namespace Overfull.BoundaryAugment

open Finset ContractCircuit ColorCircuits
open scoped Classical
open private cut_count cut_score from Overfull.RepairClasses

variable {V P E T : Type*} [Fintype T] (A : System V P E) (pin : T → Bool → V) (d : ℕ)

abbrev AuxPort (P T : Type*) := P ⊕ (T × Bool)
abbrev AuxEdge (E T : Type*) (d : ℕ) := E ⊕ (T × Fin d)

def place (p : Port V P) : Port V (AuxPort P T) := (p.1,.inl p.2)

def system : System V (AuxPort P T) (AuxEdge E T d) where
  left := Sum.elim (fun e => place (A.left e)) (fun t => (pin t.1 false,.inr (t.1,false)))
  right := Sum.elim (fun e => place (A.right e)) (fun t => (pin t.1 true,.inr (t.1,true)))

def sheet (t : T) : Multiset (AuxEdge E T d) := univ.val.map (fun i : Fin d => .inr (t,i))

noncomputable def full (real : Multiset E) : Multiset (AuxEdge E T d) :=
  real.map Sum.inl + ∑ t : T, sheet d t

noncomputable def splitTypes (s : V → Bool) := univ.filter fun t : T => s (pin t false) ≠ s (pin t true)

omit [Fintype T] in
private theorem sheet_sum (g : AuxEdge E T d → ℤ) (t : T) (z : ℤ)
    (each : ∀ c : Fin d, g (.inr (t,c))=z) : ((sheet d t).map g).sum=d*z := by
  simp [sheet,Function.comp_def,each]

omit [Fintype T] in
private theorem sum_map (f : AuxEdge E T d → ℤ) (S : Finset T) :
    ((∑ t∈S, sheet d t).map f).sum=∑ t∈S, ((sheet d t).map f).sum := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert t S ht ih => simp [ht,ih]

private theorem sheet_total (s : V→Bool) :
    slack (system A pin d) (∑ t : T, sheet d t) s (fun _=>false) = ((splitTypes pin s).card : ℤ)*d := by
  classical
  unfold slack
  rw [sum_map]
  let value (t : T) : ℤ := if s (pin t false)≠s (pin t true) then d else 0
  calc
    _ = ∑ t : T, value t := by
      apply sum_congr rfl; intro t _
      by_cases split : s (pin t false)=s (pin t true)
      · rw [sheet_sum d _ t 0]; simp [value,split]; intro c; simp [system,score,split]
      · rw [sheet_sum d _ t 1]; simp [value,split]; intro c; simp [system,score,split]
    _ = _ := by
      unfold value splitTypes
      rw [←sum_filter]
      simp

omit [Fintype T] in
private theorem real_total (real : Multiset E) (s : V→Bool) :
    slack (system A pin d) (real.map Sum.inl) s (fun _=>false) = (RepairClasses.cut A real s).card := by
  rw [←cut_count]
  simp [slack,Multiset.map_map,Function.comp_def,system,place]

omit [Fintype T] in
private theorem real_mark (real : Multiset E) (s : V→Bool) (p : Port V P) :
    slack (system A pin d) (real.map Sum.inl) s (portMark (system A pin d) (place p)) =
      slack A real s (portMark A p) := by
  classical
  simp [slack,system,place,portMark,Multiset.map_map,Function.comp_def,Prod.ext_iff]
  rfl

omit [Fintype T] in
private theorem real_aux (real : Multiset E) (s : V→Bool) (v : V) (a : T×Bool) :
    slack (system A pin d) (real.map Sum.inl) s (portMark (system A pin d) (v,.inr a)) =
      (RepairClasses.cut A real s).card := by
  rw [←cut_count]
  simp [slack,system,place,portMark,Multiset.map_map,Function.comp_def,Prod.ext_iff]

private theorem aux_real (s : V→Bool) (p : Port V P) :
    slack (system A pin d) (∑ t : T, sheet d t) s (portMark (system A pin d) (place p)) =
      ((splitTypes pin s).card : ℤ)*d := by
  classical
  rw [←sheet_total A pin d s]
  unfold slack
  rw [sum_map,sum_map]
  apply sum_congr rfl; intro t _
  simp [sheet,Function.comp_def,system,place,portMark,Prod.ext_iff]

private theorem aux_aux (s : V→Bool) (v : V) (a : T×Bool) :
    let M := ∑ t : T, sheet (E:=E) d t
    let B := system A pin d
    slack B M s (fun _=>false) - (if a.1∈splitTypes pin s then 2*(d:ℤ) else 0) ≤
      slack B M s (portMark B (v,.inr a)) := by
  classical
  dsimp only
  unfold slack
  rw [sum_map,sum_map]
  let weight (t : T) : ℤ := if t=a.1 ∧ t∈splitTypes pin s then 2*(d:ℤ) else 0
  have delt : ∑ t : T, weight t=if a.1∈splitTypes pin s then 2*(d:ℤ) else 0 := by
    by_cases h : a.1∈splitTypes pin s <;> simp [weight,h,ite_and]
  rw [←delt,←sum_sub_distrib]
  apply sum_le_sum; intro t _
  by_cases same : t=a.1
  · subst t
    by_cases split : s (pin a.1 false)=s (pin a.1 true)
    · simp [sheet,Function.comp_def,system,score,weight,splitTypes,split]
    · have z : ∃ b : Bool, ∀ c : Fin d, portMark (system A pin d) (v,.inr a) (.inr (a.1,c))=b := by
        refine ⟨decide (((pin a.1 false,.inr (a.1,false)) : Port V (AuxPort P T))=(v,.inr a)) ||
          decide (((pin a.1 true,.inr (a.1,true)) : Port V (AuxPort P T))=(v,.inr a)),?_⟩
        intro c
        by_cases l : ((pin a.1 false,.inr (a.1,false)) : Port V (AuxPort P T))=(v,.inr a) <;>
          by_cases r : ((pin a.1 true,.inr (a.1,true)) : Port V (AuxPort P T))=(v,.inr a) <;>
          simp [portMark,system,l,r]
      obtain ⟨b,hb⟩ := z
      rw [sheet_sum d _ a.1 1 (fun _ => by simp [system,score,split])]
      rw [sheet_sum d _ a.1 (if b then -1 else 1) (fun c => by rw [hb]; simp [system,score,split])]
      cases b <;> simp [weight,splitTypes,split]
      all_goals omega
  · simp [sheet,Function.comp_def,system,portMark,Prod.ext_iff,weight,same]

/-- One cut of the augmented graph. The two inputs from the boundary
theorem are the odd-cut lower bound and the even-cut vertex bound. -/
theorem valid (real : Multiset E) (target : (V→Bool)→ℕ)
    (types : ∀ s, (splitTypes pin s).card%2=target s%2)
    (degrees : ∀ s, (RepairClasses.cut A real s).card%2=(d*target s)%2)
    (maxDegree : ∀ s p, ((RepairClasses.cut A real s).filter (Hits A p)).card≤d)
    (odd : ∀ s, target s%2=1 → d≤(RepairClasses.cut A real s).card)
    (even : ∀ s, target s%2=0 → ∀ p,
      2*((RepairClasses.cut A real s).filter (Hits A p)).card≤(RepairClasses.cut A real s).card) :
    EvenCuts (system A pin d) (full (T:=T) d real) ∧ Admissible (system A pin d) (full (T:=T) d real) := by
  classical
  have add (b c : Multiset (AuxEdge E T d)) (s : V→Bool) (f) :
      slack (system A pin d) (b+c) s f=slack (system A pin d) b s f+slack (system A pin d) c s f := by simp [slack]
  constructor
  · intro s
    rw [full,add,real_total,sheet_total]
    have equiv : ((splitTypes pin s).card*d)%2=(d*target s)%2 := by
      rw [Nat.mul_comm,Nat.mul_mod,(types s),←Nat.mul_mod]
    have h := degrees s
    have sumEven : Even ((RepairClasses.cut A real s).card+(splitTypes pin s).card*d) := by
      rw [Nat.even_iff]; omega
    exact_mod_cast sumEven
  · intro s p
    let a := (splitTypes pin s).card
    let n := (RepairClasses.cut A real s).card
    have h₀ : a=0 → target s%2=0 := by have h := types s; change a%2=_ at h; omega
    have h₁ : a=1 → d≤n := fun h => odd s (by have t := types s; change a%2=_ at t; omega)
    have large (pos : 0<a) : 2*(d:ℤ)≤n+(a:ℤ)*d := by
      by_cases h : a=1
      · have k := h₁ h; rw [h]; push_cast; omega
      · have k : (2:ℤ)≤a := by exact_mod_cast (by omega : 2≤a)
        have bound := mul_le_mul_of_nonneg_right k (Int.natCast_nonneg d)
        omega
    obtain ⟨v,b|b⟩ := p
    · change 0≤slack (system A pin d) (full d real) s (portMark _ (place (v,b)))
      rw [full,add,real_mark,aux_real,cut_score]
      change 0≤(n:ℤ)-2*(((RepairClasses.cut A real s).filter (Hits A (v,b))).card:ℤ)+(a:ℤ)*d
      by_cases h : a=0
      · have deg := even s (h₀ h) (v,b); change _≤n at deg; rw [h]; simp; omega
      · have big := large (by omega); have deg := maxDegree s (v,b); omega
    · rw [full,add,real_aux]
      have aux := aux_aux A pin d s v b
      dsimp only at aux
      rw [sheet_total] at aux
      change 0≤(n:ℤ)+_
      by_cases split : b.1∈splitTypes pin s
      · simp only [split,ite_true] at aux
        have pos : 0<a := card_pos.mpr ⟨_,split⟩
        have big := large pos
        change (a:ℤ)*d-_≤_ at aux; omega
      · simp only [split,ite_false] at aux
        have ge : 0≤((splitTypes pin s).card:ℤ)*d := by positivity
        omega

end Overfull.BoundaryAugment
