import Overfull.SignedCorrection

/-! Simultaneous realization of all signed targets in the first stage of
Section 3.1. Each switch reduces the total positive excess at its target. -/

namespace Overfull.KempeSelection
open Finset SimpleGraph
open scoped Classical

variable {V C L : Type*} [DecidableEq V] [DecidableEq C] [DecidableEq L]
    [Fintype V] [Fintype C] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem part_total (f g : G.lineGraph.Coloring C) (lab : V → L) (l : L) (side : V → Bool) :
    (∑ c, partScore f c lab l side) = ∑ c, partScore g c lab l side := by
  have eq (h : G.lineGraph.Coloring C) : (∑ c, partScore h c lab l side) =
      ∑ r : G.Dart, if lab r.fst=l then sideWeight side r.fst else 0 := by
    simp only [partScore,coverage_eq_dart_sum]
    rw [sum_comm]
    simp
  exact (eq f).trans (eq g).symm

omit [DecidableEq V] [DecidableEq C] [Fintype C] [DecidableRel G.Adj] in
private theorem score_parity (f : G.lineGraph.Coloring C) (lab : V → L) (l : L)
    (c : C) (side : V → Bool) :
    Even (partScore f c lab l side - partScore f c lab l (fun _ => true)) := by
  let F := univ.filter (fun v => hit f v c)
  refine ⟨∑ v ∈ F, if lab v=l ∧ side v=false then (-1 : ℤ) else 0,?_⟩
  unfold partScore weightedCoverage
  rw [← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases loc : lab v=l <;> cases hs : side v <;> simp [sideWeight,loc,hs]

structure BalancePreserved (f g : G.lineGraph.Coloring C) (lab : V → L) : Prop where
  saturated : ∀ v, (∀ c, hit f v c) → ∀ c, hit g v c
  parity : ∀ l c, Even (partScore g c lab l (fun _ => true) - partScore f c lab l (fun _ => true))

omit [DecidableEq C] in
private theorem mean_witnesses {s : C → ℤ} {d : ℤ} (mean : ∑ c, s c = (Fintype.card C : ℤ)*d)
    (bad : ∃ c, s c ≠ d) : (∃ a, d < s a) ∧ ∃ b, s b < d := by
  obtain ⟨x,ne⟩ := bad
  have eq : (∑ c, s c) = ∑ _c : C, d := by simpa using mean
  constructor
  · by_contra! le
    have strict := sum_lt_sum (s := (univ : Finset C)) (fun c _ => le c)
      ⟨x,mem_univ _,lt_of_le_of_ne (le x) ne⟩
    exact strict.ne eq
  · by_contra! le
    have strict := sum_lt_sum (s := (univ : Finset C)) (fun c _ => le c)
      ⟨x,mem_univ _,lt_of_le_of_ne (le x) ne.symm⟩
    exact strict.ne eq.symm

private theorem extend_exact (seed g₀ : G.lineGraph.Coloring C) (lab : V → L)
    (side : V → Bool) (T : Finset L) (t : L) (goal : L → ℤ)
    (common : ∀ l a b, Even (partScore seed a lab l (fun _ => true) - partScore seed b lab l (fun _ => true)))
    (congruent : ∀ c, Even (partScore seed c lab t side - goal t))
    (mean : ∑ c, partScore seed c lab t side = (Fintype.card C : ℤ) * goal t)
    (start : BalancePreserved seed g₀ lab) (fixed : ∀ l ∈ T, ∀ c, partScore g₀ c lab l side = goal l) :
    ∃ g : G.lineGraph.Coloring C, BalancePreserved seed g lab ∧
      ∀ l ∈ insert t T, ∀ c, partScore g c lab l side = goal l := by
  let excess (g : G.lineGraph.Coloring C) := ∑ c, (partScore g c lab t side - goal t).toNat
  suffices ∀ k (g : G.lineGraph.Coloring C), excess g=k → BalancePreserved seed g lab →
      (∀ l ∈ T, ∀ c, partScore g c lab l side = goal l) →
      ∃ h : G.lineGraph.Coloring C, BalancePreserved seed h lab ∧
        ∀ l ∈ insert t T, ∀ c, partScore h c lab l side = goal l from
    this _ g₀ rfl start fixed
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro g hk old earlier
    by_cases done : ∀ c, partScore g c lab t side = goal t
    · refine ⟨g,old,?_⟩
      intro l hl
      rcases mem_insert.mp hl with rfl|hl
      · exact done
      · exact earlier l hl
    push Not at done
    have average := (part_total g seed lab t side).trans mean
    obtain ⟨⟨a,high⟩,⟨b,low⟩⟩ := mean_witnesses average done
    have ab : a ≠ b := fun h => (h ▸ high).not_gt low
    have parity (l : L) : Even (partScore g a lab l (fun _ => true) - partScore g b lab l (fun _ => true)) := by
      obtain ⟨i,hi⟩ := old.parity l a
      obtain ⟨j,hj⟩ := old.parity l b
      obtain ⟨p,hp⟩ := common l a b
      exact ⟨i-j+p,by omega⟩
    have congr (c : C) : Even (partScore g c lab t side - goal t) := by
      obtain ⟨i,hi⟩ := old.parity t c
      obtain ⟨j,hj⟩ := score_parity seed lab t c side
      obtain ⟨p,hp⟩ := score_parity g lab t c side
      obtain ⟨q,hq⟩ := congruent c
      exact ⟨i-j+p+q,by omega⟩
    obtain ⟨g',atT,kept,newPar,saturated,other⟩ := native_correction g ab lab side t
      (fun l => l ∈ insert t T) (mem_insert_self ..) parity
      (fun l hl ne => (earlier l ((mem_insert.mp hl).resolve_left ne) a).trans
        (earlier l ((mem_insert.mp hl).resolve_left ne) b).symm) (low.trans high)
    have improve : excess g' < excess g := by
      obtain ⟨i,hi⟩ := congr a
      obtain ⟨j,hj⟩ := congr b
      have ha : (partScore g' a lab t side - goal t).toNat < (partScore g a lab t side - goal t).toNat := by omega
      have hb : (partScore g' b lab t side - goal t).toNat ≤ (partScore g b lab t side - goal t).toNat := by omega
      apply sum_lt_sum _ ⟨a,mem_univ _,ha⟩
      intro c _
      by_cases ca : c=a
      · exact ca ▸ ha.le
      by_cases cb : c=b
      · exact cb ▸ hb
      · rw [other c ca cb t]
    apply ih (excess g') (improve.trans_eq hk) g' rfl
    · refine ⟨fun v hv => saturated v (old.saturated v hv),?_⟩
      intro l c
      obtain ⟨i,hi⟩ := old.parity l c
      obtain ⟨j,hj⟩ := newPar l c
      exact ⟨i+j,by omega⟩
    · intro l hl c
      by_cases lt : l=t
      · subst l
        exact (high.ne' (earlier t hl a)).elim
      · exact (kept l (mem_insert_of_mem hl) lt c).trans (earlier l hl c)

/-- A proper colouring meeting the signed parity and total constraints can
simultaneously attain the prescribed signed difference of every colour at
every designated part. The original part parities and saturated vertices
are preserved. The final class-size minimization is a separate conclusion. -/
theorem exact_signed_parts (f : G.lineGraph.Coloring C) (lab : V → L) (side : V → Bool)
    (signed : Finset L) (goal : L → ℤ)
    (common : ∀ l a b, Even (partScore f a lab l (fun _ => true) - partScore f b lab l (fun _ => true)))
    (congruent : ∀ l ∈ signed, ∀ c, Even (partScore f c lab l side - goal l))
    (mean : ∀ l ∈ signed, ∑ c, partScore f c lab l side = (Fintype.card C : ℤ) * goal l) :
    ∃ g : G.lineGraph.Coloring C, BalancePreserved f g lab ∧
      ∀ l ∈ signed, ∀ c, partScore g c lab l side = goal l := by
  suffices ∀ T : Finset L, T ⊆ signed → ∃ g : G.lineGraph.Coloring C, BalancePreserved f g lab ∧
      ∀ l ∈ T, ∀ c, partScore g c lab l side = goal l from this signed subset_rfl
  intro T
  induction T using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨f,⟨fun _ hv => hv,fun _ _ => ⟨0,by simp⟩⟩,by simp⟩
  | insert t T _ ih =>
    intro sub
    obtain ⟨g,old,fixed⟩ := ih (fun _ hl => sub (mem_insert_of_mem hl))
    exact extend_exact f g lab side T t goal common (congruent t (sub (mem_insert_self ..)))
      (mean t (sub (mem_insert_self ..))) old fixed

end Overfull.KempeSelection
