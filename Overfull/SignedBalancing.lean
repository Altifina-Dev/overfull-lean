import Overfull.BoundedColorSwitch

/-! The signed balancing lemma of Section 3.1, including the uniform
bound on the difference between two class sizes. -/

namespace Overfull.KempeSelection
open Finset SimpleGraph PaletteBounds
open scoped Classical

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

private theorem squares_decrease {C : Type*} [Fintype C] [DecidableEq C]
    (n m : C → ℕ) {a b : C} (ab : a ≠ b) (q : ℕ) (pos : 0 < q)
    (large : n b + q < n a) (left : m a + q = n a) (right : m b = n b + q)
    (other : ∀ c, c ≠ a → c ≠ b → m c = n c) : ∑ c, (m c)^2 < ∑ c, (n c)^2 := by
  let rest := (univ.erase a).erase b
  have split (f : C → ℕ) : ∑ c, (f c)^2 = (∑ c ∈ rest, (f c)^2) + (f b)^2 + (f a)^2 := by
    rw [← sum_erase_add (s := univ) (f := fun c => (f c)^2) (mem_univ a),
      ← sum_erase_add (s := univ.erase a) (f := fun c => (f c)^2) (mem_erase.mpr ⟨ab.symm,mem_univ b⟩)]
  have keep : (∑ c ∈ rest, (m c)^2) = ∑ c ∈ rest, (n c)^2 := by
    apply sum_congr rfl
    intro c hc
    obtain ⟨cb,atA⟩ := mem_erase.mp hc
    rw [other c (mem_erase.mp atA).1 cb]
  rw [split,split,keep,right,← left]
  have diff : n b < m a := by omega
  have strict := Nat.mul_lt_mul_of_pos_left diff pos
  nlinarith

/-- All parts outside `real` consist of exceptional vertices covered by
every colour. They may be represented by a common dummy label and cost
nothing in the class-size bound. -/
theorem signed_balancing (f : G.lineGraph.Coloring (Fin d)) (lab : V → L) (side : V → Bool)
    (real signed : Finset L) (goal : L → ℤ)
    (saturated : ∀ v, lab v ∉ real → ∀ c, hit f v c)
    (common : ∀ l a b, Even (partScore f a lab l (fun _ => true) - partScore f b lab l (fun _ => true)))
    (congruent : ∀ l ∈ signed, ∀ c, Even (partScore f c lab l side - goal l))
    (mean : ∀ l ∈ signed, ∑ c, partScore f c lab l side = (d : ℤ)*goal l) :
    ∃ g : G.lineGraph.Coloring (Fin d), BalancePreserved f g lab ∧
      (∀ l ∈ signed, ∀ c, partScore g c lab l side = goal l) ∧
      ∀ a b, (colorClass g a).card ≤ (colorClass g b).card + (real.card + signed.card) := by
  obtain ⟨g₀,start,fixed⟩ := exact_signed_parts f lab side signed goal common congruent (by simpa using mean)
  let cost (g : G.lineGraph.Coloring (Fin d)) := ∑ c, (colorClass g c).card ^ 2
  suffices ∀ k (g : G.lineGraph.Coloring (Fin d)), cost g=k → BalancePreserved f g lab →
      (∀ l ∈ signed, ∀ c, partScore g c lab l side=goal l) →
      ∃ h : G.lineGraph.Coloring (Fin d), BalancePreserved f h lab ∧
        (∀ l ∈ signed, ∀ c, partScore h c lab l side=goal l) ∧
        ∀ a b, (colorClass h a).card ≤ (colorClass h b).card + (real.card+signed.card) from
    this _ g₀ rfl start fixed
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro g hk old exactAt
    by_cases done : ∀ a b, (colorClass g a).card ≤ (colorClass g b).card + (real.card+signed.card)
    · exact ⟨g,old,exactAt,done⟩
    push Not at done
    obtain ⟨a,b,large⟩ := done
    have neq : a ≠ b := by rintro rfl; omega
    have parity (l : L) : Even (partScore g a lab l (fun _ => true) - partScore g b lab l (fun _ => true)) := by
      obtain ⟨i,hi⟩ := old.parity l a
      obtain ⟨j,hj⟩ := old.parity l b
      obtain ⟨p,hp⟩ := common l a b
      exact ⟨i-j+p,by omega⟩
    obtain ⟨g',q,pos,cap,left,right,other,change,agree⟩ := bounded_color_switch g (a := a) (b := b)
      lab side real signed (fun v hv => old.saturated v (saturated v hv)) parity
      (fun l hl => (exactAt l hl a).trans (exactAt l hl b).symm) (by omega)
    have dec := squares_decrease (fun c => (colorClass g c).card) (fun c => (colorClass g' c).card)
      neq q pos (by omega) left right other
    apply ih _ (dec.trans_eq hk) g' rfl
    · refine ⟨fun v hv => change.saturated v (old.saturated v hv),?_⟩
      intro l c
      obtain ⟨i,hi⟩ := old.parity l c
      obtain ⟨j,hj⟩ := change.parity l c
      exact ⟨i+j,by omega⟩
    · exact fun l hl c => (agree l hl c).trans (exactAt l hl c)

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype L] in
/-- The signed score counts covered vertices on the positive side minus
covered vertices on the negative side. -/
theorem partScore_eq_cards (f : G.lineGraph.Coloring (Fin d)) (c : Fin d) (lab : V → L)
    (l : L) (side : V → Bool) :
    partScore f c lab l side =
      ((univ.filter (fun v => hit f v c ∧ lab v=l ∧ side v=true)).card : ℤ) -
       (univ.filter (fun v => hit f v c ∧ lab v=l ∧ side v=false)).card := by
  simp only [partScore,weightedCoverage,sum_filter]
  rw [← sum_boole,← sum_boole,← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  by_cases hc : hit f v c <;> by_cases hl : lab v=l <;> cases hv : side v <;>
    simp [hc,hl,hv,sideWeight]

/-- The partition of the vertices outside `U` is encoded by the nonempty
labels of an optional assignment. The sharp bound is the number of parts
plus the number of signed parts, i.e. twice the signed count plus the
unsigned count. This includes the case of no parts. -/
theorem manuscript_signed_balancing (f : G.lineGraph.Coloring (Fin d)) (U : Finset V)
    (lab : V → Option L) (exceptional : ∀ v, lab v = none ↔ v ∈ U)
    (side : V → Bool) (signed : Finset L) (goal : L → ℤ)
    (saturated : ∀ v ∈ U, ∀ c, hit f v c)
    (common : ∀ l a b, Even (partScore f a lab (some l) (fun _ => true) -
      partScore f b lab (some l) (fun _ => true)))
    (congruent : ∀ l ∈ signed, ∀ c, Even (partScore f c lab (some l) side - goal l))
    (mean : ∀ l ∈ signed, ∑ c, partScore f c lab (some l) side = (d : ℤ) * goal l) :
    ∃ g : G.lineGraph.Coloring (Fin d),
      (∀ v ∈ U, ∀ c, hit g v c) ∧
      (∀ l c, Even (partScore g c lab (some l) (fun _ => true) - partScore f c lab (some l) (fun _ => true))) ∧
      (∀ l ∈ signed, ∀ c, partScore g c lab (some l) side = goal l) ∧
      ∀ a b, (colorClass g a).card ≤ (colorClass g b).card + (Fintype.card L + signed.card) := by
  let emb : L ↪ Option L := ⟨some,fun _ _ => Option.some.inj⟩
  let real := (univ : Finset L).map emb
  let signed' := signed.map emb
  let goal' : Option L → ℤ := Option.elim' 0 goal
  have atNone v (hv : lab v ∉ real) : lab v=none := by
    cases e : lab v with
    | none => rfl
    | some l => exact (hv (mem_map.mpr ⟨l,mem_univ _,e.symm⟩)).elim
  have common' (j : Option L) (a b : Fin d) :
      Even (partScore f a lab j (fun _ => true) - partScore f b lab j (fun _ => true)) := by
    cases j with
    | some l => exact common l a b
    | none =>
      have same : partScore f a lab none (fun _ => true) = partScore f b lab none (fun _ => true) := by
        simp only [partScore,weightedCoverage,sum_filter]
        apply sum_congr rfl
        intro v _
        by_cases e : lab v=none
        · have h := saturated v ((exceptional v).mp e)
          simp [h a,h b]
        · simp [e]
      rw [same,sub_self]; exact ⟨0,rfl⟩
  obtain ⟨g,pres,fix,bound⟩ := signed_balancing f lab side real signed' goal'
    (fun v hv => saturated v ((exceptional v).mp (atNone v hv))) common'
    (by rintro j hj; obtain ⟨l,hl,rfl⟩ := mem_map.mp hj; exact congruent l hl)
    (by rintro j hj; obtain ⟨l,hl,rfl⟩ := mem_map.mp hj; exact mean l hl)
  refine ⟨g,fun v hv => pres.saturated v (saturated v hv),fun l c => pres.parity (some l) c,
    fun l hl => fix (some l) (mem_map.mpr ⟨l,hl,rfl⟩),?_⟩
  simpa only [real,signed',card_map,card_univ] using bound

end Overfull.KempeSelection
