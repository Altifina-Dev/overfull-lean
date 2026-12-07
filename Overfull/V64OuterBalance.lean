import Overfull.V64OuterColoring
import Overfull.V64Balance

/-! Second step of the coloring alternative in the proof of Theorem 6.1:
Lemma 2.1 is applied to the coloring of `J'`, with the cores as partition
sets and the targets `|A_i| - |B_i|` on the bipartite cores. -/

namespace Overfull.V64

open Finset
open scoped Classical

namespace CoreLabels

variable {V E : Type} [Fintype V] [Fintype E] {k : ℕ} (c : CoreLabels V k) (G : Multigraph V E)

/-- The balanced coloring of `J'`: every color still covers the exceptional
set and misses an even number of vertices of each core, it misses equally
many vertices in the two parts of each bipartite core, and two color
classes differ in size by at most the number of cores plus the number of
bipartite cores. -/
structure BalancedOuter (D : ℕ) (col : E → Fin D) : Prop where
  proper : G.ProperOn (c.outerCopies G) col
  saturated : ∀ v, c.part v = none → ∀ a, ∃ e ∈ c.outerCopies G, G.Incident v e ∧ col e = a
  parity : ∀ i a, Even (univ.filter fun v => c.part v = some i ∧
    ¬ ∃ e ∈ c.outerCopies G, G.Incident v e ∧ col e = a).card
  sides : ∀ i, c.bip i = true → ∀ a,
    (univ.filter fun v => c.part v = some i ∧ (c.side v = true ∧
      ¬ ∃ e ∈ c.outerCopies G, G.Incident v e ∧ col e = a)).card =
    (univ.filter fun v => c.part v = some i ∧ (c.side v = false ∧
      ¬ ∃ e ∈ c.outerCopies G, G.Incident v e ∧ col e = a)).card
  sizes : ∀ a b, ((c.outerCopies G).filter fun e => col e = a).card ≤
    ((c.outerCopies G).filter fun e => col e = b).card +
      (k + (univ.filter fun i => c.bip i = true).card)

omit [Fintype V] in
/-- In a bipartite core every copy of `H_V` has exactly one end in each part. -/
private theorem one_end_on_side {i : Fin k} (bip : c.bip i = true) (s : Bool) {e : E}
    (he : e ∈ c.coreCopies G i) :
    ∃ x, G.Incident x e ∧ c.part x = some i ∧ c.side x = s ∧
      ∀ y, G.Incident y e → c.side y = s → y = x := by
  obtain ⟨p1,p2,differ⟩ := (c.mem_coreCopies G).mp he
  have ne := differ bip
  by_cases h : c.side (G.ends e).1 = s
  · refine ⟨(G.ends e).1,Or.inl rfl,p1,h,?_⟩
    rintro y (rfl | rfl) hy
    · rfl
    · exact (ne (h.trans hy.symm)).elim
  · have other : c.side (G.ends e).2 = s := by
      cases s <;> cases h1 : c.side (G.ends e).1 <;> cases h2 : c.side (G.ends e).2 <;> simp_all
    refine ⟨(G.ends e).2,Or.inr rfl,p2,other,?_⟩
    rintro y (rfl | rfl) hy
    · exact (h hy).elim
    · rfl

/-- Summing the degrees in `H_V` over one part of a bipartite core counts
every copy of `H_V` once. -/
private theorem sum_coreDegree_side {i : Fin k} (bip : c.bip i = true) (s : Bool) :
    ∑ v ∈ univ.filter (fun v => c.part v = some i ∧ c.side v = s),
      ((c.coreCopies G i).filter (G.Incident v)).card = (c.coreCopies G i).card := by
  have swap : ∑ v ∈ univ.filter (fun v => c.part v = some i ∧ c.side v = s),
      ((c.coreCopies G i).filter (G.Incident v)).card =
      ∑ e ∈ c.coreCopies G i,
        ((univ.filter (fun v => c.part v = some i ∧ c.side v = s)).filter
          (fun v => G.Incident v e)).card := by
    simp only [card_filter]
    exact sum_comm
  rw [swap]
  have one (e : E) (he : e ∈ c.coreCopies G i) :
      ((univ.filter (fun v => c.part v = some i ∧ c.side v = s)).filter
        (fun v => G.Incident v e)).card = 1 := by
    obtain ⟨x,inc,px,sx,unique⟩ := c.one_end_on_side G bip s he
    rw [card_eq_one]
    refine ⟨x,?_⟩
    ext y
    rw [mem_filter,mem_filter,mem_singleton]
    constructor
    · rintro ⟨⟨_,_,sy⟩,incy⟩
      exact unique y incy sy
    · rintro rfl
      exact ⟨⟨mem_univ _,px,sx⟩,inc⟩
  rw [sum_congr rfl one]
  simp

/-- Lemma 2.1 applied to the coloring of `J'`. -/
theorem exists_balancedOuter {D : ℕ} (reg : G.Regular D) {col : E → Fin D}
    (start : c.OuterColoring G D col) : ∃ col' : E → Fin D, c.BalancedOuter G D col' := by
  let O := c.outerCopies G
  let H : Multigraph V O := G.onEdges O
  let f : Kempe.Coloring H (Fin D) := ⟨fun e => col e.val,by
    intro v e e' he he' same
    exact Subtype.ext (start.proper e.property e'.property he he' same)⟩
  have hitIff (g : Kempe.Coloring H (Fin D)) (t : E → Fin D) (agree : ∀ e : O, t e.val = g e)
      (v : V) (a : Fin D) : Kempe.hit g v a ↔ ∃ e ∈ O, G.Incident v e ∧ t e = a := by
    constructor
    · rintro ⟨e,inc,color⟩
      exact ⟨e.val,e.property,inc,(agree e).trans color⟩
    · rintro ⟨e,he,inc,color⟩
      exact ⟨⟨e,he⟩,inc,(agree ⟨e,he⟩).symm.trans color⟩
  have hitF := hitIff f col (fun _ => rfl)
  let A (i : Fin k) : Finset V := univ.filter fun v => c.part v = some i ∧ c.side v = true
  let B (i : Fin k) : Finset V := univ.filter fun v => c.part v = some i ∧ c.side v = false
  let U : Finset V := univ.filter fun v => c.part v = none
  let signed : Finset (Fin k) := univ.filter fun i => c.bip i = true
  let goal (i : Fin k) : ℤ := ((A i).card : ℤ) - (B i).card
  -- counts of covered and missed vertices of one core
  let cov (g : Kempe.Coloring H (Fin D)) (a : Fin D) (i : Fin k) : Finset V :=
    univ.filter fun v => Kempe.hit g v a ∧ c.part v = some i
  let covS (g : Kempe.Coloring H (Fin D)) (a : Fin D) (i : Fin k) (s : Bool) : Finset V :=
    univ.filter fun v => Kempe.hit g v a ∧ c.part v = some i ∧ c.side v = s
  let missS (g : Kempe.Coloring H (Fin D)) (a : Fin D) (i : Fin k) (s : Bool) : Finset V :=
    univ.filter fun v => c.part v = some i ∧ (c.side v = s ∧ ¬ Kempe.hit g v a)
  let miss (g : Kempe.Coloring H (Fin D)) (a : Fin D) (i : Fin k) : Finset V :=
    univ.filter fun v => c.part v = some i ∧ ¬ Kempe.hit g v a
  have plain (g : Kempe.Coloring H (Fin D)) (a : Fin D) (i : Fin k) :
      Kempe.partScore g a c.part (some i) (fun _ => true) = ((cov g a i).card : ℤ) := by
    unfold Kempe.partScore Kempe.weightedCoverage
    have weight (v : V) : Kempe.sideWeight (fun _ : V => true) v = 1 := by
      simp [Kempe.sideWeight]
    simp only [weight]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact congrArg (fun S : Finset V => (S.card : ℤ)) (by
      ext v
      simp only [cov,mem_filter,mem_univ,true_and])
  have signedScore (g : Kempe.Coloring H (Fin D)) (a : Fin D) (i : Fin k) :
      Kempe.partScore g a c.part (some i) c.side =
        ((covS g a i true).card : ℤ) - (covS g a i false).card := by
    refine (Kempe.partScore_eq_cards g a c.part (some i) c.side).trans ?_
    congr 1 <;> congr 1 <;> congr 1 <;>
    · ext v
      simp only [covS,mem_filter,mem_univ,true_and]
  have sideSplit (g : Kempe.Coloring H (Fin D)) (a : Fin D) (i : Fin k) (s : Bool) :
      (covS g a i s).card + (missS g a i s).card =
        (univ.filter fun v => c.part v = some i ∧ c.side v = s).card := by
    have h := card_filter_add_card_filter_not
      (s := univ.filter fun v => c.part v = some i ∧ c.side v = s) (fun v => Kempe.hit g v a)
    have e1 : (univ.filter fun v => c.part v = some i ∧ c.side v = s).filter
        (fun v => Kempe.hit g v a) = covS g a i s := by
      ext v
      simp only [covS,mem_filter,mem_univ,true_and]
      tauto
    have e2 : (univ.filter fun v => c.part v = some i ∧ c.side v = s).filter
        (fun v => ¬ Kempe.hit g v a) = missS g a i s := by
      ext v
      simp only [missS,mem_filter,mem_univ,true_and]
      tauto
    rw [e1,e2] at h
    exact h
  have coreSplit (g : Kempe.Coloring H (Fin D)) (a : Fin D) (i : Fin k) :
      (cov g a i).card + (miss g a i).card = (univ.filter fun v => c.part v = some i).card := by
    have h := card_filter_add_card_filter_not
      (s := univ.filter fun v => c.part v = some i) (fun v => Kempe.hit g v a)
    have e1 : (univ.filter fun v => c.part v = some i).filter
        (fun v => Kempe.hit g v a) = cov g a i := by
      ext v
      simp only [cov,mem_filter,mem_univ,true_and]
      tauto
    have e2 : (univ.filter fun v => c.part v = some i).filter
        (fun v => ¬ Kempe.hit g v a) = miss g a i := by
      ext v
      simp only [miss,mem_filter,mem_univ,true_and]
    rw [e1,e2] at h
    exact h
  have covSplit (g : Kempe.Coloring H (Fin D)) (a : Fin D) (i : Fin k) :
      (covS g a i true).card + (covS g a i false).card = (cov g a i).card := by
    have h := card_filter_add_card_filter_not (s := cov g a i) (fun v => c.side v = true)
    have e1 : (cov g a i).filter (fun v => c.side v = true) = covS g a i true := by
      ext v
      simp only [cov,covS,mem_filter,mem_univ,true_and]
      tauto
    have e2 : (cov g a i).filter (fun v => ¬ c.side v = true) = covS g a i false := by
      ext v
      simp only [cov,covS,mem_filter,mem_univ,true_and,Bool.not_eq_true]
      tauto
    rw [e1,e2] at h
    exact h
  have missSplit (g : Kempe.Coloring H (Fin D)) (a : Fin D) (i : Fin k) :
      (missS g a i true).card + (missS g a i false).card = (miss g a i).card := by
    have h := card_filter_add_card_filter_not (s := miss g a i) (fun v => c.side v = true)
    have e1 : (miss g a i).filter (fun v => c.side v = true) = missS g a i true := by
      ext v
      simp only [miss,missS,mem_filter,mem_univ,true_and]
      tauto
    have e2 : (miss g a i).filter (fun v => ¬ c.side v = true) = missS g a i false := by
      ext v
      simp only [miss,missS,mem_filter,mem_univ,true_and,Bool.not_eq_true]
      tauto
    rw [e1,e2] at h
    exact h
  have missF (a : Fin D) (i : Fin k) : Even (miss f a i).card := by
    have h := start.parity i a
    have eq : miss f a i = univ.filter fun v => c.part v = some i ∧
        ¬ ∃ e ∈ c.outerCopies G, G.Incident v e ∧ col e = a := by
      ext v
      simp only [miss,mem_filter,mem_univ,true_and,hitF]
      rfl
    rw [eq]
    exact h
  have exceptional (v : V) : c.part v = none ↔ v ∈ U := by simp [U]
  have saturated (v : V) (hv : v ∈ U) (a : Fin D) : Kempe.hit f v a :=
    (hitF v a).mpr (start.saturated v (mem_filter.mp hv).2 a)
  have common (i : Fin k) (a b : Fin D) :
      Even (Kempe.partScore f a c.part (some i) (fun _ => true) -
        Kempe.partScore f b c.part (some i) (fun _ => true)) := by
    rw [plain,plain]
    obtain ⟨x,hx⟩ := missF a i
    obtain ⟨y,hy⟩ := missF b i
    have sa := coreSplit f a i
    have sb := coreSplit f b i
    exact ⟨(y:ℤ)-x,by omega⟩
  have congruent (i : Fin k) (_ : i ∈ signed) (a : Fin D) :
      Even (Kempe.partScore f a c.part (some i) c.side - goal i) := by
    rw [signedScore]
    obtain ⟨x,hx⟩ := missF a i
    have ms := missSplit f a i
    have st := sideSplit f a i true
    have sf := sideSplit f a i false
    change (covS f a i true).card + (missS f a i true).card = (A i).card at st
    change (covS f a i false).card + (missS f a i false).card = (B i).card at sf
    exact ⟨(x:ℤ)-(missS f a i true).card,by
      change ((covS f a i true).card : ℤ) - (covS f a i false).card -
        (((A i).card : ℤ) - (B i).card) = _
      omega⟩
  -- the mean condition
  have usedCard (v : V) : (univ.filter fun a => Kempe.hit f v a).card =
      (O.filter (G.Incident v)).card := by
    have image : (univ.filter fun a => Kempe.hit f v a) = (O.filter (G.Incident v)).image col := by
      ext a
      rw [mem_filter,mem_image]
      constructor
      · rintro ⟨_,h⟩
        obtain ⟨e,he,inc,color⟩ := (hitF v a).mp h
        exact ⟨e,mem_filter.mpr ⟨he,inc⟩,color⟩
      · rintro ⟨e,he,color⟩
        exact ⟨mem_univ _,(hitF v a).mpr ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2,color⟩⟩
    rw [image]
    apply card_image_of_injOn
    intro e he e' he' same
    exact start.proper (mem_filter.mp he).1 (mem_filter.mp he').1 (mem_filter.mp he).2
      (mem_filter.mp he').2 same
  have mean (i : Fin k) (hi : i ∈ signed) :
      ∑ a, Kempe.partScore f a c.part (some i) c.side = (Fintype.card (Fin D) : ℤ) * goal i := by
    have bip : c.bip i = true := (mem_filter.mp hi).2
    let w (v : V) : ℤ := if c.part v = some i then Kempe.sideWeight c.side v else 0
    have total : ∑ a, Kempe.partScore f a c.part (some i) c.side =
        ∑ v, w v * ((O.filter (G.Incident v)).card : ℤ) := by
      simp only [Kempe.partScore,Kempe.weightedCoverage,sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [← sum_filter,sum_const,nsmul_eq_mul,usedCard,mul_comm]
      congr 1
      simp only [w]
      split_ifs <;> rfl
    have onA (v : V) (hv : v ∈ A i) : w v * ((O.filter (G.Incident v)).card : ℤ) =
        (D : ℤ) - ((c.coreCopies G i).filter (G.Incident v)).card := by
      obtain ⟨_,pv,sv⟩ := mem_filter.mp hv
      have split := c.degree_split G pv
      rw [reg v] at split
      simp only [w,pv,Kempe.sideWeight,sv,ite_true]
      change (1:ℤ) * ((c.outerCopies G).filter (G.Incident v)).card = _
      omega
    have onB (v : V) (hv : v ∈ B i) : w v * ((O.filter (G.Incident v)).card : ℤ) =
        -((D : ℤ) - ((c.coreCopies G i).filter (G.Incident v)).card) := by
      obtain ⟨_,pv,sv⟩ := mem_filter.mp hv
      have split := c.degree_split G pv
      rw [reg v] at split
      simp only [w,pv,Kempe.sideWeight,sv,ite_true]
      change (if false = true then (1:ℤ) else -1) *
        ((c.outerCopies G).filter (G.Incident v)).card = _
      simp only [Bool.false_eq_true,ite_false]
      omega
    have off (v : V) (hA : v ∉ A i) (hB : v ∉ B i) :
        w v * ((O.filter (G.Incident v)).card : ℤ) = 0 := by
      have none : c.part v ≠ some i := by
        intro pv
        cases sv : c.side v
        · exact hB (mem_filter.mpr ⟨mem_univ _,pv,sv⟩)
        · exact hA (mem_filter.mpr ⟨mem_univ _,pv,sv⟩)
      simp only [w,none,ite_false,zero_mul]
    have disjointAB : Disjoint (A i) (B i) := by
      rw [disjoint_left]
      intro v hA hB
      have t := (mem_filter.mp hA).2.2
      have ff := (mem_filter.mp hB).2.2
      rw [t] at ff
      exact absurd ff (by decide)
    have restrict : ∑ v, w v * ((O.filter (G.Incident v)).card : ℤ) =
        ∑ v ∈ A i ∪ B i, w v * ((O.filter (G.Incident v)).card : ℤ) := by
      symm
      apply sum_subset (subset_univ _)
      intro v _ hv
      exact off v (fun h => hv (mem_union_left _ h)) (fun h => hv (mem_union_right _ h))
    have sumA := c.sum_coreDegree_side G bip true
    have sumB := c.sum_coreDegree_side G bip false
    rw [total,restrict,sum_union disjointAB,sum_congr rfl onA,sum_congr rfl onB,
      sum_neg_distrib,sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,Fintype.card_fin]
    simp only [nsmul_eq_mul]
    have castA : (∑ v ∈ A i, (((c.coreCopies G i).filter (G.Incident v)).card : ℤ)) =
        ((c.coreCopies G i).card : ℤ) := by
      rw [← Nat.cast_sum]
      exact congrArg Nat.cast sumA
    have castB : (∑ v ∈ B i, (((c.coreCopies G i).filter (G.Incident v)).card : ℤ)) =
        ((c.coreCopies G i).card : ℤ) := by
      rw [← Nat.cast_sum]
      exact congrArg Nat.cast sumB
    rw [castA,castB]
    change _ = (D : ℤ) * (((A i).card : ℤ) - (B i).card)
    ring
  obtain ⟨g,covers,parities,exact,sizes⟩ := Kempe.labeled_signed_balancing f U c.part
    exceptional c.side signed goal saturated common congruent mean
  let col' : E → Fin D := fun e => if h : e ∈ O then g ⟨e,h⟩ else col e
  have agree (e : O) : col' e.val = g e := by
    simp only [col',dite_eq_left e.property]
  have hitG := hitIff g col' agree
  have missG (a : Fin D) (i : Fin k) : Even (miss g a i).card := by
    have par := parities i a
    rw [plain,plain] at par
    obtain ⟨x,hx⟩ := par
    obtain ⟨y,hy⟩ := missF a i
    have sg := coreSplit g a i
    have sf := coreSplit f a i
    exact ⟨(miss g a i).card/2,by omega⟩
  refine ⟨col',?_,?_,?_,?_,?_⟩
  · intro v e e' he he' inc inc' same
    rw [agree ⟨e,he⟩,agree ⟨e',he'⟩] at same
    exact congrArg Subtype.val (g.proper (e := ⟨e,he⟩) (f := ⟨e',he'⟩) inc inc' same)
  · intro v hv a
    exact (hitG v a).mp (covers v (mem_filter.mpr ⟨mem_univ _,hv⟩) a)
  · intro i a
    have eq : (univ.filter fun v => c.part v = some i ∧
        ¬ ∃ e ∈ c.outerCopies G, G.Incident v e ∧ col' e = a) = miss g a i := by
      ext v
      simp only [miss,mem_filter,mem_univ,true_and,hitG]
      rfl
    rw [eq]
    exact missG a i
  · intro i bip a
    have eqT : (univ.filter fun v => c.part v = some i ∧ (c.side v = true ∧
        ¬ ∃ e ∈ c.outerCopies G, G.Incident v e ∧ col' e = a)) = missS g a i true := by
      ext v
      simp only [missS,mem_filter,mem_univ,true_and,hitG]
      rfl
    have eqF : (univ.filter fun v => c.part v = some i ∧ (c.side v = false ∧
        ¬ ∃ e ∈ c.outerCopies G, G.Incident v e ∧ col' e = a)) = missS g a i false := by
      ext v
      simp only [missS,mem_filter,mem_univ,true_and,hitG]
      rfl
    rw [eqT,eqF]
    have ex := exact i (mem_filter.mpr ⟨mem_univ _,bip⟩) a
    rw [signedScore] at ex
    have st := sideSplit g a i true
    have sf := sideSplit g a i false
    change (covS g a i true).card + (missS g a i true).card = (A i).card at st
    change (covS g a i false).card + (missS g a i false).card = (B i).card at sf
    change ((covS g a i true).card : ℤ) - (covS g a i false).card =
      ((A i).card : ℤ) - (B i).card at ex
    omega
  · intro a b
    have classCard (x : Fin D) : ((c.outerCopies G).filter fun e => col' e = x).card =
        (Kempe.colorClass g x).card := by
      symm
      apply card_bij (fun (e : O) _ => e.val)
      · intro e he
        exact mem_filter.mpr ⟨e.property,(agree e).trans ((Kempe.mem_colorClass g x e).mp he)⟩
      · intro e _ e' _ h
        exact Subtype.ext h
      · intro e he
        exact ⟨⟨e,(mem_filter.mp he).1⟩,(Kempe.mem_colorClass g x _).mpr
          ((agree ⟨e,(mem_filter.mp he).1⟩).symm.trans (mem_filter.mp he).2),rfl⟩
    rw [classCard,classCard]
    have bound := sizes a b
    rw [Fintype.card_fin] at bound
    exact bound

end CoreLabels

end Overfull.V64
