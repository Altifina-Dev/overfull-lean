import Overfull.BoundaryParitySwitch
import Overfull.BalancePaletteCounts

/-! The last parity switches and the size bound of §4.2, Step 7, on proper
colourings of a finite simple graph. -/

namespace Overfull.BoundaryParity

open Finset SimpleGraph PaletteBounds BalancePaletteCounts KempeSelection
open scoped Classical

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    {J : SimpleGraph V} [DecidableRel J.Adj] {d : ℕ}

noncomputable def partDefect (P : L → Finset V) (target : L → Bit) (f : J.lineGraph.Coloring (Fin d))
    (i : L) (c : Fin d) : Bit := (covered f (Function.Embedding.refl V) (P i) c:Bit) - target i

omit [Fintype L] [DecidableEq L] in
private theorem coverage_union (P : L → Finset V) (apart : ∀ i j, i≠j → Disjoint (P i) (P j))
    (f : J.lineGraph.Coloring (Fin d)) (I : Finset L) (c : Fin d) :
    covered f (Function.Embedding.refl V) (I.biUnion P) c =
      ∑ i ∈ I, covered f (Function.Embedding.refl V) (P i) c := by
  unfold covered
  let pred (v : V) := v ∈ endpoints f c
  have eq : (I.biUnion P).filter pred = I.biUnion (fun i => (P i).filter pred) := by
    ext v
    simp only [mem_biUnion,mem_filter]
    grind
  rw [show ((I.biUnion P).filter (fun v => (Function.Embedding.refl V) v ∈ endpoints f c)) =
    I.biUnion (fun i => (P i).filter pred) from eq,
    card_biUnion (fun i _ j _ ij => (apart i j ij).mono (filter_subset ..) (filter_subset ..))]
  rfl

/-- A proper colouring correct on each combined part can be corrected on
all its original parts. The row congruence uses the graph's degree sum and
the column congruence uses actual vertices covered by the initial colour. -/
theorem fix_coloring (P : L → Finset V) (apart : ∀ i j, i≠j → Disjoint (P i) (P j))
    (target : L → Bit) (G : SimpleGraph L) (root : L → L)
    (fixed : ∀ i, root (root i)=root i) (connected : ∀ i, G.Reachable i (root i))
    (localStep : ∀ (f : J.lineGraph.Coloring (Fin d)) {x y}, G.Adj x y → ∀ {a b : Fin d}, a≠b →
      ∃ g, Switch (partDefect P target) f g x y a b)
    (f : J.lineGraph.Coloring (Fin d))
    (row : ∀ i, ((∑ v ∈ P i, J.degree v:ℕ):Bit) = d*target i)
    (combined : ∀ j c,
      (covered f (Function.Embedding.refl V) ((univ.filter (fun i => root i=j)).biUnion P) c:Bit) =
        ∑ i ∈ univ.filter (fun i => root i=j), target i) :
    ∃ g : J.lineGraph.Coloring (Fin d), ∀ i c,
      (covered g (Function.Embedding.refl V) (P i) c:Bit) = target i := by
  have rows (i : L) : ∑ c, partDefect P target f i c=0 := by
    simp only [partDefect,sum_sub_distrib,←Nat.cast_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [covered_degree_sum]
    exact sub_eq_zero.mpr (row i)
  have columns (j : L) (c : Fin d) : ∑ i ∈ univ.filter (fun i => root i=j), partDefect P target f i c=0 := by
    simp only [partDefect,sum_sub_distrib,←Nat.cast_sum]
    rw [←coverage_union P apart]
    exact sub_eq_zero.mpr (combined j c)
  obtain ⟨g,hg⟩ := fix_parts (partDefect P target) G root fixed connected localStep f rows columns
  exact ⟨g,fun i c => sub_eq_zero.mp (hg i c)⟩

/-- Unsigned balancing preserves the restored original parities and gives the
per-colour bound used for Hall restoration of private ends. -/
theorem balance_for_restoration (f : J.lineGraph.Coloring (Fin d)) (U : Finset V)
    (lab : V → Option L) (exceptional : ∀ v, lab v=none ↔ v∈U)
    (saturated : ∀ v ∈ U, ∀ c, hit f v c) (target : L → ℤ)
    (correct : ∀ i c, Even (partScore f c lab (some i) (fun _ => true) - target i))
    {α : ℝ} (positive : 0<d) (small : (J.edgeFinset.card:ℝ) ≤ α*d^2) :
    ∃ g : J.lineGraph.Coloring (Fin d), (∀ v ∈ U, ∀ c, hit g v c) ∧
      (∀ i c, Even (partScore g c lab (some i) (fun _ => true) - target i)) ∧
      (∀ c, ((colorClass g c).card:ℝ) ≤ α*d + Fintype.card L) := by
  have common (i : L) (a b : Fin d) : Even (partScore f a lab (some i) (fun _ => true) -
      partScore f b lab (some i) (fun _ => true)) := by
    obtain ⟨x,hx⟩ := correct i a
    obtain ⟨y,hy⟩ := correct i b
    exact ⟨x-y,by omega⟩
  obtain ⟨g,sat,parity,_,spread⟩ := manuscript_signed_balancing f U lab exceptional (fun _ => true)
    ∅ target saturated common (by simp) (by simp)
  refine ⟨g,sat,?_,?_⟩
  · intro i c
    obtain ⟨x,hx⟩ := parity i c
    obtain ⟨y,hy⟩ := correct i c
    exact ⟨x+y,by omega⟩
  · intro c
    have classes : (∑ j, (colorClass g j).card) = J.edgeFinset.card := by
      have h := sum_fiberwise (univ : Finset J.edgeSet) (fun e => g e) (fun _ => (1:ℕ))
      simpa only [colorClass,sum_const,smul_eq_mul,mul_one,card_univ,card_edgeSet] using h
    have h := sum_le_sum (s := univ) (fun j _ => spread c j)
    simp only [card_empty,add_zero,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,classes] at h
    have bound : (d:ℝ)*(colorClass g c).card ≤ J.edgeFinset.card+(d:ℝ)*Fintype.card L := by exact_mod_cast h
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<d by exact_mod_cast positive)
    nlinarith only [small,bound]

end Overfull.BoundaryParity
