import Overfull.CirculationDegree
import Overfull.CirculationFrequency

/-! The fixed extension in v60, Lemma 5.2. The degree bound and the
little-o estimate are uniform in the input graph and in the remainder. -/

namespace Overfull.FormalCirculation

open Overfull.Cube Endpoints Load Parameters Finset
open scoped Classical

private theorem small_order {β ε : ℝ} (hb : 0<β) (he : 0<ε) :
    ∃ m₀ : ℕ, 1≤m₀ ∧ ∀ m : ℕ, m₀≤m → 65*(m:ℝ)^(1-β/2) ≤ ε*m := by
  let a := β/2
  have ap : 0<a := by dsimp only [a]; positivity
  let y := (65/ε)^(1/a)
  refine ⟨max 1 ⌈y⌉₊,le_max_left _ _,?_⟩
  intro m hm
  have pos : (0:ℝ)<m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hm))
  have threshold : y≤(m:ℝ) :=
    (Nat.le_ceil y).trans (by exact_mod_cast (le_max_right 1 ⌈y⌉₊).trans hm)
  have Y : y^a=65/ε := by
    dsimp only [y]
    rw [← Real.rpow_mul (by positivity),one_div_mul_cancel ap.ne',Real.rpow_one]
  have larger := Real.rpow_le_rpow (by dsimp only [y]; positivity : 0≤y) threshold ap.le
  rw [Y] at larger
  have c : 65 ≤ ε*(m:ℝ)^a := by
    simpa [mul_comm] using (div_le_iff₀ he).mp larger
  calc
    _ ≤ (ε*(m:ℝ)^a)*(m:ℝ)^(1-a) := mul_le_mul_of_nonneg_right c (Real.rpow_nonneg pos.le _)
    _ = ε*(m:ℝ) := by rw [mul_assoc,← Real.rpow_add pos]; simp

variable {E V : Type} [Fintype E] [Fintype V] {k r : ℕ}

/-- All parts of Lemma 5.2 refer to the same vertices, directed arc
copies, and family of edge sets. Original arcs keep their own identities. -/
structure Extension (tail head : E → V) (g : V → Point k) (c : E → Fin r)
    (newVertices maxDegree : ℝ) : Prop where
  order : (Fintype.card (Point k ⊕ Label r):ℝ) ≤ newVertices
  degree : ∀ x : Vertex V k r, (count (fun e : Edge tail head g c =>
    (edgeEnds tail head g c e).1=x ∨ (edgeEnds tail head g c e).2=x):ℝ) ≤ maxDegree
  auxiliary : ∀ a : Copies (height k r tail head g c),
    ¬isOld (edgeEnds tail head g c (.inr a)).1 ∨ ¬isOld (edgeEnds tail head g c (.inr a)).2
  triangles : ∀ t, let v := vertices tail head g c t
    v.1.1≠v.1.2 ∧ v.1.2≠v.2 ∧ v.2≠v.1.1 ∧
      ∃ arc : Fin 3 → Edge tail head g c, Function.Injective arc ∧
        (∀ e, e ∈ distributedTriangle k r tail head g c t ↔ ∃ i, arc i=e) ∧
        ∀ i, edgeEnds tail head g c (arc i)=cycleEdge v i
  digons : ∀ d : Digons (height k r tail head g c),
    ∃ x y : Edge tail head g c, x≠y ∧
      (∀ e, e ∈ family (height k r tail head g c) (distributedTriangle k r tail head g c) (.inr d) ↔ e=x ∨ e=y) ∧
      edgeEnds tail head g c x=(edgeEnds tail head g c y).swap ∧
      (edgeEnds tail head g c x).1≠(edgeEnds tail head g c x).2
  frequency : ∀ e, (univ.filter (fun i => e ∈ family (height k r tail head g c)
    (distributedTriangle k r tail head g c) i)).card ≤ 4
  original : ∀ (e : E) i, Sum.inl e ∈ family (height k r tail head g c)
    (distributedTriangle k r tail head g c) i ↔ i=.inl (.inl (e,0))
  oldVertices : ∀ t, let v := vertices tail head g c t
    ¬isOld v.2 ∧ ((isOld v.1.1 ∧ isOld v.1.2) ↔ ∃ e, t=.inl (e,0))
  decomposes : ∀ Q : Finset E, Balanced tail head Q →
    ∃ use, ExactCover (family (height k r tail head g c) (distributedTriangle k r tail head g c))
      use (Sum.elim (Q : Set E) (fun _ => True))

/-- The input need only be loopless. In particular this result applies to
oriented graphs. The positive degree constant depends only on β. The fixed
power bound on the number of new vertices witnesses little-o for a single
construction regardless of the choice of ε. -/
theorem circulation_extension {β : ℝ} (hb : 0<β) (small : β<1) :
    ∃ C : ℝ, 0<C ∧ ∀ ε : ℝ, 0<ε → ∃ m₀ : ℕ, 1≤m₀ ∧ ∀ m : ℕ, m₀≤m →
      ∀ (E V : Type) [Fintype E] [Fintype V] (tail head : E → V),
      (∀ e, tail e≠head e) → Fintype.card V≤4*m →
      (∀ v, (originalDegree tail head v:ℝ) ≤ (m:ℝ)^(1-β)) →
      ∃ k r : ℕ, ∃ g : V → Point k, ∃ c : E → Fin r,
        Extension tail head g c (min (ε*m) (65*(m:ℝ)^(1-β/2))) (C*(m:ℝ)^(1-β/4)) := by
  classical
  obtain ⟨C,hC,choose⟩ := choose_extension hb small
  refine ⟨C,hC,?_⟩
  intro ε he
  obtain ⟨m₀,pos,threshold⟩ := small_order hb he
  refine ⟨m₀,pos,?_⟩
  intro m hm E V _ _ tail head loop size deg
  obtain ⟨k,r,g,c,W,D,cover⟩ := choose m (pos.trans hm) E V tail head loop size deg
  refine ⟨k,r,g,c,le_min (W.trans (threshold m hm)) W,D,?_,
    directed_triangle tail head g c loop,directed_digon tail head g c,
    piece_frequency tail head g c,old_arc_in_piece tail head g c,old_triangle_vertices tail head g c,cover⟩
  rintro ⟨l,(s|s)⟩
  · exact Or.inr (link_touches_new g l.val)
  · exact Or.inl (link_touches_new g l.val)

end Overfull.FormalCirculation
