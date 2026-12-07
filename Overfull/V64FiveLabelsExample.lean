import Overfull.V64FiveLabelsPaperForm

/-! The standard example of Fan and Zhang (lines 1654–1656 of the TeX): "On
five labels, admissibility alone is not sufficient. The two complementary
pentagons of `K_5` give the standard example." The system is the simple
`K_5` whose forbidden parts at each label are its red pair and its blue pair.
It is Eulerian, admissible and exceptional, it satisfies conditions (1)–(3),
and it has no compatible circuit decomposition. In particular the hypotheses
of Lemma 4.3 together with the absence of a decomposition are consistent. -/

namespace Overfull.V64.FiveLabels

open Finset ContractCircuit FiveCorners
open RepairFive (Edge tail head red touches part)
open private sides Mask represent from Overfull.CircuitReduction
open private cut_score cut_count from Overfull.RepairClasses

/-- The two complementary pentagons of `K_5`, with the red pair and the blue
pair of incidences at each label as its two forbidden parts. -/
def standardSystem : System L Bool Edge where
  left e := (tail e, red e)
  right e := (head e, red e)

private theorem ends_std : ∀ e : Edge, tail e ≠ head e := by decide

private theorem pairs_std : ∀ u v : L, u ≠ v →
    ∃ e : Edge, (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u) := by decide

private theorem degree_table : ∀ (v : L) (b : Bool),
    ∑ e : Edge, (if part v b e then 1 else 0 : ℕ) = 2 := by decide

private theorem cut_table : ∀ m : Mask,
    (∑ e : Edge, score (sides m (tail e)) (sides m (head e)) false = 0) ∨
      4 ≤ ∑ e : Edge, score (sides m (tail e)) (sides m (head e)) false := by decide

private theorem hits_table : ∀ (v : L) (b : Bool),
    (univ.filter (fun e : Edge => (tail e = v ∧ red e = b) ∨ (head e = v ∧ red e = b))).card ≤
      2 := by decide

theorem standard_colorDegree (v : L) (b : Bool) :
    colorDegree standardSystem (univ : Finset Edge).val (pentagonColor (Equiv.refl L)) b v =
      2 := by
  rw [colorDegree_finset]
  have each : ∀ e ∈ (univ : Finset Edge),
      colorDegree standardSystem {e} (pentagonColor (Equiv.refl L)) b v =
        (if part v b e then 1 else 0 : ℕ) :=
    fun e _ => colorDegree_singleton_of_joins standardSystem (Equiv.refl L)
      (Or.inl ⟨rfl, rfl⟩) v b
  rw [sum_congr rfl each]
  exact degree_table v b

theorem standard_colorIsPart (v : L) :
    ColorIsPart standardSystem (univ : Finset Edge).val (pentagonColor (Equiv.refl L)) v
      true true := by
  intro e _
  have col : edgeColor standardSystem (pentagonColor (Equiv.refl L)) e = red e :=
    pentagonColor_class (Equiv.refl L) e
  exact ⟨fun _ => by rw [col]; rfl, fun _ => by rw [col]; rfl⟩

/-- The standard example satisfies conditions (1)–(3) of Lemma 4.3. -/
theorem standard_conditions :
    Conditions standardSystem (univ : Finset Edge).val univ (pentagonColor (Equiv.refl L)) := by
  refine ⟨pentagonColor_coloring _, ⟨by simp, ?_, isPentagon_red _, isPentagon_blue _⟩, ?_,
    by simp⟩
  · intro u _ v _ ne
    obtain ⟨e, h⟩ := pairs_std u v ne
    exact ⟨e, mem_univ e, h⟩
  · intro v _
    exact ⟨by rw [standard_colorDegree, standard_colorDegree], true, true,
      standard_colorIsPart v⟩

/-- The standard example has no compatible circuit decomposition. -/
theorem standard_no_decomposition :
    ¬HasDecomposition standardSystem (univ : Finset Edge).val :=
  no_decomposition_of_conditions standardSystem _ univ (by simp)
    (fun _ _ => ⟨mem_univ _, mem_univ _⟩) (fun e _ => ends_std e) _
    standard_conditions.coloring standard_conditions.two standard_conditions.three

/-- The standard example is Eulerian: every degree is four. -/
theorem standard_eulerian : Eulerian standardSystem (univ : Finset Edge).val := by
  intro v
  rw [labelDegree_eq _ _ (pentagonColor (Equiv.refl L)), standard_colorDegree,
    standard_colorDegree]
  exact ⟨2, rfl⟩

theorem standard_evenCuts : EvenCuts standardSystem (univ : Finset Edge).val :=
  (evenCuts_iff_eulerian _ _ univ (fun _ _ => ⟨mem_univ _, mem_univ _⟩)).mpr standard_eulerian

/-- The standard example is admissible: a nonempty edge cut of `K_5` has at
least four edges, and a forbidden part has two incidences. -/
theorem standard_admissible : Admissible standardSystem (univ : Finset Edge).val := by
  classical
  intro s p
  have size : slack standardSystem (univ : Finset Edge).val s (fun _ => false) =
      ∑ e : Edge, score (s (tail e)) (s (head e)) false := rfl
  have count := cut_count standardSystem (univ : Finset Edge).val s
  have table := cut_table (s 0, s 1, s 2, s 3, s 4)
  rw [represent] at table
  have inCut := Multiset.card_le_card (Multiset.filter_le (ColorCircuits.Hits standardSystem p)
    (RepairClasses.cut standardSystem (univ : Finset Edge).val s))
  have few : ((RepairClasses.cut standardSystem (univ : Finset Edge).val s).filter
      (ColorCircuits.Hits standardSystem p)).card ≤ 2 := by
    obtain ⟨v, b⟩ := p
    have same : (univ : Finset Edge).val.filter (ColorCircuits.Hits standardSystem (v,b)) =
        (univ.filter (fun e : Edge =>
          (tail e = v ∧ red e = b) ∨ (head e = v ∧ red e = b))).val := by
      rw [Finset.filter_val]
      apply Multiset.filter_congr
      intro e _
      simp [ColorCircuits.Hits, standardSystem]
    have all := Multiset.card_le_card (Multiset.filter_le_filter
      (ColorCircuits.Hits standardSystem (v,b))
      (Multiset.filter_le (fun e => s (standardSystem.left e).1 ≠ s (standardSystem.right e).1)
        (univ : Finset Edge).val))
    rw [same] at all
    exact all.trans (hits_table v b)
  rw [cut_score]
  omega

private theorem class_table : ∀ u v : L, u ≠ v →
    (univ.filter (fun e : Edge =>
      (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u))).card = 1 := by decide

/-- The standard example is an exceptional system (lines 1658–1662). -/
theorem standard_exceptional :
    IsExceptional standardSystem (univ : Finset Edge).val univ := by
  classical
  refine ⟨pentagonColor (Equiv.refl L), pentagonColor_coloring _, by simp, ?_, ?_,
    isPentagon_red _, isPentagon_blue _, ?_, ?_⟩
  · intro e _
    exact ⟨mem_univ _, mem_univ _, ends_std e⟩
  · intro u _ v _ ne
    have same : (univ : Finset Edge).val.filter (fun e => Joins standardSystem e u v) =
        (univ.filter (fun e : Edge =>
          (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u))).val := by
      rw [Finset.filter_val]
      apply Multiset.filter_congr
      intro e _
      rfl
    rw [classSize, Multiset.countP_eq_card_filter, same]
    exact class_table u v ne
  · intro v _ p
    refine ⟨p, fun e _ => ?_⟩
    have col : edgeColor standardSystem (pentagonColor (Equiv.refl L)) e = red e :=
      pentagonColor_class (Equiv.refl L) e
    exact ⟨fun eq => col.trans (congrArg Prod.snd eq), fun eq => col.trans (congrArg Prod.snd eq)⟩
  · intro v _
    exact ⟨true, true, standard_colorIsPart v⟩

end Overfull.V64.FiveLabels
