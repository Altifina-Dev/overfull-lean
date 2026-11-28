import Overfull.UnifiedBoundary
import Overfull.BoundaryParityColoring

/-! Original parts and private leaves as five labels in Section 4.2. -/

namespace Overfull.BoundaryApplication

open Finset SimpleGraph BoundaryParity PaletteBounds
open scoped Classical

variable {n d k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (part : Fin n → Option (Fin k))

abbrev LabelVertices (d : ℕ) := LeafVertices fun v => d - G.degree v

def partLabel (hk : k≤4) (i : Fin k) : Fin 5 := ⟨i.val,by omega⟩

def initialLabel (hk : k≤4) : LabelVertices G d → Option (Fin 5)
  | .inl v => (part v).map (partLabel hk)
  | .inr _ => some 4

noncomputable def labelSet (hk : k≤4) (i : Fin 5) : Finset (LabelVertices G d) :=
  univ.filter fun v => initialLabel G part hk v = some i

noncomputable def labelTarget (i : Fin 5) : ℕ :=
  if i=4 then n else if h : i.val < k then (univ.filter fun v => part v=some ⟨i.val,h⟩).card else 0

private theorem in_label (hk : k≤4) (i : Fin 5) (v : LabelVertices G d) :
    v ∈ labelSet G part hk i ↔ initialLabel G part hk v = some i :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem set_core (hk : k≤4) (i : Fin k) :
    labelSet G (d := d) part hk (partLabel hk i) =
      (univ.filter fun v => part v=some i).map Function.Embedding.inl := by
  ext v
  rw [in_label]
  cases v with
  | inl v =>
    cases h : part v with
    | none => simp [initialLabel,h]
    | some j =>
      have inj : partLabel hk j = partLabel hk i ↔ j=i :=
        ⟨fun eq => Fin.ext (congrArg (fun z : Fin 5 => z.val) eq),congrArg _⟩
      simp [initialLabel,h,inj]
  | inr l =>
    have diff : (4 : Fin 5) ≠ partLabel hk i := by
      intro eq
      have v := congrArg Fin.val eq
      change 4=i.val at v
      omega
    simp [initialLabel,diff]

theorem set_leaves (hk : k≤4) :
    labelSet G (d := d) part hk 4 = univ.map Function.Embedding.inr := by
  ext v
  rw [in_label]
  cases v with
  | inl v =>
    cases h : part v with
    | none => simp [initialLabel,h]
    | some j =>
      have diff : partLabel hk j ≠ 4 := by
        intro eq
        have v := congrArg Fin.val eq
        change j.val=4 at v
        omega
      simp [initialLabel,h,diff]
  | inr l => simp [initialLabel]

theorem set_unused (hk : k≤4) (i : Fin 5) (notLeaf : i≠4) (unused : ¬i.val<k) :
    labelSet G (d := d) part hk i=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v
  rw [in_label]
  cases v with
  | inl v =>
    cases h : part v with
    | none => simp [initialLabel,h]
    | some j =>
      have diff : partLabel hk j ≠ i := fun e =>
        unused ((congrArg Fin.val e) ▸ j.isLt)
      simp [initialLabel,h,diff]
  | inr l => simp [initialLabel,Ne.symm notLeaf]

private theorem cast_bit {a b : ℕ} (h : a%2=b%2) : (a:Bit)=b := by
  have ha : a=2*(a/2)+a%2 := by omega
  have hb : b=2*(b/2)+b%2 := by omega
  calc
    (a:Bit) = ((2*(a/2)+a%2:ℕ):Bit) := congrArg Nat.cast ha
    _ = ((2*(b/2)+b%2:ℕ):Bit) := by simp [h,show (2:Bit)=0 by decide]
    _ = b := congrArg Nat.cast hb.symm

theorem target_core (hk : k≤4) (i : Fin k) :
    labelTarget part (partLabel hk i)=(univ.filter fun v => part v=some i).card := by
  have ne : partLabel hk i ≠ 4 := by
    intro eq
    have z := congrArg Fin.val eq
    change i.val=4 at z
    omega
  rw [labelTarget,ite_eq_right ne,dite_eq_left (show (partLabel hk i).val<k from i.isLt)]
  rfl

/-- The starting colouring and all degree-sum parities on the literal
padded parts. The target of the leaf part is the order of the original graph. -/
theorem initial_labels {α : ℝ} (h : BoundaryRepairData (d := d) α G part) :
    ∃ (f : (boundaryGraph G d part).lineGraph.Coloring (Fin d)) (bad : Finset (Fin d)),
      bad.card≤2 ∧ (∀ v, part v=none → ∀ c, c∉missingAt f (.inl v)) ∧
      (∀ i c, c∉bad →
        (covered f (Function.Embedding.refl _) (labelSet G part h.parts.2.1 i) c : Bit) =
          labelTarget part i) ∧
      ∀ i, ((∑ v∈labelSet G part h.parts.2.1 i,(boundaryGraph G d part).degree v:ℕ):Bit) =
        d*(labelTarget part i:Bit) := by
  classical
  obtain ⟨f,bad,few,sat,good⟩ := h.initial
  let hk := h.parts.2.1
  let J := boundaryGraph G d part
  have hit (v : LabelVertices G d) (c : Fin d) :
      v∈endpoints f c ↔ c∉missingAt f v := by
    rw [mem_endpoints,mem_missingColors]
    simp [missingAt]
  refine ⟨f,bad,few,sat,?_,?_⟩
  · intro i c hc
    apply cast_bit
    obtain ⟨ordinary,leaves⟩ := good c hc
    by_cases last : i=4
    · subst i
      simpa [set_leaves,covered,filter_map,Function.comp_def,hit,labelTarget] using leaves
    by_cases active : i.val<k
    · let j : Fin k := ⟨i.val,active⟩
      have idx : i=partLabel hk j := Fin.ext rfl
      rw [idx,target_core,set_core]
      let S := univ.filter fun v => part v=some j
      have even := ordinary j
      have pos : (S.filter fun v => c∈missingAt f (.inl v)) =
          univ.filter (fun v => part v=some j ∧ c∈missingAt f (.inl v)) := by
        simp [S,filter_filter]
      rw [←pos] at even
      obtain ⟨z,hz⟩ := even
      have count := card_filter_add_card_filter_not (s:=S) (fun v => c∈missingAt f (.inl v))
      change covered f _ (S.map Function.Embedding.inl) c%2=S.card%2
      simp only [covered,filter_map,card_map,Function.comp_apply,Function.Embedding.refl_apply,
        Function.Embedding.inl_apply,hit]
      omega
    · simp [set_unused G part hk i last active,covered,labelTarget,last,active]
  · intro i
    rw [← Nat.cast_mul]
    apply cast_bit
    by_cases last : i=4
    · subst i
      have leaves := h.leaf_parity
      rw [set_leaves,sum_map]
      have deg (l : Σ v, Fin (d-G.degree v)) :
          (boundaryGraph G d part).degree (Function.Embedding.inr l)=1 :=
        attachPrivateLeaves_degree_leaf _ _ _
      have cnt : (∑ l : Σ v, Fin (d-G.degree v),
          (boundaryGraph G d part).degree (Function.Embedding.inr l)) =
          Fintype.card (Σ v, Fin (d-G.degree v)) := by simp [deg]
      rw [cnt]
      change Fintype.card (Σ v, Fin (d-G.degree v))%2=(d*n)%2
      exact_mod_cast leaves
    by_cases active : i.val<k
    · let j : Fin k := ⟨i.val,active⟩
      have idx : i=partLabel hk j := Fin.ext rfl
      rw [idx,target_core,set_core,sum_map]
      let S := univ.filter fun v => part v=some j
      have whole : WholeParts part S := by
        intro a u v hu hv
        simp [S,hu,hv]
      have parity := h.degree_parity S whole
      exact_mod_cast parity
    · simp [set_unused G part hk i last active,labelTarget,last,active]

end Overfull.BoundaryApplication
