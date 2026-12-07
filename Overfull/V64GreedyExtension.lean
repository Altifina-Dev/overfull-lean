import Overfull.V64Multigraph

/-! Greedy extension of a partial edge coloring, used in the proof of
Theorem 6.1 for the copies inside the two parts of a bipartite core.
Partial colorings are total functions that are proper on a set of copies. -/

namespace Overfull.V64.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} (G : Multigraph V E)

/-- The coloring is proper on the copies of `F`. -/
def ProperOn {C : Type*} (F : Finset E) (c : E → C) : Prop :=
  ∀ ⦃v e f⦄, e ∈ F → f ∈ F → G.Incident v e → G.Incident v f → c e = c f → e = f

theorem ProperOn.mono {C : Type*} {F F' : Finset E} {c : E → C} (h : G.ProperOn F' c)
    (sub : F ⊆ F') : G.ProperOn F c :=
  fun _ _ _ he hf => h (sub he) (sub hf)

theorem ProperOn.congr {C : Type*} {F : Finset E} {c c' : E → C} (h : G.ProperOn F c)
    (eq : ∀ e ∈ F, c' e = c e) : G.ProperOn F c' := by
  intro v e f he hf ie i same
  rw [eq e he,eq f hf] at same
  exact h he hf ie i same

/-- If the two ends of every new copy meet at most `D + 1` copies of the
larger set in total, a proper coloring with `D` colors extends greedily. -/
theorem greedy_extension {D : ℕ} {F F' : Finset E} (sub : F ⊆ F') (c : E → Fin D)
    (proper : G.ProperOn F c)
    (room : ∀ e ∈ F' \ F, (F'.filter (G.Incident (G.ends e).1)).card +
      (F'.filter (G.Incident (G.ends e).2)).card ≤ D + 1) :
    ∃ c' : E → Fin D, G.ProperOn F' c' ∧ ∀ e ∈ F, c' e = c e := by
  suffices step : ∀ n (F : Finset E) (c : E → Fin D), F ⊆ F' → (F' \ F).card = n →
      G.ProperOn F c →
      (∀ e ∈ F' \ F, (F'.filter (G.Incident (G.ends e).1)).card +
        (F'.filter (G.Incident (G.ends e).2)).card ≤ D + 1) →
      ∃ c' : E → Fin D, G.ProperOn F' c' ∧ ∀ e ∈ F, c' e = c e from
    step _ F c sub rfl proper room
  intro n
  induction n with
  | zero =>
    intro F c sub size proper _
    have all : F' ⊆ F := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp size)
    exact ⟨c,proper.mono G all,fun _ _ => rfl⟩
  | succ n ih =>
    intro F c sub size proper room
    have nonempty : (F' \ F).Nonempty := card_pos.mp (by omega)
    obtain ⟨e,he⟩ := nonempty
    obtain ⟨eF',eF⟩ := mem_sdiff.mp he
    let x := (G.ends e).1
    let y := (G.ends e).2
    let used : Finset (Fin D) :=
      (F.filter (G.Incident x)).image c ∪ (F.filter (G.Incident y)).image c
    have atEnd (v : V) (hv : G.Incident v e) :
        (F.filter (G.Incident v)).card + 1 ≤ (F'.filter (G.Incident v)).card := by
      have inner : F.filter (G.Incident v) ⊆ (F'.filter (G.Incident v)).erase e := by
        intro f hf
        obtain ⟨fF,fv⟩ := mem_filter.mp hf
        exact mem_erase.mpr ⟨fun eq => eF (eq ▸ fF),mem_filter.mpr ⟨sub fF,fv⟩⟩
      have bound := card_le_card inner
      rw [card_erase_of_mem (mem_filter.mpr ⟨eF',hv⟩)] at bound
      have pos : 0 < (F'.filter (G.Incident v)).card := card_pos.mpr ⟨e,mem_filter.mpr ⟨eF',hv⟩⟩
      omega
    have small : used.card < D := by
      have ux := atEnd x (Or.inl rfl)
      have uy := atEnd y (Or.inr rfl)
      have total := room e he
      have union := card_union_le ((F.filter (G.Incident x)).image c)
        ((F.filter (G.Incident y)).image c)
      have ix := card_image_le (s := F.filter (G.Incident x)) (f := c)
      have iy := card_image_le (s := F.filter (G.Incident y)) (f := c)
      change (F'.filter (G.Incident x)).card + (F'.filter (G.Incident y)).card ≤ D + 1 at total
      change used.card ≤ _ at union
      omega
    have free : ∃ a : Fin D, a ∉ used := by
      by_contra none
      push Not at none
      have all : used = univ := eq_univ_iff_forall.mpr none
      rw [all,card_univ,Fintype.card_fin] at small
      exact lt_irrefl _ small
    obtain ⟨a,ha⟩ := free
    let c₁ : E → Fin D := Function.update c e a
    have keep (f : E) (hf : f ∈ F) : c₁ f = c f := by
      have ne : f ≠ e := by
        rintro rfl
        exact eF hf
      exact Function.update_of_ne ne a c
    have atE : c₁ e = a := Function.update_self e a c
    have notUsed (v : V) (hv : G.Incident v e) (f : E) (fF : f ∈ F) (fv : G.Incident v f) :
        c f ≠ a := by
      intro eq
      apply ha
      rcases hv with h | h
      · rw [h] at fv
        exact mem_union_left _ (mem_image.mpr ⟨f,mem_filter.mpr ⟨fF,fv⟩,eq⟩)
      · rw [h] at fv
        exact mem_union_right _ (mem_image.mpr ⟨f,mem_filter.mpr ⟨fF,fv⟩,eq⟩)
    have proper₁ : G.ProperOn (insert e F) c₁ := by
      intro v f f' hf hf' fv fv' same
      rcases mem_insert.mp hf with rfl | fF <;> rcases mem_insert.mp hf' with rfl | fF'
      · rfl
      · rw [atE,keep f' fF'] at same
        exact (notUsed v fv f' fF' fv' same.symm).elim
      · rw [atE,keep f fF] at same
        exact (notUsed v fv' f fF fv same).elim
      · rw [keep f fF,keep f' fF'] at same
        exact proper fF fF' fv fv' same
    have sub₁ : insert e F ⊆ F' := insert_subset eF' sub
    have size₁ : (F' \ insert e F).card = n := by
      have eq : F' \ insert e F = (F' \ F).erase e := by
        ext f
        simp only [mem_sdiff,mem_insert,mem_erase]
        tauto
      rw [eq,card_erase_of_mem he,size]
      rfl
    have room₁ : ∀ f ∈ F' \ insert e F, (F'.filter (G.Incident (G.ends f).1)).card +
        (F'.filter (G.Incident (G.ends f).2)).card ≤ D + 1 := by
      intro f hf
      obtain ⟨fF',fNot⟩ := mem_sdiff.mp hf
      exact room f (mem_sdiff.mpr ⟨fF',fun fF => fNot (mem_insert_of_mem fF)⟩)
    obtain ⟨c',proper',agree⟩ := ih (insert e F) c₁ sub₁ size₁ proper₁ room₁
    exact ⟨c',proper',fun f hf => (agree f (mem_insert_of_mem hf)).trans (keep f hf)⟩

/-- Vertices of `S` covered by color `a` through the copies of `F`. -/
noncomputable def coveredIn [Fintype V] {C : Type*} (F : Finset E) (c : E → C) (a : C)
    (S : Finset V) : Finset V :=
  S.filter fun v => ∃ f ∈ F, G.Incident v f ∧ c f = a

theorem mem_coveredIn [Fintype V] {C : Type*} {F : Finset E} {c : E → C} {a : C}
    {S : Finset V} {v : V} :
    v ∈ G.coveredIn F c a S ↔ v ∈ S ∧ ∃ f ∈ F, G.Incident v f ∧ c f = a := by
  simp [coveredIn]

theorem coveredIn_subset [Fintype V] {C : Type*} (F : Finset E) (c : E → C) (a : C)
    (S : Finset V) : G.coveredIn F c a S ⊆ S :=
  fun _ h => ((G.mem_coveredIn).mp h).1

/-- New copies that meet `S` only with both ends change the number of
vertices of `S` covered by a color by an even amount. -/
theorem coveredIn_parity [Fintype V] {C : Type*} {F F' : Finset E} (sub : F ⊆ F')
    (c : E → C) (proper : G.ProperOn F' c) (a : C) (S : Finset V)
    (inner : ∀ e ∈ F' \ F, ((G.ends e).1 ∈ S ∨ (G.ends e).2 ∈ S) →
      ((G.ends e).1 ∈ S ∧ (G.ends e).2 ∈ S)) :
    (G.coveredIn F' c a S).card % 2 = (G.coveredIn F c a S).card % 2 := by
  let new := (F' \ F).filter fun e => c e = a ∧ (G.ends e).1 ∈ S
  have ends (e : E) (he : e ∈ new) : (G.ends e).1 ∈ S ∧ (G.ends e).2 ∈ S :=
    inner e (mem_filter.mp he).1 (Or.inl (mem_filter.mp he).2.2)
  have disj : ((new : Finset E) : Set E).PairwiseDisjoint G.endVertices := by
    intro e he f hf different
    apply Finset.disjoint_left.mpr
    intro v ve vf
    exact different (proper (mem_sdiff.mp (mem_filter.mp he).1).1
      (mem_sdiff.mp (mem_filter.mp hf).1).1 (G.mem_endVertices.mp ve) (G.mem_endVertices.mp vf)
      ((mem_filter.mp he).2.1.trans (mem_filter.mp hf).2.1.symm))
  have two : (new.biUnion G.endVertices).card = new.card * 2 := by
    rw [card_biUnion disj]
    simp [endVertices,G.loopless]
  have split : G.coveredIn F' c a S = G.coveredIn F c a S ∪ new.biUnion G.endVertices := by
    ext v
    simp only [coveredIn,mem_filter,mem_union,mem_biUnion,G.mem_endVertices]
    constructor
    · rintro ⟨vS,f,fF',fv,fa⟩
      by_cases fF : f ∈ F
      · exact Or.inl ⟨vS,f,fF,fv,fa⟩
      · right
        have meets : (G.ends f).1 ∈ S ∨ (G.ends f).2 ∈ S := by
          rcases fv with h | h
          · exact Or.inl (h ▸ vS)
          · exact Or.inr (h ▸ vS)
        exact ⟨f,mem_filter.mpr ⟨mem_sdiff.mpr ⟨fF',fF⟩,fa,
          (inner f (mem_sdiff.mpr ⟨fF',fF⟩) meets).1⟩,fv⟩
    · rintro (⟨vS,f,fF,fv,fa⟩ | ⟨f,fnew,fv⟩)
      · exact ⟨vS,f,sub fF,fv,fa⟩
      · have both := ends f fnew
        have vS : v ∈ S := by
          rcases fv with h | h
          · exact h ▸ both.1
          · exact h ▸ both.2
        exact ⟨vS,f,(mem_sdiff.mp (mem_filter.mp fnew).1).1,fv,(mem_filter.mp fnew).2.1⟩
  have apart : Disjoint (G.coveredIn F c a S) (new.biUnion G.endVertices) := by
    rw [disjoint_left]
    intro v hv hn
    obtain ⟨_,f,fF,fv,fa⟩ := mem_filter.mp hv
    obtain ⟨e,enew,ev⟩ := mem_biUnion.mp hn
    have eq := proper (sub fF) (mem_sdiff.mp (mem_filter.mp enew).1).1 fv
      (G.mem_endVertices.mp ev) (fa.trans (mem_filter.mp enew).2.1.symm)
    exact (mem_sdiff.mp (mem_filter.mp enew).1).2 (eq ▸ fF)
  rw [split,card_union_of_disjoint apart,two]
  omega

end Overfull.V64.Multigraph
