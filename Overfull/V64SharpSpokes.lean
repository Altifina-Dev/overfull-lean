import Overfull.V64SharpPetersen
import Overfull.V64SharpReplacementConnectivity

/-! The Petersen graph with the additional perfect matchings concentrated
on its spokes. Only the five spoke bundles can exceed multiplicity one. -/

namespace Overfull.V64.SharpPetersen

open Finset PetersenWeights
open scoped Classical

def spokeWeights (D : ℕ) : Row → ℕ := fun j => if j = 5 then D-3 else 0

theorem spokeDegree {D : ℕ} (h : 3 ≤ D) : degree (spokeWeights D) = D := by
  simp [degree, spokeWeights]
  omega

private instance (u v : PetersenVertex) : Decidable (PetersenAdjacent u v) := by
  unfold PetersenAdjacent
  split <;> infer_instance

private theorem throughPentagon : ∀ (b : Bool) (i j : Fin 5), ∃ k : Fin 5,
    ((b,i) = (b,k) ∨ PetersenAdjacent (b,i) (b,k)) ∧
    ((b,k) = (b,j) ∨ PetersenAdjacent (b,k) (b,j)) := by decide

private theorem onPentagon {X : Finset PetersenVertex} {b : Bool} (live : ∀ i, (b,i) ∈ X)
    {P : PetersenVertex → Prop} (along : ∀ u ∈ X, ∀ v ∈ X,
      PetersenAdjacent u v → (P u ↔ P v)) (u v : PetersenVertex) (hu : u ∈ X) (hv : v ∈ X) :
    P u ↔ P v := by
  have across (i j : Fin 5) : P (b,i) ↔ P (b,j) := by
    have step {a c : Fin 5} (h : (b,a) = (b,c) ∨ PetersenAdjacent (b,a) (b,c)) :
        P (b,a) ↔ P (b,c) := h.elim (fun eq => eq ▸ Iff.rfl) (along _ (live _) _ (live _))
    obtain ⟨k, first, second⟩ := throughPentagon b i j
    exact (step first).trans (step second)
  have project (a : PetersenVertex) (ha : a ∈ X) : P a ↔ P (b,a.2) := by
    by_cases same : a.1 = b
    · have eq : a = (b,a.2) := Prod.ext same rfl
      exact (congrArg P eq).to_iff
    · exact along a ha _ (live _) (by simp [PetersenAdjacent,same])
  exact (project u hu).trans ((across _ _).trans (project v hv).symm)

theorem connected (c : Row → ℕ) : (graph c).Connected := by
  apply ((graph c).connected_iff_edgePredicates).mpr
  refine ⟨inferInstance, ?_⟩
  intro P stable u v
  apply onPentagon (X := univ) (b := false) (fun _ => mem_univ _) _ u v (mem_univ _) (mem_univ _)
  intro a _ b _ adj
  obtain ⟨e,he⟩ := card_pos.mp ((support c a b).mpr adj)
  obtain h | h := (mem_filter.mp he).2
  · simpa only [h] using stable e
  · simpa only [h] using (stable e).symm

theorem deletionConnected (c : Row → ℕ) (z : PetersenVertex) :
    ((graph c).vertexDeletion z).Connected := by
  classical
  let X := @Finset.erase PetersenVertex (fun _ _ => Classical.propDecidable _) univ z
  let b := !z.1
  have intact (i : Fin 5) : (b,i) ∈ X := by
    simp only [X, mem_erase, mem_univ, and_true]
    intro eq
    have bad : (!z.1) = z.1 := congrArg Prod.fst eq
    cases z.1 <;> simp_all
  apply (Multigraph.connected_iff_edgePredicates _).mpr
  refine ⟨⟨⟨(b,0),intact 0⟩⟩, ?_⟩
  intro P stable u v
  let Q (a : PetersenVertex) := ∀ h : a ∈ X, P ⟨a,h⟩
  have value (a : X) : Q a.val ↔ P a := ⟨fun h => h a.property,fun h _ => h⟩
  have along (a : PetersenVertex) (ha : a ∈ X) (b : PetersenVertex) (hb : b ∈ X)
      (adj : PetersenAdjacent a b) : Q a ↔ Q b := by
    obtain ⟨e,he⟩ := card_pos.mp ((support c a b).mpr adj)
    have join : (graph c).Joins a b e := (mem_filter.mp he).2
    have internal : e ∈ (graph c).inducedEdges X := by
      rw [Multigraph.mem_inducedEdges]
      rcases join with eq | eq <;> simp [eq,ha,hb]
    let f : (graph c).inducedEdges X := ⟨e,internal⟩
    have step := stable f
    refine (value ⟨a,ha⟩).trans (Iff.trans ?_ (value ⟨b,hb⟩).symm)
    rcases join with eq | eq
    · have left : (((graph c).vertexDeletion z).ends f).1 = ⟨a,ha⟩ :=
        Subtype.ext (congrArg Prod.fst eq)
      have right : (((graph c).vertexDeletion z).ends f).2 = ⟨b,hb⟩ :=
        Subtype.ext (congrArg Prod.snd eq)
      rwa [left,right] at step
    · have left : (((graph c).vertexDeletion z).ends f).1 = ⟨b,hb⟩ :=
        Subtype.ext (congrArg Prod.fst eq)
      have right : (((graph c).vertexDeletion z).ends f).2 = ⟨a,ha⟩ :=
        Subtype.ext (congrArg Prod.snd eq)
      rw [left,right] at step
      exact step.symm
  exact (value u).symm.trans ((onPentagon intact along _ _ u.property v.property).trans (value v))

theorem heavy_spoke (D : ℕ) (u v : PetersenVertex) (heavy : 1 < (graph (spokeWeights D)).multiplicity u v) :
    ∃ i : Fin 5, (u = (false,i) ∧ v = (true,i)) ∨ (u = (true,i) ∧ v = (false,i)) := by
  let c := spokeWeights D
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (graph c).multiplicity u v from Nat.zero_lt_of_lt heavy)
  have join : (ends e.1) = (u,v) ∨ ends e.1 = (v,u) := (mem_filter.mp he).2
  have bundle := ((layout c).weight_eq_multiplicity e.1).symm.trans (weight c e.1)
  have symmetric (a b : PetersenVertex) : (graph c).multiplicity a b = (graph c).multiplicity b a := by
    unfold Multigraph.multiplicity
    congr 1
    ext f
    simp [Multigraph.parallelEdges,Multigraph.Joins,or_comm]
  have big : 1 < copies c e.1 := by
    rw [← bundle]
    rcases join with eq | eq
    · simpa only [eq] using heavy
    · simpa only [eq, symmetric v u] using heavy
  have row : (rows e.1).1 = 5 ∨ (rows e.1).2 = 5 := by
    by_contra! no
    simp [copies,c,spokeWeights,no.1,no.2] at big
  have spokes : ∀ s : Slot, (rows s).1 = 5 ∨ (rows s).2 = 5 →
      ∃ i : Fin 5, ends s = ((false,i),(true,i)) ∨ ends s = ((true,i),(false,i)) := by decide
  obtain ⟨i,pair⟩ := spokes e.1 row
  refine ⟨i, ?_⟩
  rcases join with h | h <;> rcases pair with eq | eq <;> rw [h] at eq <;>
    simp only [Prod.mk.injEq] at eq <;> tauto

end Overfull.V64.SharpPetersen
