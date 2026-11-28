import Overfull.SharpGeneral

/-! Corollary 6.2. The nonregular example is an induced subgraph of the
connected regular example. Every intermediate order is therefore obtained
inside the same graph, preserving the odd-set inequalities by inclusion. -/

namespace Overfull
open SimpleGraph Finset PetersenReplacement

private def inducedCopy {V : Type*} (G : SimpleGraph V) {A B : Finset V} (sub : A ⊆ B) :
    (G.induce (A : Set V)).Copy (G.induce (B : Set V)) where
  toHom := ⟨fun v => ⟨v.val,sub v.property⟩,fun h => h⟩
  injective' := fun _ _ eq => Subtype.ext (congrArg (fun x : B => x.val) eq)

private theorem preserves_closed {V : Type*} {G : SimpleGraph V} {A : Finset V}
    (closed : ∀ u ∈ A, ∀ v, G.Adj u v → v ∈ A) {u v : V} (walk : G.Walk u v) :
    u ∈ A → v ∈ A := by
  induction walk with
  | nil => exact id
  | cons edge _ ih => exact fun h => ih (closed _ h _ edge)

private theorem extend_connected {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (conn : G.Connected) (A : Finset V) (connectedA : (G.induce (A : Set V)).Connected)
    (T : ℕ) (lo : A.card ≤ T) (hi : T ≤ Fintype.card V) :
    ∃ B : Finset V, A ⊆ B ∧ B.card=T ∧ (G.induce (B : Set V)).Connected := by
  classical
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  induction k with
  | zero => exact ⟨A,Subset.rfl,by simp,connectedA⟩
  | succ k ih =>
    obtain ⟨B,sub,sz,hB⟩ := ih (by omega) (by omega)
    have nB : B.Nonempty := by
      obtain ⟨b⟩ := hB.nonempty
      exact ⟨b.val,b.property⟩
    obtain ⟨base,inBase⟩ := nB
    have cross : ∃ u ∈ B, ∃ v ∉ B, G.Adj u v := by
      by_contra! none
      have closed u (hu : u ∈ B) v (adj : G.Adj u v) : v ∈ B := by
        by_contra out
        exact none u hu v out adj
      have all (v : V) : v ∈ B := by
        obtain ⟨p⟩ := conn.preconnected base v
        exact preserves_closed closed p inBase
      have eq := eq_univ_of_forall all
      rw [eq,card_univ] at sz
      omega
    obtain ⟨u,hu,v,out,edge⟩ := cross
    let C := insert v B
    let fromB := inducedCopy G (show B ⊆ C from subset_insert _ _)
    let root : C := fromB ⟨u,hu⟩
    have reach (z : C) : (G.induce (C : Set V)).Reachable root z := by
      by_cases eq : z.val = v
      · exact (show (G.induce (C : Set V)).Adj root z by change G.Adj u z.val; rwa [eq]).reachable
      · have hb := (mem_insert.mp z.property).resolve_left eq
        exact (hB.preconnected ⟨u,hu⟩ ⟨z.val,hb⟩).map fromB.toHom
    have : Nonempty C := ⟨root⟩
    exact ⟨C,sub.trans (subset_insert _ _),by simp [C,out,sz,Nat.add_assoc],⟨fun x y => (reach x).symm.trans (reach y)⟩⟩

open scoped Classical in
/-- For every order n ≥ 33 the class-two example may be chosen connected,
with maximum degree exactly one below the threshold of Theorem 1.1. -/
theorem v60_sharp_each_order (n : ℕ) (hn : 33 ≤ n) :
    let d := 2*((n-1)/8)-1
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.maxDegree=d ∧
      G.lineGraph.chromaticNumber = (d+1 : ℕ) ∧ NoOddOverfull G d := by
  classical
  let d := 2*((n-1)/8)-1
  let r := d-3
  have rd : r+3=d := by dsimp [r,d]; omega
  have odd : ¬Even (r+3) := by rw [Nat.even_iff,rd]; dsimp [d]; omega
  have lc := general_order r
  have hc := order_parity r
  rw [ite_eq_right odd,Fintype.card_coe] at lc
  rw [ite_eq_right odd] at hc
  obtain ⟨B,sub,sz,connectedB⟩ := extend_connected (regularGraph r) (connected r)
    (remaining r) (general_connected r) n (by dsimp [r,d] at lc ⊢; omega) (by dsimp [r,d] at hc ⊢; omega)
  let H := (regularGraph r).induce (B : Set (Node r))
  let host := Copy.induce (regularGraph r) (B : Set (Node r))
  let core := inducedCopy (regularGraph r) sub
  have degree : H.maxDegree = r+3 := by
    apply le_antisymm
    · exact H.maxDegree_le_of_forall_degree_le _ (fun v => (host.degree_le v).trans_eq ((regular r).degree_eq _))
    · rw [← general_maxDegree r]
      exact (generalGraph r).maxDegree_le_of_forall_degree_le _ (fun v => (core.degree_le v).trans (H.degree_le_maxDegree _))
  let e : B ≃ Fin n := (Fintype.equivFin _).trans (finCongr (by simpa using sz))
  let J := H.comap e.symm
  let iso : J ≃g H := Iso.comap e.symm _
  have maxJ := iso.maxDegree_eq.trans degree
  refine ⟨J,iso.connected_iff.mpr connectedB,maxJ.trans rd,?_,?_⟩
  · change J.lineGraph.chromaticNumber = (d+1 : ℕ)
    rw [←rd]
    apply index_of_noncolorable J maxJ
    exact fun color => general_not_colorable r ((color.of_hom iso.symm.toCopy.toLineGraphEmbedding.toHom).of_hom core.toLineGraphEmbedding.toHom)
  · change NoOddOverfull J d
    rw [←rd]
    exact noOddOverfull_of_copy (host.comp iso.toCopy) (fun S _ => no_overfull r S)

end Overfull
