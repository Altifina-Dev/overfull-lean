import Overfull.RegularAssembly
import Overfull.GreedyExterior

/-! The graph obtained by deleting precisely the embedded cores and
retaining the original deficiency leaves in Section 2.2. -/

namespace Overfull.GeneralAssembly
open Finset SimpleGraph Partition
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m h b : ℝ} {L : ℕ} (p : BasePartition G m h b L)

def nativeExterior : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ ∃ i x y, (finiteCore p i).Adj x y ∧ insertCore p i x=u ∧ insertCore p i y=v
  symm := ⟨fun _ _ ⟨e,no⟩ => ⟨e.symm,fun ⟨i,x,y,adj,hx,hy⟩ => no ⟨i,y,x,adj.symm,hy,hx⟩⟩⟩
  loopless := ⟨fun _ hx => G.loopless.irrefl _ hx.1⟩

theorem native_le : nativeExterior p ≤ G := fun _ _ hv => hv.1

noncomputable abbrev nativeCompleted :=
  attachPrivateLeaves (nativeExterior p) (fun v => G.maxDegree-G.degree v)

theorem tag_insert (i : Component p) (x : Fin (coreOrder p i)) :
    part p (insertCore p i x) = some (Fintype.equivFin (Component p) i) :=
  (tag_some p _ i).mpr (coords p i x).property

theorem tag_has_point {v : V} {i : Component p}
    (tag : part p v = some (Fintype.equivFin (Component p) i)) :
    ∃ x : Fin (coreOrder p i), insertCore p i x=v := by
  let z : site p i := ⟨v,(tag_some p v i).mp tag⟩
  refine ⟨(coords p i).symm z,?_⟩
  exact congrArg Subtype.val ((coords p i).apply_symm_apply z)

theorem owner_of_point_eq {i j : Component p} {x : Fin (coreOrder p i)} {y : Fin (coreOrder p j)}
    (eq : insertCore p i x=insertCore p j y) : i=j :=
  (Fintype.equivFin (Component p)).injective (Option.some.inj
    ((tag_insert p i x).symm.trans ((congrArg (part p) eq).trans (tag_insert p j y))))

theorem native_degree_inside (i : Component p) (x : Fin (coreOrder p i)) :
    (nativeExterior p).degree (insertCore p i x)+(finiteCore p i).degree x = G.degree (insertCore p i x) := by
  let inc := insertCore p i
  let R := (nativeExterior p).neighborFinset (inc x)
  let B := ((finiteCore p i).neighborFinset x).map inc.toEmbedding
  have rem (y : V) : y ∈ R ↔ G.Adj (inc x) y ∧ y ∉ B := by
    rw [(nativeExterior p).mem_neighborFinset]
    change (G.Adj (inc x) y ∧ ¬ ∃ j u v, (finiteCore p j).Adj u v ∧ insertCore p j u=inc x ∧
      insertCore p j v=y) ↔ _
    have mem : y∈B ↔ ∃ z, (finiteCore p i).Adj x z ∧ inc z=y := by
      simp only [B,mem_map,mem_neighborFinset,Copy.toEmbedding,Function.Embedding.coeFn_mk]
    rw [mem]
    constructor
    · rintro ⟨edge,no⟩
      exact ⟨edge,fun ⟨z,hz,hy⟩ => no ⟨i,x,z,hz,rfl,hy⟩⟩
    · rintro ⟨edge,no⟩
      refine ⟨edge,?_⟩
      rintro ⟨j,u,v,adj,hu,hv⟩
      obtain rfl : j=i := owner_of_point_eq p hu
      exact no ⟨v,(inc.injective hu) ▸ adj,hv⟩
  have all : R ∪ B=G.neighborFinset (inc x) := by
    ext y
    rw [mem_union,rem,G.mem_neighborFinset]
    constructor
    · rintro (yes|yes)
      · exact yes.1
      · obtain ⟨z,hz,rfl⟩ := mem_map.mp yes
        exact inc.toHom.map_rel (((finiteCore p i).mem_neighborFinset x z).mp hz)
    · intro edge
      by_cases mem : y ∈ B
      · exact Or.inr mem
      · exact Or.inl ⟨edge,mem⟩
  have dis : Disjoint R B := disjoint_left.mpr (fun y hy => ((rem y).mp hy).2)
  simpa only [card_union_of_disjoint dis,R,B,card_map,card_neighborFinset_eq_degree] using congrArg Finset.card all

theorem native_degree_outside {v : V} (tag : part p v=none) : (nativeExterior p).degree v=G.degree v := by
  have eq : (nativeExterior p).neighborFinset v=G.neighborFinset v := by
    ext y
    rw [mem_neighborFinset,mem_neighborFinset]
    refine ⟨And.left,fun edge => ⟨edge,?_⟩⟩
    rintro ⟨i,x,z,_,rfl,_⟩
    rw [tag_insert] at tag
    contradiction
  simpa only [card_neighborFinset_eq_degree] using congrArg Finset.card eq

theorem completed_degree_inside (i : Component p) (x : Fin (coreOrder p i)) :
    (nativeCompleted p).degree (.inl (insertCore p i x)) + (finiteCore p i).degree x = G.maxDegree := by
  rw [attachPrivateLeaves_degree_original]
  have inside := native_degree_inside p i x
  have cap := G.degree_le_maxDegree (insertCore p i x)
  omega

theorem completed_degree_outside {v : V} (tag : part p v=none) :
    (nativeCompleted p).degree (.inl v)=G.maxDegree := by
  rw [attachPrivateLeaves_degree_original,native_degree_outside p tag]
  exact Nat.add_sub_of_le (G.degree_le_maxDegree v)

theorem small_native_degree (i : Component p) (x : Fin (coreOrder p i)) :
    ((nativeCompleted p).degree (.inl (insertCore p i x)) : ℝ) ≤ h := by
  have eq : ((nativeCompleted p).degree (.inl (insertCore p i x)):ℝ) + (finiteCore p i).degree x=G.maxDegree := by
    exact_mod_cast completed_degree_inside p i x
  linarith only [eq,finite_degree p i x]

theorem boundary_le_native : boundaryGraph G G.maxDegree (part p) ≤ nativeCompleted p := by
  rintro (u|u) (v|v) hv
  · refine ⟨hv.1,?_⟩
    rintro ⟨i,x,y,_,rfl,rfl⟩
    exact hv.2 ⟨_,tag_insert p i x,tag_insert p i y⟩
  · exact hv
  · exact hv
  · exact hv

theorem extend_native {α η : ℝ} {M D : ℕ} (prep : Prepared G α η b L M D)
    (ha : α < 1) (hd : 0<G.maxDegree)
    (f : (boundaryGraph G G.maxDegree (part prep.partition)).lineGraph.Coloring (Fin G.maxDegree)) :
    ∃ g : (nativeCompleted prep.partition).lineGraph.Coloring (Fin G.maxDegree),
      ∀ e, g ⟨e.val,edgeSet_mono (boundary_le_native prep.partition) e.property⟩=f e := by
  let p := prep.partition
  apply GreedyExterior.extend_edges _ _ (boundary_le_native p) hd f
  rintro (u|u) (v|v) adj notOld
  · have same : ∃ i, part p u=some i ∧ part p v=some i := by
      by_contra no
      exact notOld ⟨adj.1,no⟩
    obtain ⟨j,hj,hk⟩ := same
    obtain ⟨i,rfl⟩ := (Fintype.equivFin (Component p)).surjective j
    obtain ⟨x,rfl⟩ := tag_has_point p hj
    obtain ⟨y,rfl⟩ := tag_has_point p hk
    have hx := small_native_degree p i x
    have hy := small_native_degree p i y
    have hl := prep.boundary_loss
    have lo := prep.nonnegative
    have pos : (0:ℝ)<G.maxDegree := by exact_mod_cast hd
    exact_mod_cast (show (((nativeCompleted p).degree (.inl (insertCore p i x)) : ℝ) +
      (nativeCompleted p).degree (.inl (insertCore p i y))) < G.maxDegree by
      nlinarith only [hx,hy,hl,lo,mul_pos (sub_pos.mpr ha) pos])
  · exact (notOld adj).elim
  · exact (notOld adj).elim
  · exact adj.elim

end Overfull.GeneralAssembly
