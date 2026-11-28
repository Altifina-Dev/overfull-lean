import Overfull.CaoChenAdjacency
import Overfull.CriticalDegreeInputs

/-! Missing colours and colours leading to a low vertex, as used in the
first paper of Cao and Chen. All counts here concern the given colouring
of the graph with one edge deleted. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (c : PEC G (Fin D))

noncomputable def badColours (q : ℝ) (v : V) : Finset (Fin D) :=
  univ.filter fun b => c.IsFree v b ∨ ∃ w, c.col v w=some b ∧ (G.degree w:ℝ)<q

theorem low_fan_tips {x y : V} (hole : Hole c x y) (notcolor : ¬G.lineGraph.Colorable D)
    (maxdeg : G.maxDegree≤D) (s : Finset V) (e : ℝ)
    (tip : ∀ z∈s, Tip c x y z) (low : ∀ z∈s, (G.degree z:ℝ)≤(1-e)*D) :
    s.card*(e*D)≤(D:ℝ) := by
  classical
  have center := hole.endpoint c
  have limit := (G.degree_le_maxDegree x).trans maxdeg
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<(missing c x).card by omega)
  have dis : (s : Set V).PairwiseDisjoint (missing c) := by
    intro z hz w hw zw
    apply Finset.disjoint_left.mpr
    intro b zb wb
    exact tips_disjoint hole notcolor (tip z hz) (tip w hw) zw ((mem_missing ..).mp ha)
      ((mem_missing ..).mp zb) ((mem_missing ..).mp wb)
  have fits := card_le_univ (s.biUnion (missing c))
  rw [card_biUnion dis,Fintype.card_fin] at fits
  have sum := sum_le_sum (s:=s) (f:=fun _ => e*D) (g:=fun z => ((missing c z).card:ℝ)) (by
    intro z hz
    have missing : (D:ℝ)≤((missing c z).card:ℝ)+G.degree z := by exact_mod_cast missing_degree c z
    linarith [low z hz])
  rw [sum_const,nsmul_eq_mul] at sum
  exact sum.trans (by exact_mod_cast fits)

omit [DecidableEq V] in
/-- Away from the deleted edge the number of bad colours is exactly the
degree deficiency plus the number of low neighbours. -/
theorem bad_colours_card {x y z : V} (hole : Hole c x y) (zx : z≠x) (zy : z≠y) (q : ℝ) :
    (badColours c q z).card + G.degree z =
      D+(CriticalDischarging.lowerNeighbors G q z).card := by
  classical
  let used := (missing c z)ᶜ
  let f := neighborColor c z
  have onto {w : V} (hw : G.Adj z w) : ∃ b : ↥used, f b=w := by
    have edge := hole.2.2 z w hw (fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h,_⟩|⟨h,_⟩
      · exact zx h
      · exact zy h)
    obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp edge
    have free : b∉missing c z := fun h => (mem_missing c z b).mp h w hb
    let b' : ↥used := ⟨b,mem_compl.mpr free⟩
    exact ⟨b',c.col_proper (neighborColor_eq c z b') hb⟩
  have all : (univ.map f) = G.neighborFinset z := by
    ext w
    constructor
    · intro hw
      obtain ⟨b,_,rfl⟩ := mem_map.mp hw
      exact (G.mem_neighborFinset ..).mpr (c.col_adj (neighborColor_eq c z b))
    · intro hw
      obtain ⟨b,rfl⟩ := onto ((G.mem_neighborFinset ..).mp hw)
      exact mem_map.mpr ⟨b,mem_univ _,rfl⟩
  let S := (univ : Finset ↥used).filter (fun b => (G.degree (f b):ℝ)<q)
  have low : S.map f = CriticalDischarging.lowerNeighbors G q z := by
    ext w
    rw [CriticalDischarging.lowerNeighbors,mem_filter,←all]
    simp only [S,mem_map,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨⟨b,rfl⟩,hb⟩
    · rintro ⟨⟨b,rfl⟩,hb⟩
      exact ⟨b,hb,rfl⟩
  let present := S.map (Function.Embedding.subtype fun b => b∈used)
  have part : badColours c q z=missing c z ∪ present := by
    ext b
    simp only [badColours,mem_filter,mem_univ,true_and,mem_union,mem_missing,present,mem_map]
    constructor
    · rintro (free|⟨w,edge,hw⟩)
      · exact Or.inl free
      · have ub : b∈used := mem_compl.mpr (fun h => (mem_missing ..).mp h w edge)
        let p : ↥used := ⟨b,ub⟩
        have same : f p=w := c.col_proper (neighborColor_eq c z p) edge
        exact Or.inr ⟨p,mem_filter.mpr ⟨mem_univ _,same.symm ▸ hw⟩,rfl⟩
    · rintro (free|⟨p,hp,rfl⟩)
      · exact Or.inl free
      · exact Or.inr ⟨f p,neighborColor_eq c z p,(mem_filter.mp hp).2⟩
  have sep : Disjoint (missing c z) present := by
    apply Finset.disjoint_left.mpr
    intro b hm hp
    obtain ⟨p,_,rfl⟩ := mem_map.mp hp
    exact (mem_compl.mp p.property) hm
  rw [part,card_union_of_disjoint sep]
  have ac := congrArg Finset.card all
  have lc := congrArg Finset.card low
  simp only [card_map,card_univ,Fintype.card_coe,card_compl,Fintype.card_fin,
    G.card_neighborFinset_eq_degree] at ac lc
  have bound := card_le_univ (missing c z)
  rw [Fintype.card_fin] at bound
  simp only [present,card_map]
  omega

end Overfull.CaoChen
