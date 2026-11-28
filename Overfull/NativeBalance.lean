import Overfull.ExteriorLabels
import Overfull.ExteriorParity

/-! Numerical inputs for applying the signed balancing lemma to the
completed exterior: even missing counts, the leaf parity, and the exact
signed targets. -/

namespace Overfull.GeneralAssembly
open Finset SimpleGraph Partition KempeSelection PaletteBounds BalancePaletteCounts
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m h b : ℝ} {L : ℕ} (p : BasePartition G m h b L)

private theorem hit_iff_range {X : Type*} {K : SimpleGraph X} {d : ℕ}
    (f : K.lineGraph.Coloring (Fin d)) (v : X) (c : Fin d) :
    hit f v c ↔ c ∈ Set.range (incidentColor _ f v) := by
  constructor
  · rintro ⟨e,he,hc⟩; exact ⟨⟨e.val,e.property,he⟩,hc⟩
  · rintro ⟨e,he⟩; exact ⟨⟨e.val,e.property.1⟩,e.property.2,he⟩

theorem even_missing_after (f : (boundaryGraph G G.maxDegree (part p)).lineGraph.Coloring (Fin G.maxDegree))
    (g : (nativeCompleted p).lineGraph.Coloring (Fin G.maxDegree))
    (keep : ∀ e, g ⟨e.val,edgeSet_mono (boundary_le_native p) e.property⟩=f e)
    (even : ∀ i c, Even (univ.filter fun v => part p v=some i ∧
      c ∉ Set.range (incidentColor _ f (.inl v))).card) (i : Component p) (c : Fin G.maxDegree) :
    Even ((coreOrder p i : ℤ) - covered g (corePoints p i) univ c) := by
  let E := (univ : Finset (Fin (coreOrder p i))).map (corePoints p i)
  let old := univ.filter (fun x : Fin (coreOrder p i) => ¬hit f (corePoints p i x) c)
  have missed : old.map (insertCore p i).toEmbedding = univ.filter (fun v =>
      part p v=some (Fintype.equivFin (Component p) i) ∧ c ∉ Set.range (incidentColor _ f (.inl v))) := by
    ext v
    constructor
    · intro hv
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
      exact mem_filter.mpr ⟨mem_univ _,tag_insert p i x,fun h => (mem_filter.mp hx).2 ((hit_iff_range ..).mpr h)⟩
    · intro hv
      obtain ⟨tag,notHit⟩ := (mem_filter.mp hv).2
      obtain ⟨x,rfl⟩ := tag_has_point p tag
      exact mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,fun hx => notHit ((hit_iff_range ..).mp hx)⟩,rfl⟩
  have oldEven := even ((Fintype.equivFin (Component p)) i) c
  rw [←missed,card_map] at oldEven
  have split := card_filter_add_card_filter_not (s := (univ : Finset (Fin (coreOrder p i))))
    (fun x => hit f (corePoints p i x) c)
  change _ + old.card = _ at split
  rw [card_univ,Fintype.card_fin] at split
  have doubled := ExteriorParity.insertion_parity _ _ (boundary_le_native p) f g keep E (by
    rintro (u|u) (v|v) adj notOld
    · have same : ∃ j, part p u=some j ∧ part p v=some j := by
        by_contra none; exact notOld ⟨adj.1,none⟩
      obtain ⟨j,hu,hv⟩ := same
      rw [←tag_image p i,←tag_image p i]
      simp [completedTag,hu,hv]
    · exact (notOld adj).elim
    · exact (notOld adj).elim
    · exact adj.elim) c
  change Even (((E.filter (fun v => hit g v c)).card:ℤ) - (E.filter (fun v => hit f v c)).card) at doubled
  dsimp [E] at doubled
  rw [covered_image,covered_image] at doubled
  have same : (univ.filter (fun x => hit f (corePoints p i x) c)).card = covered f (corePoints p i) univ c := by
    simp only [covered,hit_iff_endpoint]
  rw [same] at split
  obtain ⟨q,hq⟩ := oldEven
  obtain ⟨r,hr⟩ := doubled
  exact ⟨(q:ℤ)-r,by omega⟩

private theorem all_plain {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]
    {H : SimpleGraph X} [DecidableRel H.Adj] {d : ℕ}
    (f : H.lineGraph.Coloring (Fin d)) (c : Fin d) (lab : X → K) :
    (∑ j, partScore f c lab j (fun _ => true)) = 2*((colorClass f c).card:ℤ) := by
  simp only [partScore,weightedCoverage,sideWeight,ite_true]
  rw [sum_comm]
  have set : univ.filter (fun v => hit f v c) = endpoints f c := by ext; simp [hit_iff_endpoint]
  simp [set,card_endpoints]

theorem original_common (g : (nativeCompleted p).lineGraph.Coloring (Fin G.maxDegree))
    (even : ∀ i c, Even ((coreOrder p i : ℤ) - covered g (corePoints p i) univ c))
    (j : Option (Component p)) (a c : Fin G.maxDegree) :
    Even (partScore g a (completedTag p) (some j) (fun _ => true) -
      partScore g c (completedTag p) (some j) (fun _ => true)) := by
  let m (c : Fin G.maxDegree) (j : Option (Option (Component p))) :=
    partScore g c (completedTag p) j (fun _ => true)
  have orig (i : Component p) : Even (m a (some (some i))-m c (some (some i))) := by
    obtain ⟨u,hu⟩ := even i a
    obtain ⟨v,hv⟩ := even i c
    dsimp [m]; rw [native_plain,native_plain]
    exact ⟨v-u,by omega⟩
  cases j with
  | some i => exact orig i
  | none =>
    have total (c : Fin G.maxDegree) : m c none + (m c (some none) + ∑ i, m c (some (some i))) =
        2*((colorClass g c).card:ℤ) := by
      simpa only [Fintype.sum_option] using all_plain g c (completedTag p)
    have sat : m a none=m c none := by
      simp only [m,partScore,weightedCoverage,sum_filter]
      apply sum_congr rfl
      intro v _
      by_cases hn : completedTag p v=none
      · simp [native_saturated p g hn a,native_saturated p g hn c]
      · simp [hn]
    choose z hz using orig
    have others : (∑ i, m a (some (some i))) - (∑ i, m c (some (some i))) = (∑ i,z i)+(∑ i,z i) := by
      rw [←sum_sub_distrib,←sum_add_distrib]
      exact sum_congr rfl (fun i _ => hz i)
    have ha := total a
    have hc := total c
    change Even (m a (some none)-m c (some none))
    exact ⟨((colorClass g a).card:ℤ)-(colorClass g c).card-(∑ i,z i),by omega⟩

noncomputable def nativeTarget (W : p.bipartite) : ℤ :=
  ((taggedSide p W false).card:ℤ) - (taggedSide p W true).card

theorem native_target_data (g : (nativeCompleted p).lineGraph.Coloring (Fin G.maxDegree))
    (W : p.bipartite) (even : ∀ c, Even ((coreOrder p (.inr W) : ℤ) - covered g (corePoints p (.inr W)) univ c)) :
    (∀ c, Even (partScore g c (completedTag p) (some (some (.inr W))) (completedSide p) - nativeTarget p W)) ∧
    (∑ c, partScore g c (completedTag p) (some (some (.inr W))) (completedSide p)) =
      (G.maxDegree:ℤ)*nativeTarget p W := by
  let i : Component p := .inr W
  let A := taggedSide p W false
  let B := taggedSide p W true
  let J := finiteCore p i
  have fits := shape_fits p i
  change Disjoint A B ∧ A ∪ B=univ ∧ _ at fits
  have cards : A.card+B.card=coreOrder p i := by rw [←card_union_of_disjoint fits.1,fits.2.1,card_univ,Fintype.card_fin]
  constructor
  · intro c
    rw [native_score]
    change Even (((covered g (corePoints p i) A c:ℤ)-covered g (corePoints p i) B c)-((A.card:ℤ)-B.card))
    have join := covered_partition g (corePoints p i) A B fits.1 fits.2.1 c
    obtain ⟨q,hq⟩ := even c
    change (coreOrder p i:ℤ)-covered g (corePoints p i) univ c=q+q at hq
    exact ⟨(B.card:ℤ)-covered g (corePoints p i) B c-q,by omega⟩
  · simp_rw [native_score]
    rw [sum_sub_distrib]
    change (∑ c,(covered g (corePoints p i) A c:ℤ)) - (∑ c,(covered g (corePoints p i) B c:ℤ))=
      (G.maxDegree:ℤ)*((A.card:ℤ)-B.card)
    have count (T : Finset (Fin (coreOrder p i))) :
        (∑ c, (covered g (corePoints p i) T c:ℤ)) + (∑ x∈T,(J.degree x:ℤ)) = (T.card:ℤ)*G.maxDegree := by
      rw [← Nat.cast_sum,covered_degree_sum,Nat.cast_sum,← sum_add_distrib]
      calc
        _ = ∑ _x ∈ T, (G.maxDegree:ℤ) := by
          apply sum_congr rfl
          intro x _
          exact_mod_cast completed_degree_inside p i x
        _ = _ := by simp
    have bip : J.IsBipartiteWith (↑A) (↑B) := ⟨Finset.disjoint_coe.mpr fits.1,fun {_ _} h => fits.2.2 _ _ h⟩
    have same : (∑ v ∈ A,(J.degree v:ℤ)) = ∑ v ∈ B,(J.degree v:ℤ) := by
      exact_mod_cast isBipartiteWith_sum_degrees_eq bip
    nlinarith only [count A,count B,same]

end Overfull.GeneralAssembly
