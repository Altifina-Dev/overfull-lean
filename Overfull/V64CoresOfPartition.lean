import Overfull.V64Cores

/-! The partition of Lemma 3.1 read off from the cells of the double cover.
A cell fixed by the sheet exchange gives an ordinary core. Two exchanged
cells give the two specified parts of one bipartite core. -/

namespace Overfull.V64.WeightedPartition

open Finset Overfull.Partition Overfull.DoubleCover Overfull.V64.WeightedRefinement
open scoped Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {G : Multigraph V E}

private abbrev ex : (V × Bool) ↪ (V × Bool) := exchange.toEmbedding

private theorem mem_side (W : Finset (V × Bool)) (b : Bool) (v : V) :
    v ∈ baseSide W b ↔ (v,b) ∈ W := by
  simp [baseSide]

omit [Fintype V] [DecidableEq V] in
private theorem mem_ex (W : Finset (V × Bool)) (v : V) (b : Bool) :
    (v,b) ∈ W.map ex ↔ (v,!b) ∈ W := by
  constructor
  · intro h
    obtain ⟨⟨u,c⟩,hy,eq⟩ := mem_map.mp h
    have e1 : u = v := congrArg Prod.fst eq
    have e2 : (!c) = b := congrArg Prod.snd eq
    subst e1
    subst e2
    simpa using hy
  · intro h
    refine mem_map.mpr ⟨(v,!b),h,?_⟩
    change ((v,!!b) : V × Bool) = (v,b)
    rw [Bool.not_not]

private theorem side_ex (W : Finset (V × Bool)) (b : Bool) :
    baseSide (W.map ex) b = baseSide W (!b) := by
  ext v
  rw [mem_side,mem_side,mem_ex]

omit [Fintype V] [DecidableEq V] in
private theorem ex_ex (W : Finset (V × Bool)) : (W.map ex).map ex = W := by
  ext ⟨v,b⟩
  rw [mem_ex,mem_ex,Bool.not_not]

omit [Fintype V] [DecidableEq V] in
private theorem fixed_ex {W : Finset (V × Bool)}
    (fixed : DoubleCover.flip ⁻¹' (W : Set (V × Bool)) = W) : W.map ex = W := by
  ext ⟨v,b⟩
  rw [mem_ex]
  exact Set.ext_iff.mp fixed (v,b)

/-- Lemma 3.1 in the terms of the manuscript, from the partition of the
double cover into cells. -/
theorem CorePartition.exists_coreSystem {r Δ : ℕ} {hr : 0 < r} {cap : G.MultiplicityLE r}
    {s : WalkScale} {ξ : ℝ} (P : CorePartition G (Δ := Δ) hr cap s ξ) :
    ∃ k, Nonempty (CoreSystem G Δ r ξ s.b s.ρ s.length k) := by
  have nonempty (W : Finset (V × Bool)) (hW : W ∈ P.parts) (b : Bool) : (baseSide W b).Nonempty := by
    have h := (P.size W hW b).2
    have pos : (0:ℝ) ≤ (Fintype.card V : ℝ)/6 := by positivity
    rw [← card_pos]
    exact_mod_cast pos.trans_lt h
  have notExc (W : Finset (V × Bool)) (hW : W ∈ P.parts) (v : V) (hv : v ∈ baseSide W false) :
      v ∉ P.exceptional := fun h => P.outside v h W hW hv
  have unique (W₁ W₂ : Finset (V × Bool)) (h₁ : W₁ ∈ P.parts) (h₂ : W₂ ∈ P.parts) (v : V)
      (v₁ : v ∈ baseSide W₁ false) (v₂ : v ∈ baseSide W₂ false) : W₁ = W₂ := by
    obtain ⟨W,_,uniq⟩ := (P.covers v).mp (notExc W₁ h₁ v v₁)
    exact (uniq W₁ ⟨h₁,v₁⟩).trans (uniq W₂ ⟨h₂,v₂⟩).symm
  let key (W : Finset (V × Bool)) : Finset V := baseSide W false ∪ baseSide W true
  have key_ex (W : Finset (V × Bool)) : key (W.map ex) = key W := by
    change baseSide (W.map ex) false ∪ baseSide (W.map ex) true = _
    rw [side_ex,side_ex]
    exact union_comm _ _
  have same_key (W₁ W₂ : Finset (V × Bool)) (h₁ : W₁ ∈ P.parts) (h₂ : W₂ ∈ P.parts)
      (eq : key W₁ = key W₂) : W₂ = W₁ ∨ W₂ = W₁.map ex := by
    obtain ⟨v,hv⟩ := nonempty W₁ h₁ false
    have inKey : v ∈ key W₂ := eq ▸ mem_union_left _ hv
    rcases mem_union.mp inKey with h | h
    · exact Or.inl (unique W₁ W₂ h₁ h₂ v hv h).symm
    · right
      have h' : v ∈ baseSide (W₂.map ex) false := by rw [side_ex]; exact h
      have e := unique W₁ (W₂.map ex) h₁ (P.exchange_closed W₂ h₂) v hv h'
      rw [e,ex_ex]
  let cellOf (v : V) : Finset (V × Bool) :=
    if h : v ∈ P.exceptional then ∅ else ((P.covers v).mp h).choose
  have cell_spec (v : V) (h : v ∉ P.exceptional) :
      cellOf v ∈ P.parts ∧ v ∈ baseSide (cellOf v) false := by
    simp only [cellOf,dite_eq_right h]
    exact ((P.covers v).mp h).choose_spec.1
  have cell_eq (v : V) (W : Finset (V × Bool)) (hW : W ∈ P.parts) (hv : v ∈ baseSide W false) :
      cellOf v = W :=
    unique _ _ (cell_spec v (notExc W hW v hv)).1 hW v (cell_spec v (notExc W hW v hv)).2 hv
  let cores : Finset (Finset V) := P.parts.image key
  let k := cores.card
  let idx : cores ≃ Fin k := cores.equivFin
  have keyMem (W : Finset (V × Bool)) (hW : W ∈ P.parts) : key W ∈ cores := mem_image_of_mem key hW
  let part (v : V) : Option (Fin k) :=
    if h : v ∈ P.exceptional then none else some (idx ⟨key (cellOf v),keyMem _ (cell_spec v h).1⟩)
  let rep (K : Finset V) : Finset (V × Bool) :=
    if h : ∃ W, W ∈ P.parts ∧ key W = K then h.choose else ∅
  have rep_spec (W : Finset (V × Bool)) (hW : W ∈ P.parts) :
      rep (key W) ∈ P.parts ∧ key (rep (key W)) = key W := by
    have h : ∃ W', W' ∈ P.parts ∧ key W' = key W := ⟨W,hW,rfl⟩
    simp only [rep,dite_eq_left h]
    exact h.choose_spec
  let side (v : V) : Bool := decide (cellOf v = rep (key (cellOf v)))
  let apartCell (W : Finset (V × Bool)) : Prop :=
    Disjoint (W : Set (V × Bool)) (DoubleCover.flip ⁻¹' W)
  let bip (i : Fin k) : Bool :=
    decide (∃ W, W ∈ P.parts ∧ key W = (idx.symm i).val ∧ apartCell W)
  have part_of_cell (W : Finset (V × Bool)) (hW : W ∈ P.parts) (v : V) (hv : v ∈ baseSide W false) :
      part v = some (idx ⟨key W,keyMem W hW⟩) := by
    have h := notExc W hW v hv
    simp only [part,dite_eq_right h]
    exact congrArg (fun x => some (idx x)) (Subtype.ext (congrArg key (cell_eq v W hW hv)))
  have part_some (v : V) (i : Fin k) (h : part v = some i) :
      v ∉ P.exceptional ∧ key (cellOf v) = (idx.symm i).val := by
    by_cases hx : v ∈ P.exceptional
    · simp [part,hx] at h
    · refine ⟨hx,?_⟩
      simp only [part,dite_eq_right hx,Option.some.injEq] at h
      rw [← h,Equiv.symm_apply_apply]
  have index_eq (W : Finset (V × Bool)) (hW : W ∈ P.parts) (i : Fin k)
      (eq : key W = (idx.symm i).val) : idx ⟨key W,keyMem W hW⟩ = i := by
    exact (Equiv.eq_symm_apply idx).mp (Subtype.ext eq)
  have fixed_not_apart (W : Finset (V × Bool)) (hW : W ∈ P.parts)
      (fixed : DoubleCover.flip ⁻¹' (W : Set (V × Bool)) = W) : ¬ apartCell W := by
    intro apart
    obtain ⟨v,hv⟩ := nonempty W hW false
    have m := (mem_side W false v).mp hv
    exact Set.disjoint_left.mp apart m (by rw [fixed]; exact m)
  have bip_iff (W : Finset (V × Bool)) (hW : W ∈ P.parts) :
      bip (idx ⟨key W,keyMem W hW⟩) = true ↔ apartCell W := by
    simp only [bip,decide_eq_true_eq,Equiv.symm_apply_apply]
    constructor
    · rintro ⟨W',hW',eq,ap⟩
      rcases same_key W W' hW hW' eq.symm with rfl | rfl
      · exact ap
      · rcases P.shape W hW with fixed | apart
        · rw [fixed_ex fixed] at ap
          exact ap
        · exact apart
    · intro ap
      exact ⟨W,hW,rfl,ap⟩
  have rep_cases (W : Finset (V × Bool)) (hW : W ∈ P.parts) :
      rep (key W) = W ∨ rep (key W) = W.map ex :=
    same_key W _ hW (rep_spec W hW).1 (rep_spec W hW).2.symm
  have ne_ex (W : Finset (V × Bool)) (hW : W ∈ P.parts) (apart : apartCell W) : W.map ex ≠ W := by
    intro eq
    obtain ⟨v,hv⟩ := nonempty W hW false
    have m := (mem_side W false v).mp hv
    have m' : (v,true) ∈ W.map ex := (mem_ex W v true).mpr m
    rw [eq] at m'
    exact Set.disjoint_left.mp apart m m'
  have apart_ex (W : Finset (V × Bool)) (hW : W ∈ P.parts) (apart : apartCell W) :
      apartCell (W.map ex) := by
    rcases P.shape (W.map ex) (P.exchange_closed W hW) with fixed | ap
    · have eq := fixed_ex fixed
      rw [ex_ex] at eq
      exact (ne_ex W hW apart eq.symm).elim
    · exact ap
  have side_fixed (W : Finset (V × Bool)) (hW : W ∈ P.parts)
      (fixed : DoubleCover.flip ⁻¹' (W : Set (V × Bool)) = W) (v : V) (hv : v ∈ baseSide W false) :
      side v = true := by
    simp only [side,cell_eq v W hW hv,decide_eq_true_eq]
    rcases rep_cases W hW with h | h
    · exact h.symm
    · rw [h,fixed_ex fixed]
  have side_apart (W : Finset (V × Bool)) (hW : W ∈ P.parts) (apart : apartCell W) (u v : V)
      (hu : u ∈ baseSide W false) (hv : v ∈ baseSide W true) : side u ≠ side v := by
    have hv' : v ∈ baseSide (W.map ex) false := by rw [side_ex]; exact hv
    have cu := cell_eq u W hW hu
    have cv := cell_eq v (W.map ex) (P.exchange_closed W hW) hv'
    simp only [side,cu,cv,key_ex]
    rcases rep_cases W hW with h | h
    · rw [h]
      simp [ne_ex W hW apart]
    · rw [h]
      simp [(ne_ex W hW apart).symm]
  have fixed_sides (W : Finset (V × Bool))
      (fixed : DoubleCover.flip ⁻¹' (W : Set (V × Bool)) = W) : baseSide W true = baseSide W false := by
    have h := side_ex W false
    rw [fixed_ex fixed] at h
    exact h.symm
  have rpos : (0:ℝ) < r := by exact_mod_cast hr
  refine ⟨k,⟨{
    part := part
    bip := bip
    side := side
    ordinary_side := ?_
    exceptional_size := ?_
    degree := ?_
    count := card_image_le.trans P.count.2
    count_four := fun h => card_image_le.trans (P.count_four h)
    size := ?_
    walks := ?_ }⟩⟩
  · intro v i h ord
    obtain ⟨hx,keyEq⟩ := part_some v i h
    obtain ⟨hW,hv⟩ := cell_spec v hx
    have ii := index_eq (cellOf v) hW i keyEq
    rcases P.shape (cellOf v) hW with fixed | apart
    · exact side_fixed (cellOf v) hW fixed v hv
    · have yes := (bip_iff (cellOf v) hW).mpr apart
      rw [ii,ord] at yes
      exact (Bool.false_ne_true yes).elim
  · have eq : (univ.filter fun v => part v = none) = P.exceptional := by
      ext v
      by_cases hx : v ∈ P.exceptional <;> simp [part,hx]
    rw [eq]
    exact P.exceptional_size
  · intro v i h
    obtain ⟨hx,keyEq⟩ := part_some v i h
    obtain ⟨hW,hv⟩ := cell_spec v hx
    have ii := index_eq (cellOf v) hW i keyEq
    have bound := P.degree (cellOf v) hW false v hv
    refine bound.trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _))
    intro u hu
    change u ∈ baseSide (cellOf v) true at hu
    refine mem_filter.mpr ⟨mem_univ _,h,?_,?_⟩
    · change part u = some i
      rcases P.shape (cellOf v) hW with fixed | apart
      · rw [fixed_sides (cellOf v) fixed] at hu
        rw [part_of_cell (cellOf v) hW u hu,ii]
      · have hu' : u ∈ baseSide ((cellOf v).map ex) false := by rw [side_ex]; exact hu
        rw [part_of_cell ((cellOf v).map ex) (P.exchange_closed _ hW) u hu']
        exact congrArg some (index_eq ((cellOf v).map ex) (P.exchange_closed _ hW) i
          ((key_ex (cellOf v)).trans keyEq))
    · intro yes
      rw [← ii] at yes
      exact side_apart (cellOf v) hW ((bip_iff (cellOf v) hW).mp yes) v u hv hu
  · intro i t ht
    have inCores := (idx.symm i).property
    obtain ⟨W,hW,keyW⟩ := mem_image.mp inCores
    have ii := index_eq W hW i keyW
    obtain ⟨hR,keyR⟩ := rep_spec W hW
    let R := rep (key W)
    have repR : rep (key R) = R := by
      change rep (key (rep (key W))) = rep (key W)
      rw [keyR]
    have iR := index_eq R hR i (keyR.trans keyW)
    suffices choice : ∃ W₀, W₀ ∈ P.parts ∧
        (univ.filter fun v => part v = some i ∧ side v = t) = baseSide W₀ false by
      obtain ⟨W₀,h₀,eq⟩ := choice
      rw [eq]
      exact P.size W₀ h₀ false
    cases t with
    | true =>
      refine ⟨R,hR,?_⟩
      ext v
      rw [mem_filter]
      constructor
      · rintro ⟨_,pv,sv⟩
        obtain ⟨hx,keyEq⟩ := part_some v i pv
        have cell : cellOf v = rep (key (cellOf v)) := by simpa [side] using sv
        have same : key (cellOf v) = key W := keyEq.trans keyW.symm
        rw [same] at cell
        rw [show R = cellOf v from cell.symm]
        exact (cell_spec v hx).2
      · intro hv
        refine ⟨mem_univ _,?_,?_⟩
        · rw [part_of_cell R hR v hv,iR]
        · simp only [side,cell_eq v R hR hv,repR,decide_true]
    | false =>
      have yes : bip i = true := ht.resolve_right (by decide)
      rw [← ii] at yes
      have apartW := (bip_iff W hW).mp yes
      have apartR : apartCell R := by
        rcases rep_cases W hW with h | h
        · change apartCell (rep (key W))
          rw [h]
          exact apartW
        · change apartCell (rep (key W))
          rw [h]
          exact apart_ex W hW apartW
      refine ⟨R.map ex,P.exchange_closed R hR,?_⟩
      ext v
      rw [mem_filter]
      constructor
      · rintro ⟨_,pv,sv⟩
        obtain ⟨hx,keyEq⟩ := part_some v i pv
        obtain ⟨hC,hv⟩ := cell_spec v hx
        have same : key R = key (cellOf v) := (keyR.trans keyW).trans keyEq.symm
        rcases same_key R (cellOf v) hR hC same with h | h
        · have bad : side v = true := by
            simp only [side,h,repR,decide_true]
          rw [bad] at sv
          exact absurd sv (by decide)
        · rw [← h]
          exact hv
      · intro hv
        have hC := P.exchange_closed R hR
        refine ⟨mem_univ _,?_,?_⟩
        · rw [part_of_cell (R.map ex) hC v hv]
          exact congrArg some (index_eq _ hC i ((key_ex R).trans (keyR.trans keyW)))
        · simp only [side,cell_eq v (R.map ex) hC hv,key_ex,repR,decide_eq_false_iff_not]
          exact ne_ex R hR apartR
  · intro i u v link
    obtain ⟨pu,pv,sides⟩ := link
    obtain ⟨hxu,keyU⟩ := part_some u i pu
    obtain ⟨hxv,keyV⟩ := part_some v i pv
    obtain ⟨hW,hu⟩ := cell_spec u hxu
    obtain ⟨hC,hv⟩ := cell_spec v hxv
    have ii := index_eq (cellOf u) hW i keyU
    have same : key (cellOf u) = key (cellOf v) := keyU.trans keyV.symm
    have heavyBound (x y : V) (adj : (WeightedWalks.heavyGraph
        (WeightedWalks.bundleWeights G hr cap) s.rho_pos).Adj x y) :
        s.ρ * r ≤ (G.multiplicity x y : ℝ) := (le_div_iff₀ rpos).mp adj
    rcases P.shape (cellOf u) hW with fixed | apart
    · have cv : cellOf v = cellOf u := by
        rcases same_key (cellOf u) (cellOf v) hW hC same with h | h
        · exact h
        · rw [h,fixed_ex fixed]
      rw [cv] at hv
      have ord : ¬ bip i = true := by
        intro yes
        rw [← ii] at yes
        exact fixed_not_apart (cellOf u) hW fixed ((bip_iff (cellOf u) hW).mp yes)
      let S : Set V := shore (↑(cellOf u) : Set (V × Bool)) false
      have inS (x : V) (hx : x ∈ S) : x ∈ baseSide (cellOf u) false := (mem_side _ false x).mpr hx
      let H := (WeightedWalks.heavyGraph (WeightedWalks.bundleWeights G hr cap) s.rho_pos).induce S
      let f : H →g (CoreLabels.heavyGraph ⟨part,bip,side⟩ G (s.ρ * r) i) :=
        { toFun := fun x => x.val
          map_rel' := by
            intro x y adj
            have adj' : (WeightedWalks.heavyGraph (WeightedWalks.bundleWeights G hr cap)
                s.rho_pos).Adj x.val y.val := adj
            refine ⟨adj'.ne,⟨?_,?_,fun yes => (ord yes).elim⟩,heavyBound _ _ adj'⟩
            · change part x.val = some i
              rw [part_of_cell (cellOf u) hW x.val (inS _ x.property),ii]
            · change part y.val = some i
              rw [part_of_cell (cellOf u) hW y.val (inS _ y.property),ii] }
      have base := P.ordinary (cellOf u) hW fixed ⟨u,(mem_side _ false u).mp hu⟩
        ⟨v,(mem_side _ false v).mp hv⟩
      refine base.trans ?_
      exact_mod_cast @walkCount_le_of_injective _ _ _ _ _
        (fun a b => Classical.propDecidable (a = b)) _ _ _ _ f Subtype.val_injective s.length
        ⟨u,(mem_side _ false u).mp hu⟩ ⟨v,(mem_side _ false v).mp hv⟩
    · have yes : bip i = true := by
        rw [← ii]
        exact (bip_iff (cellOf u) hW).mpr apart
      have differ := sides yes
      have cv : cellOf v = (cellOf u).map ex := by
        rcases same_key (cellOf u) (cellOf v) hW hC same with h | h
        · exfalso
          apply differ
          simp only [side,h]
        · exact h
      rw [cv,side_ex] at hv
      let S₀ : Set V := shore (↑(cellOf u) : Set (V × Bool)) false
      let S₁ : Set V := shore (↑(cellOf u) : Set (V × Bool)) true
      have in0 (x : V) (hx : x ∈ S₀) : x ∈ baseSide (cellOf u) false := (mem_side _ false x).mpr hx
      have in1 (x : V) (hx : x ∈ S₁) : x ∈ baseSide (cellOf u) true := (mem_side _ true x).mpr hx
      have part0 (x : V) (hx : x ∈ S₀) : part x = some i := by
        rw [part_of_cell (cellOf u) hW x (in0 x hx),ii]
      have part1 (x : V) (hx : x ∈ S₁) : part x = some i := by
        have hx' : x ∈ baseSide ((cellOf u).map ex) false := by rw [side_ex]; exact in1 x hx
        rw [part_of_cell ((cellOf u).map ex) (P.exchange_closed _ hW) x hx']
        exact congrArg some (index_eq ((cellOf u).map ex) (P.exchange_closed _ hW) i
          ((key_ex (cellOf u)).trans keyU))
      let H := crossingGraph (WeightedWalks.heavyGraph (WeightedWalks.bundleWeights G hr cap)
        s.rho_pos) S₀ S₁
      let f : H →g (CoreLabels.heavyGraph ⟨part,bip,side⟩ G (s.ρ * r) i) :=
        { toFun := fun x => x.val
          map_rel' := by
            intro x y adj
            obtain ⟨adj',across⟩ := adj
            refine ⟨adj'.ne,?_,heavyBound _ _ adj'⟩
            rcases across with ⟨hx,hy⟩ | ⟨hx,hy⟩
            · exact ⟨part0 _ hx,part1 _ hy,fun _ =>
                side_apart (cellOf u) hW apart x.val y.val (in0 _ hx) (in1 _ hy)⟩
            · exact ⟨part1 _ hx,part0 _ hy,fun _ =>
                (side_apart (cellOf u) hW apart y.val x.val (in0 _ hy) (in1 _ hx)).symm⟩ }
      have base := P.bipartite (cellOf u) hW apart ⟨u,(mem_side _ false u).mp hu⟩
        ⟨v,(mem_side _ true v).mp hv⟩
      refine base.trans ?_
      exact_mod_cast @walkCount_le_of_injective _ _ _ _ _
        (fun a b => Classical.propDecidable (a = b)) _ _ _ _ f Subtype.val_injective s.length
        ⟨u,Or.inl ((mem_side _ false u).mp hu)⟩ ⟨v,Or.inr ((mem_side _ true v).mp hv)⟩

/-- Lemma 3.1. For a prescribed tolerance `ξ(b,ρ,L)` there are `ε > 0` and a
list of twenty admissible triples such that every multigraph in the stated
range has, for some triple of the list, a partition into an exceptional set,
ordinary cores and bipartite cores with the four properties of the lemma. -/
theorem partition_into_cores (ξ : ℝ → ℝ → ℕ → ℝ) {c : ℝ} (cp : 0 < c) (c1 : c < 1)
    (pos : ∀ b ρ L, 0 < b → b ≤ 1 → 0 < ρ → ρ ≤ 1 → 3 ≤ L → Odd L → 0 < ξ b ρ L) :
    ∃ ε > (0:ℝ), ∃ list : Fin 20 → ℝ × ℝ × ℕ,
      (∀ j, 0 < (list j).1 ∧ (list j).1 ≤ 1 ∧ 0 < (list j).2.1 ∧ (list j).2.1 ≤ 1 ∧
        3 ≤ (list j).2.2 ∧ Odd (list j).2.2) ∧
      ∀ (V E : Type) [Fintype V] [Fintype E] (G : Multigraph V E) (r D : ℕ),
        0 < r → 0 < D → G.MultiplicityLE r → 0 < Fintype.card V → G.maxDegree ≤ D →
        D ≤ r * (Fintype.card V - 1) → (Fintype.card V : ℝ) ≤ (6 - c) * ((D : ℝ) / r) →
        (∑ v, ((D - G.degree v : ℕ) : ℝ)) ≤ ε * Fintype.card V * D →
        ∃ j k, Nonempty (CoreSystem G D r (ξ (list j).1 (list j).2.1 (list j).2.2)
          (list j).1 (list j).2.1 (list j).2.2 k) := by
  obtain ⟨ε,εpos,scales,construct⟩ := sparse_partition.{0,0} ξ cp c1 pos
  refine ⟨ε,εpos,fun j => ((scales j).b,(scales j).ρ,(scales j).length),
    fun j => (scales j).acceptable,?_⟩
  intro V E _ _ G r D hr hD cap order degrees room dense deficiency
  obtain ⟨j,⟨P⟩⟩ := construct V E G r D hr hD cap (by exact_mod_cast order) degrees room dense
    deficiency
  obtain ⟨k,system⟩ := P.exists_coreSystem
  exact ⟨j,k,system⟩

end Overfull.V64.WeightedPartition
