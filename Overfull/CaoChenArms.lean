import Overfull.CaoChenBranches

/-! Extract many disjoint two-edge arms, with the first color on each arm
already missing at the original low vertex. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing CriticalDischarging
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

structure Arms (k q : ℕ) (c : PEC G (Fin G.maxDegree)) (x y z : V) where
  inner : Fin q ↪ V
  tip : Fin q ↪ V
  stem : Fin q → Fin G.maxDegree
  terminal : Fin q → Fin G.maxDegree
  first : ∀ i, c.col z (inner i)=some (stem i)
  second : ∀ i, c.col (inner i) (tip i)=some (terminal i)
  stem_free : ∀ i, c.IsFree x (stem i)
  inner_ne : ∀ i, inner i≠y
  tip_low : ∀ i, G.degree (tip i)<k
  tip_out : ∀ i, tip i∉closed G y ∧ tip i∉closed G z

/-- A cap depending only on the number of requested arms and the low-degree
cutoff suffices. The injection on the inner vertices makes the stem colors
pairwise distinct. No coloring assumption on the terminal edges is imposed. -/
theorem many_arms (crit : Critical G) {k q : ℕ} (two : 2≤k) (large : 2*k≤G.maxDegree)
    {x y z : V} (c : PEC G (Fin G.maxDegree)) (hole : Hole c y x) (low : G.degree x≤k)
    {α : Fin G.maxDegree} (yz : c.col y z=some α)
    (many : (2*k+q)*k<(localLow G k z).card) : Nonempty (Arms G k q c x y z) := by
  classical
  let T := outerTips G k c x y z
  have chosen (t : T) : ∃ w∈goodInner G c x y z, G.Adj w t.val := (mem_filter.mp t.property).2.2.2
  let mid (t : T) := (chosen t).choose
  have mp (t : T) : mid t∈goodInner G c x y z ∧ G.Adj (mid t) t.val := (chosen t).choose_spec
  let M := (univ : Finset T).image mid
  have lowT (t : T) : G.degree t.val<k := (mem_filter.mp (mem_filter.mp t.property).1).2.1
  let L (v : V) := (closed G v).filter (fun w => G.degree w≤k)
  have cover : T ⊆ M.biUnion L := by
    intro t ht
    let a : T := ⟨t,ht⟩
    exact mem_biUnion.mpr ⟨mid a,mem_image_of_mem mid (mem_univ a),
      mem_filter.mpr ⟨mem_insert_of_mem ((G.mem_neighborFinset ..).mpr (mp a).2),(lowT a).le⟩⟩
  have upper := (card_le_card cover).trans (card_biUnion_le_card_mul M L (k-1)
      (fun v _ => closed_low G crit two large v))
  have loss := outer_loss G crit two large c hole low yz
  change (localLow G k z).card≤k*(k-1)+T.card at loss
  have big : k+q≤M.card := by
    by_contra! small
    have a : M.card*(k-1)≤(k+q)*k := Nat.mul_le_mul small.le (by omega)
    have b : k*(k-1)≤k*k := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have origin (w : M) : ∃ t : T, mid t=w.val := by simpa [M] using w.property
  let tipOf (w : M) := (origin w).choose
  have raw (w : M) : w.val∈goodInner G c x y z ∧ G.Adj w.val (tipOf w).val := by
    have eq : mid (tipOf w)=w.val := (origin w).choose_spec
    simpa only [eq] using mp (tipOf w)
  have color (w : M) : ∃ b∈baseColors G c x y, c.col z w.val=some b := (mem_filter.mp (raw w).1).2.2
  let stem (w : M) := (color w).choose
  have col (w : M) : c.col z w.val=some (stem w) := (color w).choose_spec.2
  let good := (univ : Finset M).filter (fun w => stem w∈missing c x)
  let bad := (univ : Finset M).filter (fun w => stem w∉missing c x)
  have extra : bad.card≤k := by
    have h := card_le_card_of_injOn stem (s:=bad) (t:=(missing c x)ᶜ)
      (fun w hw => mem_compl.mpr (mem_filter.mp hw).2)
      (fun a _ b _ eq => Subtype.ext (c.col_proper ((col a).trans (congrArg some eq)) (col b)))
    exact h.trans ((used_le_degree c x).trans low)
  have partition : good.card+bad.card=M.card := by
    simpa [good,bad] using card_filter_add_card_filter_not (s:=(univ : Finset M)) (p:=fun w => stem w∈missing c x)
  obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq (s:=good) (show q≤good.card by omega)
  let E : Fin q ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using hcard : Fintype.card ↥S=q)).symm
  let W (i : Fin q) := (E i).val
  have winj : Function.Injective W := fun _ _ eq => E.injective (Subtype.ext eq)
  let inn : Fin q ↪ V := ⟨fun i => (W i).val,Subtype.val_injective.comp winj⟩
  let top : Fin q ↪ V := ⟨fun i => (tipOf (W i)).val,by
    intro i j eq
    apply winj
    apply Subtype.ext
    exact ((origin (W i)).choose_spec).symm.trans ((congrArg mid (Subtype.ext eq)).trans (origin (W j)).choose_spec)⟩
  have outer (i : Fin q) := (mem_filter.mp (tipOf (W i)).property).2
  have ed (i : Fin q) : ∃ γ, c.col (inn i) (top i)=some γ := by
    have off : top i∉closed G y := (outer i).2.1
    have ay : top i≠y := fun eq => off (by rw [eq]; exact mem_insert_self ..)
    have ax : top i≠x := fun eq => off (by rw [eq]; exact mem_insert_of_mem ((G.mem_neighborFinset ..).mpr hole.1))
    exact Option.ne_none_iff_exists'.mp (hole.2.2 _ _ (raw (W i)).2
      (fun h => (Sym2.eq_iff.mp h).elim (fun a => ax a.2) (fun b => ay b.2)))
  refine ⟨⟨inn,top,fun i => stem (W i),fun i => (ed i).choose,fun i => col _,fun i => (ed i).choose_spec,
    fun i => (mem_missing c _ _).mp (mem_filter.mp (hS (E i).property)).2,
    fun i => (mem_filter.mp (raw (W i)).1).2.1,fun i => lowT _,fun i => ⟨(outer i).2.1,(outer i).1⟩⟩⟩

end Overfull.CaoChen
