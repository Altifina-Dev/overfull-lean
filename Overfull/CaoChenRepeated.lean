import Overfull.CaoChenDistinct
import Overfull.CaoChenInterchange

/-! For many arms ending in the same color, two independent Kempe changes
make the two selected terminal colors fresh while fixing the common hub. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private theorem spare_color {D : ℕ} (c : PEC G (Fin D)) (S : Finset V) (F : Finset (Fin D))
    (k : ℕ) (degrees : ∀ v∈S, G.degree v≤k) (large : S.card*k+F.card<D) :
    ∃ δ, δ∉F ∧ ∀ v∈S, c.IsFree v δ := by
  classical
  let U := S.biUnion (fun v => (missing c v)ᶜ)
  have cap : U.card≤S.card*k := card_biUnion_le_card_mul S _ k
    (fun v hv => (used_le_degree c v).trans (degrees v hv))
  have hs := card_union_le U F
  have pos : 0<(U ∪ F)ᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨δ,hδ⟩ := card_pos.mp pos
  have off := mem_compl.mp hδ
  refine ⟨δ,fun h => off (mem_union_right _ h),fun v hv => ?_⟩
  apply (mem_missing c _ _).mp
  by_contra h
  exact off (mem_union_left F (mem_biUnion.mpr ⟨v,hv,mem_compl.mpr h⟩))

private structure Spare {k q : ℕ} {c : PEC G (Fin G.maxDegree)} {x y z : V}
    (P : Arms G k q c x y z) (α γ δ : Fin G.maxDegree) : Prop where
  at_x : c.IsFree x δ
  at_tip : ∀ i, c.IsFree (P.tip i) δ
  base : δ≠α
  term : δ≠γ
  stem : ∀ i, δ≠P.stem i

private theorem two_spares {k q : ℕ} {c : PEC G (Fin G.maxDegree)} {x y z : V}
    (P : Arms G k q c x y z) (α γ : Fin G.maxDegree) (low : G.degree x≤k)
    (large : (q+1)*k+(q+3)<G.maxDegree) :
    ∃ a b, a≠b ∧ Spare G P α γ a ∧ Spare G P α γ b := by
  classical
  let S := insert x (univ.image P.tip)
  let F := insert α (insert γ (univ.image P.stem))
  have sc : S.card≤q+1 := (card_insert_le ..).trans (by
    have h := card_image_le (s:=univ) (f:=P.tip)
    simpa using Nat.add_le_add_right h 1)
  have fc : F.card≤q+2 := by
    have h := card_image_le (s:=univ) (f:=P.stem)
    have a := card_insert_le γ (univ.image P.stem)
    have b := card_insert_le α (insert γ (univ.image P.stem))
    simp only [card_univ,Fintype.card_fin] at h
    change (insert α (insert γ (univ.image P.stem))).card≤q+2
    omega
  have small (v : V) (h : v∈S) : G.degree v≤k := by
    rcases mem_insert.mp h with rfl|h
    · exact low
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (P.tip_low i).le
  have mult := Nat.mul_le_mul_right k sc
  have cast (δ : Fin G.maxDegree) (no : δ∉F) (free : ∀ v∈S, c.IsFree v δ) : Spare G P α γ δ :=
    ⟨free x (mem_insert_self ..),fun i => free _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))),
     fun eq => no (mem_insert.mpr (Or.inl eq)),fun eq => no (mem_insert_of_mem (mem_insert.mpr (Or.inl eq))),
     fun i eq => no (mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ i,eq.symm⟩)))⟩
  obtain ⟨a,na,fa⟩ := spare_color G c S F k small (by omega)
  have inc := card_insert_le a F
  obtain ⟨b,nb,fb⟩ := spare_color G c S (insert a F) k small (by omega)
  exact ⟨a,b,fun eq => nb (mem_insert.mpr (Or.inl eq.symm)),cast a na fa,
    cast b (fun h => nb (mem_insert_of_mem h)) fb⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem guards {I : Type} [DecidableEq I] {D : ℕ} (c : PEC G (Fin D))
    (P : I ↪ V) (S : Finset I) (roots : Finset V) (a b : Fin D)
    (free : ∀ i∈S, c.IsFree (P i) a) :
    (S.filter (fun i => ∃ v∈roots, (c.kempeGraph a b).Reachable v (P i))).card≤roots.card*2 := by
  classical
  let H := c.kempeGraph a b
  let set (v : V) := S.filter (fun i => H.Reachable v (P i))
  have eq : S.filter (fun i => ∃ v∈roots, H.Reachable v (P i))=roots.biUnion set := by
    ext i
    simp only [mem_filter,mem_biUnion,set]
    tauto
  rw [eq]
  exact card_biUnion_le_card_mul roots set 2 (fun v _ => two_hits P S v free)

private theorem pack_pair {k q : ℕ} {c f : PEC G (Fin G.maxDegree)} {x y z : V}
    (P : Arms G k q c x y z) {α d₁ d₂ : Fin G.maxDegree} {i j : Fin q} (ij : i≠j)
    (stem : ∀ l, f.col z (P.inner l)=some (P.stem l)) (stemFree : ∀ l, f.IsFree x (P.stem l))
    (term₁ : f.col (P.inner i) (P.tip i)=some d₁) (term₂ : f.col (P.inner j) (P.tip j)=some d₂)
    (free₁ : f.IsFree x d₁) (free₂ : f.IsFree x d₂)
    (cross₁ : f.IsFree (P.tip j) d₁) (cross₂ : f.IsFree (P.tip i) d₂)
    (a₁ : d₁≠α) (a₂ : d₂≠α) (b₁ : ∀ l, d₁≠P.stem l) (b₂ : ∀ l, d₂≠P.stem l) :
    Nonempty (Rainbow G k f x y z α) := by
  let s := two i j ij
  have sel (l : Fin 2) : s l=(if l=0 then i else j) := rfl
  let d (l : Fin 2) := if l=0 then d₁ else d₂
  refine ⟨⟨⟨s.trans P.inner,s.trans P.tip,fun l => P.stem (s l),d,fun l => stem _,?_,
    fun l => stemFree _,fun l => P.inner_ne _,fun l => P.tip_low _,fun l => P.tip_out _⟩,?_,?_,?_,?_⟩⟩
  · intro l
    change f.col (P.inner (s l)) (P.tip (s l))=some (d l)
    rw [sel]
    by_cases h : l=0
    · simpa only [d,ite_eq_left h] using term₁
    · simpa only [d,ite_eq_right h] using term₂
  · intro l
    by_cases h : l=0 <;> simp [d,h,free₁,free₂]
  · intro l m ne
    change f.IsFree (P.tip (s l)) (d m)
    by_cases a : l=0 <;> by_cases b : m=0
    · exact (ne (a.trans b.symm)).elim
    · simpa only [sel,d,ite_eq_left a,ite_eq_right b] using cross₂
    · simpa only [sel,d,ite_eq_right a,ite_eq_left b] using cross₁
    · exact (ne (by omega)).elim
  · intro l
    by_cases h : l=0 <;> simp [d,h,a₁,a₂]
  · intro l m
    by_cases h : l=0 <;> simp [d,h,b₁,b₂]


private theorem difference {I : Type} [DecidableEq I] (S B : Finset I) (small : B.card<S.card) :
    ∃ i∈S, i∉B := by
  by_contra! no
  exact small.not_ge (card_le_card no)

omit [DecidableEq V] in
private theorem free_unchanged {c : PEC G (Fin G.maxDegree)} (a b : Fin G.maxDegree) (root t : V)
    {δ : Fin G.maxDegree} (da : δ≠a) (db : δ≠b) (free : c.IsFree t δ) :
    (c.kempeSwap a b root).IsFree t δ := by
  by_cases h : (c.kempeGraph a b).Reachable root t
  · exact (c.isFree_kempeSwap_of_reachable a b h δ).mpr (by rwa [Equiv.swap_apply_of_ne_of_ne da db])
  · exact (c.isFree_kempeSwap_of_not_reachable a b h δ).mpr free

/-- Nine arms with a repeated terminal color suffice. Two fresh colors and
two Kempe changes produce a rainbow fork even when that repeated color was
not originally missing at the low vertex. -/
theorem rainbow_of_repeated {k q : ℕ} {c : PEC G (Fin G.maxDegree)} {x y z : V}
    (P : Arms G k q c x y z) (hole : Hole c y x) (α γ : Fin G.maxDegree)
    (base : c.col y z=some α) (at_x : c.IsFree x α) (low : G.degree x≤k)
    (space : (q+1)*k+(q+3)<G.maxDegree)
    (many : 8<(univ.filter (fun i => P.terminal i=γ)).card) :
    ∃ f : PEC G (Fin G.maxDegree), Hole f y x ∧ f.col y z=some α ∧ f.IsFree x α ∧
      Nonempty (Rainbow G k f x y z α) := by
  classical
  obtain ⟨a,b,ab,sa,sb⟩ := two_spares G P α γ low space
  let S := univ.filter (fun i => P.terminal i=γ)
  have m : 8<S.card := many
  let H := c.kempeGraph a γ
  let roots : Finset V := {x,z}
  let B := S.filter (fun i => ∃ v∈roots, H.Reachable v (P.tip i))
  have r2 : roots.card≤2 := (card_insert_le ..).trans (by simp)
  have bnd : B.card≤4 := (guards G c P.tip S roots a γ (fun i _ => sa.at_tip i)).trans (by omega)
  obtain ⟨i,hi,no⟩ := difference S B (by omega)
  have o (v) (hv : v∈roots) : ¬H.Reachable (P.tip i) v := fun h => no (mem_filter.mpr ⟨hi,v,hv,h.symm⟩)
  have ox := o x (by simp [roots])
  have oz := o z (by simp [roots])
  let c₁ := c.kempeSwap a γ (P.tip i)
  let K := c₁.kempeGraph b γ
  let A := S.filter (fun j => H.Reachable (P.tip i) (P.tip j))
  let roots' := insert (P.tip i) roots
  let B' := S.filter (fun j => ∃ v∈roots', K.Reachable v (P.tip j))
  have ba : A.card≤2 := two_hits P.tip S (P.tip i) (fun j _ => sa.at_tip j)
  have rb := card_insert_le (P.tip i) roots
  have br : B'.card≤6 := (guards G c₁ P.tip S roots' b γ (fun j _ =>
    free_unchanged G a γ (P.tip i) _ ab.symm sb.term (sb.at_tip j))).trans (by dsimp [roots']; omega)
  have small := card_union_le A B'
  obtain ⟨j,hj,out⟩ := difference S (A ∪ B') (by omega)
  have off : ¬H.Reachable (P.tip i) (P.tip j) := fun h => out (mem_union_left _ (mem_filter.mpr ⟨hj,h⟩))
  have ij : i≠j := fun eq => off (eq ▸ Reachable.refl _)
  have o' (v) (hv : v∈roots') : ¬K.Reachable (P.tip j) v := fun h =>
    out (mem_union_right _ (mem_filter.mpr ⟨hj,v,hv,h.symm⟩))
  have ox' := o' x (by simp [roots',roots])
  have oz' := o' z (by simp [roots',roots])
  have oi' := o' (P.tip i) (mem_insert_self ..)
  let f := c₁.kempeSwap b γ (P.tip j)
  have at_z (w : V) : f.col z w=c.col z w := (swap_off _ oz').trans (swap_off _ oz)
  have fx (d : Fin G.maxDegree) (hd : c.IsFree x d) : f.IsFree x d :=
    (c₁.isFree_kempeSwap_of_not_reachable b γ ox' d).mpr
      ((c.isFree_kempeSwap_of_not_reachable a γ ox d).mpr hd)
  have old (l) (hl : l∈S) : c.col (P.tip l) (P.inner l)=some γ :=
    (c.col_symm ..).trans ((P.second l).trans (congrArg some (mem_filter.mp hl).2))
  have pi : c₁.col (P.tip i) (P.inner i)=some a := by
    rw [show c₁.col (P.tip i) (P.inner i)=(c.col (P.tip i) (P.inner i)).map (Equiv.swap a γ)
      from swap_on _ (Reachable.refl _),old i hi]
    simp
  have pj : c₁.col (P.tip j) (P.inner j)=some γ := (swap_off _ off).trans (old j hj)
  have changej : f.col (P.tip j) (P.inner j)=some b := by
    change (c₁.kempeSwap b γ (P.tip j)).col (P.tip j) (P.inner j)=some b
    rw [swap_on _ (Reachable.refl _),pj]
    simp
  refine ⟨f,(hole.swap ..).swap ..,(f.col_symm ..).trans ((at_z y).trans ((c.col_symm ..).trans base)),
    fx α at_x,pack_pair G P ij (fun l => (at_z _).trans (P.first l)) (fun l => fx _ (P.stem_free l))
    ((f.col_symm ..).trans ((swap_off _ oi').trans pi)) ((f.col_symm ..).trans changej)
    (fx a sa.at_x) (fx b sb.at_x) ?_ ?_ sa.base sb.base sa.stem sb.stem⟩
  · apply free_unchanged G b γ (P.tip j) _ ab sa.term
    exact (c.isFree_kempeSwap_of_not_reachable a γ off a).mpr (sa.at_tip j)
  · apply (c₁.isFree_kempeSwap_of_not_reachable b γ oi' b).mpr
    exact free_unchanged G a γ (P.tip i) _ ab.symm sb.term (sb.at_tip i)

end Overfull.CaoChen
