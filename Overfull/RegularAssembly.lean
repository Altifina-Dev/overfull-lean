import Overfull.GeneralAssembly
import Overfull.OddRegular
import Overfull.Return

/-! Core deletion and the ambient regular component count in §2.3. -/

namespace Overfull.RegularAssembly

open Finset SimpleGraph Partition GeneralAssembly
open scoped Classical

section Delete

variable {V X : Type*} [Fintype V] [Fintype X] {G : SimpleGraph V} {J : SimpleGraph X}
  [DecidableRel G.Adj] [DecidableRel J.Adj] (inc : J.Copy G)

def vertices : Finset V := univ.map inc.toEmbedding

omit [Fintype V] [DecidableRel G.Adj] [DecidableRel J.Adj] in
theorem mem_vertices (v : V) : v ∈ vertices inc ↔ ∃ x, inc x=v := by
  simp [vertices,Copy.toEmbedding]

omit [Fintype V] [Fintype X] [DecidableRel G.Adj] [DecidableRel J.Adj] in
private theorem deleted_adj (u v : V) :
    (∃ e : J.edgeSet, (inc.toLineGraphEmbedding e).val=s(u,v)) ↔
    ∃ x y, J.Adj x y ∧ inc x=u ∧ inc y=v := by
  constructor
  · rintro ⟨⟨e,he⟩,eq⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      change s(inc x,inc y)=s(u,v) at eq
      rcases Sym2.eq_iff.mp eq with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · exact ⟨x,y,he,hx,hy⟩
      · exact ⟨y,x,(show J.Adj x y from he).symm,hy,hx⟩
  · rintro ⟨x,y,h,rfl,rfl⟩
    exact ⟨⟨s(x,y),h⟩,rfl⟩

omit [DecidableRel J.Adj] in
/-- The remaining graph retains every edge incident with a vertex outside
the deleted copy, including edges to vertices inside it. -/
theorem degree_outside {v : V} (out : v ∉ vertices inc) :
    (withoutCore inc).degree v = G.degree v := by
  have same : (withoutCore inc).neighborFinset v=G.neighborFinset v := by
    ext w
    rw [(withoutCore inc).mem_neighborFinset v w,G.mem_neighborFinset v w,withoutCore,deleteEdges_adj]
    change G.Adj v w ∧ ¬(∃ e : J.edgeSet, (inc.toLineGraphEmbedding e).val=s(v,w)) ↔ _
    rw [deleted_adj]
    exact ⟨And.left,fun h => ⟨h,fun ⟨x,_,_,eq,_⟩ => out ((mem_vertices inc v).mpr ⟨x,eq⟩)⟩⟩
  simpa only [card_neighborFinset_eq_degree] using congrArg Finset.card same

/-- At an original vertex of the deleted copy the exact degree loss is its
degree in that copy. This also covers a bipartite core with same-shore edges. -/
theorem degree_inside (x : X) :
    (withoutCore inc).degree (inc x) + J.degree x = G.degree (inc x) := by
  let A := (J.neighborFinset x).map inc.toEmbedding
  let R := (withoutCore inc).neighborFinset (inc x)
  have inA (v : V) : v∈A ↔ ∃ y, J.Adj x y ∧ inc y=v := by
    simp only [A,mem_map,mem_neighborFinset,Copy.toEmbedding,Function.Embedding.coeFn_mk]
  have cut (v : V) : v∈R ↔ G.Adj (inc x) v ∧ v∉A := by
    rw [inA]
    rw [show v∈R ↔ (withoutCore inc).Adj (inc x) v from (withoutCore inc).mem_neighborFinset _ _,
      withoutCore,deleteEdges_adj]
    change (G.Adj _ _ ∧ ¬(∃ e : J.edgeSet, (inc.toLineGraphEmbedding e).val=s(inc x,v))) ↔ _
    rw [deleted_adj]
    constructor
    · rintro ⟨hg,nh⟩
      exact ⟨hg,fun ⟨y,hy,eq⟩ => nh ⟨x,y,hy,rfl,eq⟩⟩
    · rintro ⟨hg,nh⟩
      refine ⟨hg,?_⟩
      rintro ⟨w,y,hy,eq,hv⟩
      exact nh ⟨y,inc.injective eq ▸ hy,hv⟩
  have dis : Disjoint R A := disjoint_left.mpr fun v hv => ((cut v).mp hv).2
  have all : R ∪ A = G.neighborFinset (inc x) := by
    ext v
    rw [mem_union,cut,mem_neighborFinset]
    constructor
    · rintro (h|h)
      · exact h.1
      · obtain ⟨y,hy,rfl⟩ := (inA _).mp h
        exact inc.toHom.map_rel hy
    · intro h
      by_cases ha : v∈A
      · exact Or.inr ha
      · exact Or.inl ⟨h,ha⟩
  have cards := congrArg Finset.card all
  simpa only [card_union_of_disjoint dis,R,A,card_map,card_neighborFinset_eq_degree] using cards

end Delete

section Ambient

variable {V X W : Type} [Fintype V] [Fintype X] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} {J : SimpleGraph X} {H : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel J.Adj] [DecidableRel H.Adj]
  (inc : J.Copy G) (embed : H.Copy (withoutCore inc)) {d : ℕ} {h t b : ℝ} {L : ℕ}
  (p : BasePartition H (Fintype.card W) t b L)

theorem overlap_exceptional (reg : G.IsRegularOfDegree d) (delta : H.maxDegree=d)
    (dense : ∀ x, (d : ℝ)-h ≤ (J.degree x : ℝ)) (gap : h < (d:ℝ)-t)
    {v : W} (inside : embed v∈vertices inc) : v∈p.exceptional := by
  obtain ⟨x,eq⟩ := (mem_vertices inc _).mp inside
  have deg := degree_inside inc x
  rw [reg (inc x),eq] at deg
  have upper := embed.degree_le v
  by_contra out
  obtain ⟨i,hi⟩ : ∃ i : Component p, v∈site p i := by
    obtain ⟨T,⟨ht,hv⟩|⟨ht,hv⟩,_⟩ := p.partition v out
    · exact ⟨.inl ⟨T,ht⟩,hv⟩
    · exact ⟨.inr ⟨T,ht⟩,hv⟩
  let z : site p i := ⟨v,hi⟩
  have low := core_degree p i z
  rw [delta] at low
  have mid : (core p i).degree z ≤ H.degree v := (toHost p i).degree_le z
  have he : ((withoutCore inc).degree (embed v) : ℝ)+(J.degree x : ℝ)=d := by exact_mod_cast deg
  have bounds : ((core p i).degree z : ℝ) ≤ (withoutCore inc).degree (embed v) := by exact_mod_cast mid.trans upper
  linarith only [low,bounds,he,dense x,gap]

omit [DecidableRel G.Adj] [DecidableRel J.Adj] in
private theorem count_overlaps (overlap : ∀ v, embed v∈vertices inc → v∈p.exceptional) :
    Fintype.card W + Fintype.card X ≤ Fintype.card V + p.exceptional.card := by
  let A := vertices inc
  let B := vertices embed
  have cap : (A ∩ B).card ≤ p.exceptional.card := by
    have sub : A ∩ B ⊆ p.exceptional.map embed.toEmbedding := by
      intro v hv
      obtain ⟨ha,hb⟩ := mem_inter.mp hv
      obtain ⟨w,rfl⟩ := (mem_vertices embed v).mp hb
      exact mem_map.mpr ⟨w,overlap w ha,rfl⟩
    simpa only [card_map] using card_le_card sub
  have total := card_union_add_card_inter A B
  have bound := card_le_univ (A ∪ B)
  rw [show A.card=Fintype.card X by simp [A,vertices],show B.card=Fintype.card W by simp [B,vertices]] at total
  omega

include inc embed in
/-- The ambient regular graph omits at least thirteen vertices of the second
partition's host, and the second partition has at most four units even when
the original regular order exceeds the quarter-degree range. -/
theorem ambient_count (reg : G.IsRegularOfDegree d) (delta : H.maxDegree=d)
    [Nonempty X] (positive : 100 ≤ d) (even : Fintype.card V % 2=0)
    (threshold : 2*(Fintype.card V/10)≤d)
    (dense : ∀ x, (d : ℝ)-h ≤ (J.degree x : ℝ))
    (small : h < (d:ℝ)/100) (small' : t < (d:ℝ)/100) :
    13+Fintype.card W ≤ Fintype.card V ∧ Fintype.card W ≤ 5*d ∧
      p.ordinary.card+2*p.bipartite.card ≤ 4 ∧
      (Fintype.card W : ℝ)/5 < (d:ℝ)-t := by
  have gap : h < (d:ℝ)-t := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have ov := count_overlaps inc embed p (fun _ => overlap_exceptional inc embed p reg delta dense gap)
  have cap : Fintype.card V ≤ 5*d+8 := by
    have := (regular_order_bound _ _ even).mp threshold
    omega
  let x : X := Classical.choice inferInstance
  have deg := J.degree_lt_card_verts x
  have num : ((J.degree x : ℕ) : ℝ)+1 ≤ Fintype.card X := by exact_mod_cast deg
  have oo : (Fintype.card W : ℝ)+Fintype.card X ≤ (Fintype.card V : ℝ)+p.exceptional.card := by exact_mod_cast ov
  have cm : (Fintype.card V : ℝ) ≤ 5*(d:ℝ)+8 := by exact_mod_cast cap
  have big : (100:ℝ)≤d := by exact_mod_cast positive
  have exc := p.exceptional_size
  have loss : (13:ℝ)+Fintype.card W ≤ Fintype.card V := by
    linarith only [oo,num,dense x,small,small',exc,big]
  have mcap : (Fintype.card W : ℝ) ≤ 5*d := by
    linarith only [oo,num,dense x,small,small',exc,big,cm]
  have lower : (Fintype.card W : ℝ)/5 < (d:ℝ)-t := by
    linarith only [oo,num,dense x,small,small',exc,big,cm]
  have pos : 0 < Fintype.card W := by
    by_contra! z
    have empty := Fintype.card_eq_zero_iff.mp (by omega : Fintype.card W = 0)
    let _ := empty
    have bound := H.maxDegree_le_of_forall_degree_le 0 (fun v => isEmptyElim v)
    omega
  exact ⟨by exact_mod_cast loss,by exact_mod_cast mcap,
    four_units H p rfl (by exact_mod_cast pos) (delta ▸ lower),lower⟩

end Ambient

/-- The two uses of the same partition theorem in the regular proof
share the finite list of scales and the large-order constants. -/
structure Scaled {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α η b : ℝ) (L M : ℕ) where
  h : ℝ
  partition : BasePartition G (Fintype.card V) h b L
  nonnegative : 0≤h
  small : h < (G.maxDegree:ℝ)/100
  alpha : 6*h ≤ α*G.maxDegree
  palette : ∀ n : ℕ, (Fintype.card V : ℝ)/6 < n → M ≤ n ∧ 14*h+10 ≤ η*n

set_option maxHeartbeats 500000 in
theorem regular_scales (cao : CaoChen) {α : ℝ} (ha : 0<α) (η : ℝ → ℕ → ℝ) (M : ℝ → ℕ → ℕ)
    (ηpos : ∀ b L, 0<b → Odd L → 3≤L → 0<η b L) :
    ∃ N : ℕ, 100 ≤ N ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ G.maxDegree → Fintype.card V ≤ 5*G.maxDegree+8 →
      (G.IsRegularOfDegree G.maxDegree ∨ (G.lineGraph.chromaticNumber=(G.maxDegree : ℕ∞)+1 ∧
        ∀ J : G.Subgraph, J < ⊤ → J.coe.lineGraph.Colorable G.maxDegree)) →
      ∃ b L, 0<b ∧ Odd L ∧ 3≤L ∧ Nonempty (Scaled G α (η b L) b L (M b L)) := by
  classical
  let ε (b : ℝ) (L : ℕ) := min 1 (min α (η b L))/1000
  have good (b L) (pos : 0<b) (_ : b≤1) (len : 3≤L) (odd : Odd L) : 0<ε b L :=
    div_pos (lt_min (by norm_num) (lt_min ha (ηpos b L pos odd len))) (by norm_num)
  obtain ⟨ζ,hζ,T,ok,split⟩ := sparse_partition.{0} ε good
  let err := min ζ (1/2)
  have pos : 0<err := lt_min hζ (by norm_num)
  obtain ⟨D,_,avg⟩ := cao err pos (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  have arch (i : Fin 20) : ∃ n : ℕ, 100/η (T i).1 (T i).2 < (n:ℝ) := exists_nat_gt _
  choose K bound using arch
  let fee (i : Fin 20) := 6*M (T i).1 (T i).2 + K i
  let N := (∑ i,fee i)+D+100
  refine ⟨N,by dsimp [N]; omega,?_⟩
  intro V _ _ G _ delta upper type
  let m : ℝ := Fintype.card V
  let d := G.maxDegree
  have degCap : d ≤ Fintype.card V := G.maxDegree_le_of_forall_degree_le _
    (fun v => (G.degree_lt_card_verts v).le)
  have num : 100 ≤ d := by change (∑ i,fee i)+D+100 ≤ d at delta; omega
  have size : (100:ℝ) ≤ m := by dsimp [m]; exact_mod_cast num.trans degCap
  have bd : (100:ℝ) ≤ d := by exact_mod_cast num
  have cap : m ≤ 5*(d:ℝ)+8 := by dsimp [m,d]; exact_mod_cast upper
  have budget : (∑ v, (G.maxDegree-G.degree v) : ℕ) ≤ ζ*m^2 := by
    rcases type with reg|⟨index,minimal⟩
    · simp only [reg.degree_eq,tsub_self,sum_const_zero,Nat.cast_zero]
      exact mul_nonneg hζ.le (sq_nonneg _)
    · have hD : D ≤ G.maxDegree := by change (∑ i,fee i)+D+100 ≤ G.maxDegree at delta; omega
      have hg := avg V G hD index minimal
      have exactSum : (∑ v, ((G.maxDegree-G.degree v : ℕ) : ℝ)) =
          m*(d:ℝ) - ∑ v, (G.degree v : ℝ) := by
        simp only [m,d,Nat.cast_sub (G.degree_le_maxDegree _),sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
      have dd : (d:ℝ)≤m := by dsimp [m]; exact_mod_cast degCap
      change (1-err)*m*(d:ℝ)≤_ at hg
      rw [Nat.cast_sum,exactSum]
      apply le_trans _ (mul_le_mul_of_nonneg_right (min_le_left ζ (1/2:ℝ)) (sq_nonneg m))
      nlinarith [mul_le_mul_of_nonneg_left dd (mul_nonneg pos.le (show 0≤m by linarith only [size]))]
  obtain ⟨i,h,hn,hs,_,⟨p⟩⟩ := split V G size cap budget
  set b := (T i).1
  set L := (T i).2
  obtain ⟨hb,_,hl,ho⟩ := ok i
  have hm : 0<m := by linarith
  have down (C : ℝ) (leh : min 1 (min α (η b L)) ≤ C) : 1000*h ≤ C*m := by
    change h ≤ (min 1 (min α (η b L))/1000)*m at hs
    linarith [mul_le_mul_of_nonneg_right leh hm.le]
  have one := down 1 (min_le_left _ _)
  have alpha := down α ((min_le_right _ _).trans (min_le_left _ _))
  have eta := down (η b L) ((min_le_right _ _).trans (min_le_right _ _))
  have multiple : m ≤ 6*(d:ℝ) := by linarith only [cap,bd]
  refine ⟨b,L,hb,ho,hl,⟨⟨h,p,hn,by linarith only [one,cap,bd],?_,?_⟩⟩⟩
  · nlinarith only [hn,alpha,mul_le_mul_of_nonneg_left multiple ha.le]
  · intro n large
    have et := ηpos b L hb ho hl
    have fi := single_le_sum (fun j _ => Nat.zero_le (fee j)) (mem_univ i)
    change 6*M b L+K i ≤ ∑ j,fee j at fi
    change (∑ j,fee j)+D+100 ≤ d at delta
    have mb : (6:ℝ)*(M b L:ℝ)≤m := by dsimp [m]; exact_mod_cast (by omega : 6*M b L≤Fintype.card V)
    have kb : (K i:ℝ)≤m := by dsimp [m]; exact_mod_cast (by omega : K i ≤ Fintype.card V)
    have slack := (div_lt_iff₀ et).mp ((bound i).trans_le kb)
    change m/6 < n at large
    exact ⟨by exact_mod_cast (by linarith only [large,mb] : (M b L:ℝ)≤n),
      by nlinarith only [eta,slack,mul_lt_mul_of_pos_left large et]⟩

/-- Lemma 2.5 for fixed constants, with the actual vertex embedding of the
inner graph into its ambient regular graph. -/
def AmbientBoundaryAt (α : ℝ) (D : ℕ) : Prop :=
  ∀ (N n d k : ℕ) (R : SimpleGraph (Fin N)) [DecidableRel R.Adj]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Copy R →
    R.IsRegularOfDegree d → N%2=0 → max D (2*(N/10)) ≤ d → n+13≤N →
    (tag : Fin n → Option (Fin k)) → 1≤k → k≤4 → (∀ i, ∃ v, tag v=some i) →
    NoOddOverfull G d → ((univ.filter (fun v => tag v=none)).card : ℝ) ≤ α*d →
    (∀ i v, tag v=some i → (1-α)*d ≤ ((univ.filter fun w => tag w=some i ∧ G.Adj v w).card : ℝ)) →
    (∃ i u v, tag u=some i ∧ tag v=some i ∧ G.Adj u v ∧ (G.deleteEdges {s(u,v)}).lineGraph.Colorable d) →
    ∃ C : (boundaryGraph G d tag).lineGraph.Coloring (Fin d), ∀ i c,
      Even (univ.filter fun v => tag v=some i ∧ c ∉ Set.range (incidentColor _ C (.inl v))).card

def AmbientBoundaryTheorem : Prop := ∃ α D, 0<α ∧ α<1 ∧ 0<D ∧ AmbientBoundaryAt α D

private theorem tagged_boundary {N n d : ℕ} (R : SimpleGraph (Fin N)) [DecidableRel R.Adj]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (embed : G.Copy R) {α η b : ℝ} {L M D : ℕ}
    (prep : Prepared G α η b L M D) (bd : AmbientBoundaryAt α D)
    (reg : R.IsRegularOfDegree d) (delta : G.maxDegree=d) (even : N%2=0)
    (threshold : 2*(N/10)≤d) (omitted : n+13≤N) (hn : 0<n) (no : NoOddOverfull G d)
    (deletions : ∀ u v, G.Adj u v → (G.deleteEdges {s(u,v)}).lineGraph.Colorable d) :
    ∃ C : (boundaryGraph G d (part prep.partition)).lineGraph.Coloring (Fin d), ∀ i c,
      Even (univ.filter fun v => part prep.partition v=some i ∧ c ∉ Set.range (incidentColor _ C (.inl v))).card := by
  let p := prep.partition
  let m : ℝ := Fintype.card (Fin n)
  have hm : 0<m := by dsimp [m]; exact_mod_cast (show 0<Fintype.card (Fin n) by simpa using hn)
  have count : Fintype.card (Component p)=p.ordinary.card+p.bipartite.card := by simp [Component,Fintype.card_sum]
  have four := prep.four
  change p.ordinary.card+2*p.bipartite.card≤4 at four
  have one := p.part_count.1
  have cpos : 0<Fintype.card (Component p) := by omega
  have small : prep.h≤α*d := by rw [←delta]; linarith only [prep.boundary_loss,prep.nonnegative]
  have occupied (i : Component p) : ∃ v, v∈site p i := by
    have posShape := (shape_range p i rfl).1
    have posCore : 0<coreOrder p i := by
      cases i with
      | inl W =>
        change m/6 < ((Fintype.card (Fin _)):ℝ) at posShape
        rw [Fintype.card_fin] at posShape
        exact_mod_cast (by linarith only [posShape,hm] : (0:ℝ)<coreOrder p (.inl W))
      | inr W =>
        have sz := p.bipartite_size W.val W.property false
        have sPos : 0<(baseSide W.val false).card := by exact_mod_cast (by linarith only [sz,hm] : (0:ℝ)<(baseSide W.val false).card)
        obtain ⟨v,hv⟩ := Finset.card_pos.mp sPos
        exact Fintype.card_pos_iff.mpr ⟨⟨v,Or.inl (mem_filter.mp hv).2⟩⟩
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp posCore
    exact ⟨v.val,v.property⟩
  refine bd N n d _ R G embed reg even (max_le (delta ▸ prep.boundary_threshold) threshold) omitted
    (part p) cpos (by omega) ?_ no ?_ ?_ ?_
  · intro j
    obtain ⟨i,rfl⟩ := (Fintype.equivFin (Component p)).surjective j
    obtain ⟨v,hv⟩ := occupied i
    exact ⟨v,(tag_some p v i).mpr hv⟩
  · have eq : univ.filter (fun v => part p v=none)=p.exceptional := by ext; simp [tag_none]
    rw [eq]
    exact p.exceptional_size.trans small
  · intro j v hv
    obtain ⟨i,rfl⟩ := (Fintype.equivFin (Component p)).surjective j
    let x : site p i := ⟨v,(tag_some p v i).mp hv⟩
    have low := core_degree p i x
    change (G.maxDegree : ℝ)-prep.h ≤ _ at low
    rw [delta] at low
    have up : ((core p i).degree x : ℝ) ≤ ((univ.filter fun w =>
        part p w=some ((Fintype.equivFin (Component p)) i) ∧ G.Adj v w).card : ℝ) := by exact_mod_cast tagged_degree p i x
    linarith only [low,up,small]
  · obtain ⟨i⟩ := Fintype.card_pos_iff.mp cpos
    obtain ⟨v,hv⟩ := occupied i
    let x : site p i := ⟨v,hv⟩
    have low := core_degree p i x
    change (G.maxDegree : ℝ)-prep.h ≤ _ at low
    have large := prep.lower
    change m/5 < _ at large
    have hdeg : 0 < (core p i).degree x := by exact_mod_cast (by linarith only [large,hm,low] : (0:ℝ)<(core p i).degree x)
    obtain ⟨y,hy⟩ := card_pos.mp ((core p i).card_neighborFinset_eq_degree x ▸ hdeg)
    have edge : G.Adj v y.val := (toHost p i).toHom.map_rel (((core p i).mem_neighborFinset x y).mp hy)
    exact ⟨_,v,y.val,(tag_some p _ i).mpr hv,(tag_some p _ i).mpr y.property,edge,deletions _ _ edge⟩

section Return

open PaletteBounds
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] {G : SimpleGraph V} {J : SimpleGraph X}
  [DecidableRel G.Adj] [DecidableRel J.Adj] (inc : J.Copy G) {d : ℕ}
  (C : (withoutCore inc).lineGraph.Coloring (Fin d))

omit [DecidableRel J.Adj] in
private theorem saturated (reg : G.IsRegularOfDegree d) (v : V) (out : v∉vertices inc) (c : Fin d) :
    v∈endpoints C c := by
  apply (mem_endpoints C v c).mpr
  have h := card_missingColors _ C v
  rw [degree_outside inc out,reg v,tsub_self,card_eq_zero] at h
  simp [h]

omit [DecidableRel J.Adj] in
private theorem complement_count (reg : G.IsRegularOfDegree d) (c : Fin d) :
    covered C inc.toEmbedding univ c + (Fintype.card V-Fintype.card X)=2*(colorClass C c).card := by
  have total := covered_of_saturated_complement C (vertices inc) c (fun v out => saturated inc C reg v out c)
  have eq : covered C inc.toEmbedding univ c = covered C (Function.Embedding.refl V) (vertices inc) c := by
    unfold covered vertices
    rw [filter_map,card_map]
    rfl
  rw [←eq] at total
  simpa only [vertices,card_map,card_univ] using total

omit [DecidableRel G.Adj] [DecidableRel J.Adj] in
private theorem degree_sum_on_core :
    (∑ c, covered C inc.toEmbedding univ c) = ∑ x, (withoutCore inc).degree (inc x) := by
  classical
  unfold covered
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [←card_filter]
  have eq : univ.filter (fun c : Fin d => inc.toEmbedding x∈endpoints C c) =
      (missingColors _ C (inc x))ᶜ := by ext c; simp [mem_endpoints,Copy.toEmbedding]
  rw [eq,card_compl,Fintype.card_fin,card_missingColors]
  have bound : (withoutCore inc).degree (inc x)≤d := by
    simpa only [card_incidenceSet_eq_degree,Fintype.card_fin] using
      Fintype.card_le_of_injective _ (incidentColor_injective _ C (inc x))
  omega

/-- When the color classes differ by at most two, saturation of the complement
makes each color cover at most six times the deletion error plus four vertices
of the deleted core. -/
theorem covered_bound (reg : G.IsRegularOfDegree d) {h : ℝ} (hn : 0≤h)
    (dense : ∀ x, (d:ℝ)-h ≤ (J.degree x : ℝ)) (hd : 0<d) (room : Fintype.card V≤6*d)
    (spread : ∀ c c', (colorClass C c).card≤(colorClass C c').card+2)
    (c : Fin d) : (covered C inc.toEmbedding univ c : ℝ) ≤ 6*h+4 := by
  have diff (j : Fin d) : covered C inc.toEmbedding univ c ≤ covered C inc.toEmbedding univ j+4 := by
    have cc := complement_count inc C reg c
    have jj := complement_count inc C reg j
    have h := spread c j
    omega
  have sum := sum_le_sum (s:=univ) fun j _ => diff j
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,degree_sum_on_core] at sum
  have rr (x : X) : ((withoutCore inc).degree (inc x) : ℝ)≤h := by
    have eq := degree_inside inc x
    rw [reg (inc x)] at eq
    have ce : ((withoutCore inc).degree (inc x) : ℝ)+(J.degree x : ℝ)=d := by exact_mod_cast eq
    linarith only [ce,dense x]
  have total := sum_le_sum (s:=univ) fun x _ => rr x
  simp only [sum_const,card_univ,nsmul_eq_mul] at total
  have cap : (Fintype.card X:ℝ)≤6*(d:ℝ) := by
    exact_mod_cast (Fintype.card_le_of_injective inc inc.injective).trans room
  have cf : (d:ℝ)*covered C inc.toEmbedding univ c ≤
      (∑ x, ((withoutCore inc).degree (inc x):ℝ))+(d:ℝ)*4 := by exact_mod_cast sum
  have pos : (0:ℝ)<d := by exact_mod_cast hd
  apply (le_of_mul_le_mul_left _ pos)
  nlinarith only [cf,total,mul_le_mul_of_nonneg_right cap hn]

end Return

/-- The one-part instance of signed balancing on the graph left after core
deletion. Only the sizes of its existing color classes and their signed
incidences are prescribed. -/
def ReturnBalancing : Prop :=
  ∀ (n k d : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (J : SimpleGraph (Fin k)) [DecidableRel J.Adj] (inc : J.Copy G) (s : CoreShape (Fin k)),
    G.IsRegularOfDegree d → n%2=0 → s.fits J → (withoutCore inc).lineGraph.Colorable d →
    ∃ C : (withoutCore inc).lineGraph.Coloring (Fin d),
      (∀ c j, (PaletteBounds.colorClass C c).card≤(PaletteBounds.colorClass C j).card+2) ∧
      match s with
      | .ordinary => True
      | .bipartite A B => ∀ c, (PaletteBounds.covered C inc.toEmbedding A c : ℤ)-
          PaletteBounds.covered C inc.toEmbedding B c = (A.card:ℤ)-B.card

open PaletteBounds in
theorem return_coloring {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {α η b : ℝ} {L M : ℕ}
    (scl : Scaled G α η b L M) (i : Component scl.partition) (reg : G.IsRegularOfDegree G.maxDegree)
    (even : n%2=0) (hd : 0<G.maxDegree) (room : n≤6*G.maxDegree)
    (hb : 0≤b) (balance : ReturnBalancing) (finish : PaletteAt b η L M)
    (outside : (withoutCore (insertCore scl.partition i)).lineGraph.Colorable G.maxDegree) :
    G.lineGraph.Colorable G.maxDegree := by
  let p := scl.partition
  let J := finiteCore p i
  let f := insertCore p i
  obtain ⟨C,spread,sign⟩ := balance n (coreOrder p i) _ G J f (shape p i) reg even (shape_fits p i) outside
  let P (x : Fin (coreOrder p i)) := missingColors (withoutCore f) C (f x)
  have rows (x) : (P x).card=J.degree x := by
    have eq : (withoutCore f).degree (f x)+J.degree x=G.degree (f x) := by
      convert! degree_inside f x using 1
    rw [reg (f x)] at eq
    dsimp [P]
    rw [card_missingColors]
    omega
  have gscale := scl.palette _ (shape_range p i rfl).1
  have budget : 6*scl.h+4 ≤ η*(shape p i).size := by linarith only [gscale.2,scl.nonnegative]
  have cov (c : Fin G.maxDegree) := (covered_bound f C reg scl.nonnegative
    (finite_degree p i) hd (by simpa using room) spread c).trans budget
  apply return_to_core f C
  apply (finish _ _ J (shape p i) P ?_).choose_spec
  refine ⟨hd,shape_fits p i,gscale.1,fun _ _ ha => finite_walks p i _ _ ha hb rfl,rows,?_,?_⟩
  · intro v
    have cap : (P v).card≤G.maxDegree := by simpa using card_le_univ (P v)
    have low := finite_degree p i v
    change (G.maxDegree:ℝ)-scl.h ≤ _ at low
    rw [Nat.cast_sub cap,rows]
    linarith only [gscale.2,scl.nonnegative,low]
  · cases s : shape p i with
    | ordinary =>
      apply ordinary_columns C f.toEmbedding η
      · intro c
        have count := complement_count f C reg c
        have cap := Fintype.card_le_of_injective f f.injective
        simp only [Fintype.card_fin] at count cap ⊢
        omega
      · intro c
        simpa only [s,CoreShape.size] using cov c
    | bipartite A B =>
      apply bipartite_columns C f.toEmbedding A B η
      · simpa only [s] using sign
      · intro c
        apply (Nat.cast_le.mpr (covered_mono C f.toEmbedding (subset_univ _) c)).trans
        simpa only [s,CoreShape.size] using cov c

private theorem relabel_minimal {U W : Type} (H : SimpleGraph U) (K : SimpleGraph W)
    (e : K ≃g H) {d : ℕ} (hm : EdgeMinimal H d) : EdgeMinimal K d := by
  refine ⟨fun hc => hm.1 (hc.of_hom e.symm.toCopy.toLineGraphEmbedding.toHom),?_⟩
  intro Q hQ
  let T := Q.comap e.symm
  have le : T≤H := fun {x y} h => (e.symm.map_rel_iff).mp (hQ.le h)
  have ne : T≠H := by
    intro eq
    apply hQ.ne
    apply le_antisymm hQ.le
    intro u v h
    have hh : T.Adj (e u) (e v) := eq.symm ▸ e.toHom.map_rel h
    simpa only [T,comap_adj,e.symm_apply_apply] using hh
  let f : Q.Copy T := ⟨⟨e,fun {u v} h => by simpa only [T,comap_adj,e.symm_apply_apply] using h⟩,e.injective⟩
  exact (hm.2 T (lt_of_le_of_ne le ne)).of_hom f.toLineGraphEmbedding.toHom

private theorem deleted_proper {V : Type} (G : SimpleGraph V) {d : ℕ} (minimal : EdgeMinimal G d)
    {x y} (h : G.Adj x y) : (G.deleteEdges {s(x,y)}).lineGraph.Colorable d := by
  apply minimal.2 _
  refine lt_of_le_of_ne (G.deleteEdges_le _) fun eq => ?_
  have still : (G.deleteEdges {s(x,y)}).Adj x y := eq.symm ▸ h
  exact (deleteEdges_adj.mp still).2 (Set.mem_singleton _)

private theorem nonempty_core {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {h b : ℝ} {L : ℕ} (p : BasePartition G (Fintype.card V) h b L)
    (i : Component p) : Nonempty (Fin (coreOrder p i)) := by
  apply Fin.pos_iff_nonempty.mp
  cases i with
  | inl W =>
    have hpos := p.ordinary_size W.val W.property
    obtain ⟨v,hv⟩ := card_pos.mp (show 0<(baseSide W.val false).card by exact_mod_cast
      (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)] : (0:ℝ)<(baseSide W.val false).card))
    exact Fintype.card_pos_iff.mpr ⟨⟨v,(mem_filter.mp hv).2⟩⟩
  | inr W =>
    have hpos := p.bipartite_size W.val W.property false
    obtain ⟨v,hv⟩ := card_pos.mp (show 0<(baseSide W.val false).card by exact_mod_cast
      (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)] : (0:ℝ)<(baseSide W.val false).card))
    exact Fintype.card_pos_iff.mpr ⟨⟨v,Or.inl (mem_filter.mp hv).2⟩⟩

set_option maxHeartbeats 800000 in
/-- The regular characterization from the ambient boundary lemma, the two
applications of signed balancing, the critical degree estimate and the
uniform prescribed-palette theorem. -/
theorem regular_of_ambient_palette_balancing (cao : CaoChen) (ambient : AmbientBoundaryTheorem)
    (palette : PrescribedPaletteTheorem) (interior : SignedExteriorStep) (single : ReturnBalancing) :
    RegularCharacterization := by
  classical
  obtain ⟨α,D,ha,ha₁,hD,bd⟩ := ambient
  obtain ⟨η,M,cfg⟩ := palette_constants palette
  obtain ⟨N,hN,split⟩ := regular_scales cao ha η M (fun b L hb ho hl => (cfg b L hb ho hl).1)
  refine ⟨5*(N+D)+20,by omega,?_⟩
  intro n size G _ d reg threshold
  by_cases even : n%2=0
  · refine ⟨noOddOverfull_of_oneFactorization G,?_⟩
    intro no
    have cap : n≤5*d+8 := by have := (regular_order_bound _ _ even).mp threshold; omega
    have thresholdN : N≤d := by omega
    have thresholdD : D≤d := by omega
    have hundred : 100≤d := by omega
    have hd : 0<d := by omega
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    have delta : G.maxDegree=d := reg.maxDegree_eq
    obtain ⟨b,L,hb,ho,hl,⟨scl⟩⟩ := split (Fin n) G (by simpa [delta] using thresholdN)
      (by simpa [delta] using cap) (Or.inl (delta.symm ▸ reg))
    let p := scl.partition
    obtain ⟨i⟩ : Nonempty (Component p) := Fintype.card_pos_iff.mp (by
      have units := p.part_count.1
      simp only [Component,Fintype.card_sum,Fintype.card_coe]
      omega)
    let J := finiteCore p i
    let f := insertCore p i
    let _ := nonempty_core p i
    let R := withoutCore f
    apply (oneFactorization_iff_colorable_of_regular G reg).mpr
    rw [←delta]
    apply return_coloring G scl i (delta.symm ▸ reg) even (delta.symm ▸ hd)
      (by rw [delta]; omega) hb.le single (cfg b L hb ho hl).2.2
    change R.lineGraph.Colorable G.maxDegree
    rw [delta]
    by_contra cannot
    obtain ⟨B,sub,hm⟩ := exists_edgeMinimal cannot
    have hBR : B≤G := sub.trans (G.deleteEdges_le _)
    have bdeg : B.maxDegree=d := by
      have up : B.maxDegree≤d := (SimpleGraph.maxDegree_mono hBR).trans_eq delta
      exact up.eq_of_not_lt fun h => hm.1 (colorable_of_degree_drop B h)
    let m := Fintype.card B.support
    let H₀ := B.induce B.support
    let H := H₀.comap (Fintype.equivFin B.support).symm
    let e : H ≃g H₀ := SimpleGraph.Iso.comap (Fintype.equivFin B.support).symm H₀
    let into : H.Copy R := ((Copy.ofLE B R sub).comp (Copy.induce B B.support)).comp e.toCopy
    let intoG := (Copy.ofLE R G (G.deleteEdges_le _)).comp into
    have hdeg : H.maxDegree=d := e.maxDegree_eq.trans ((B.maxDegree_induce_of_support_subset
      (s:=B.support) .rfl).trans bdeg)
    have minimal := relabel_minimal H₀ H e (edgeMinimal_on_support hm)
    have neigh (v : Fin m) : ∃ w, H.Adj v w := by
      obtain ⟨w,adj⟩ := supportGraph_has_neighbor B (e v)
      exact ⟨e.symm w,e.map_rel_iff.mp (by rw [e.apply_symm_apply]; exact adj)⟩
    have small : m≤n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective intoG intoG.injective
    have horder : Fintype.card (Fin m)≤5*H.maxDegree+8 := by rw [Fintype.card_fin,hdeg]; omega
    have index := minimal.chromaticIndex
    have proper := minimal.colorable_proper_subgraph neigh
    obtain ⟨b',L',hb',ho',hl',⟨second⟩⟩ := split (Fin m) H (hdeg.symm ▸ thresholdN) horder
      (Or.inr (hdeg.symm ▸ And.intro index proper))
    have cnt := ambient_count f into second.partition reg hdeg hundred
      (by simpa using even) (by simpa using threshold)
      (fun x => by simpa only [←delta] using finite_degree p i x)
      (by simpa only [←delta] using scl.small) (by simpa only [hdeg] using second.small)
    obtain ⟨omit₁₃,_,four,lower⟩ := cnt
    let prep : Prepared H α (η b' L') b' L' (M b' L') D :=
      ⟨second.h,second.partition,four,hdeg.symm ▸ lower,second.nonnegative,hdeg.symm ▸ thresholdD,second.alpha,
        fun k hk => ⟨(second.palette k hk).1,by linarith only [(second.palette k hk).2,second.nonnegative]⟩⟩
    have pos : 0<m := by
      by_contra! h
      let _ : IsEmpty (Fin m) := by rw [show m=0 by omega]; infer_instance
      have zero := H.maxDegree_le_of_forall_degree_le 0 (fun v => isEmptyElim v)
      omega
    have outcome := tagged_boundary G H intoG prep bd reg hdeg even threshold
      (by simpa only [Fintype.card_fin,Nat.add_comm] using omit₁₃) pos (noOddOverfull_of_copy intoG no)
      (fun _ _ ha => deleted_proper H minimal ha)
    rw [←hdeg] at outcome
    obtain ⟨C,evenCols⟩ := outcome
    obtain ⟨ext⟩ := interior m H α _ b' L' _ D prep ha ha₁ (hdeg.symm ▸ hd) C evenCols
    exact minimal.1 (hdeg ▸ glue_cores prep ext (cfg b' L' hb' ho' hl').2.2 hb'.le (hdeg.symm ▸ hd))
  · apply regular_characterization_odd G reg
    rw [Fintype.card_fin]
    exact Nat.odd_iff.mpr (by omega)

end Overfull.RegularAssembly
