import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! The pairing of the odd labels by the paths of a forest (TeX lines
2345–2353). "At each even-degree label of this forest, partition all its
edge incidences into pairs. At each odd-degree label, do the same after
leaving one incidence unpaired. Follow an edge and continue through the edge
paired with its incidence at the next label. These continuations divide the
forest edges into paths; they cannot form a closed trail because the graph
is a forest. Each path has two unpaired end incidences. Every odd label
supplies exactly one such end, so the paths pair the odd labels."

The pairing at a vertex `v` is an involution `π v` of its neighbours with no
fixed neighbour if the degree is even and one if it is odd. A walk follows
the continuations if it passes from `x` through `v` to `π v x ≠ x`. In a
forest such a walk is a path, so it ends at an unpaired incidence. The paths
are taken out one at a time; the pairing stays the same, and the remaining
edges are closed under it. -/

namespace Overfull.V64.Crossings

universe u

open Finset
open scoped Classical

variable {L : Type u} {F : SimpleGraph L}

/-- The conclusion of lines 2345–2353 for a forest: there are paths `P`,
from `P.1` to `P.2.1 ≠ P.1`, such that every edge lies on exactly one of
them, every vertex of odd degree is an end of exactly one of them, and the
two ends of every path have odd degree. The pairs `(P.1, P.2.1)` form the
pairing `ℳ`. -/
def ForestPathPairing : Prop :=
  ∀ (L : Type u) [Fintype L] (F : SimpleGraph L), F.IsAcyclic →
    ∃ paths : List (Σ x y : L, F.Walk x y),
      (∀ P ∈ paths, P.2.2.IsPath ∧ P.1 ≠ P.2.1) ∧
      (∀ e ∈ F.edgeSet, ∃! P, P ∈ paths ∧ e ∈ P.2.2.edges) ∧
      (∀ j, Odd (F.degree j) → ∃! P, P ∈ paths ∧ (j = P.1 ∨ j = P.2.1)) ∧
      ∀ P ∈ paths, Odd (F.degree P.1) ∧ Odd (F.degree P.2.1)

/-- A finite set has an involution with no fixed element if its size is even
and one fixed element if its size is odd: "partition all its edge
incidences into pairs", "after leaving one incidence unpaired" at an
odd-degree label. -/
private theorem exists_involution : ∀ (n : ℕ) (N : Finset L), N.card = n →
    ∃ π : L → L, (∀ u ∈ N, π u ∈ N ∧ π (π u) = u) ∧
      (N.filter fun u => π u = u).card = N.card % 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hN
    by_cases small : N.card ≤ 1
    · refine ⟨id,fun u hu => ⟨hu,rfl⟩,?_⟩
      have all : ∀ u ∈ N, id u = u := fun u _ => rfl
      rw [filter_true_of_mem all]
      omega
    · obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (by omega : 1 < N.card)
      have hb' : b ∈ N.erase a := mem_erase.mpr ⟨ne.symm,hb⟩
      have card' : ((N.erase a).erase b).card = N.card - 2 := by
        rw [card_erase_of_mem hb',card_erase_of_mem ha]
        omega
      obtain ⟨π',inv',fix'⟩ := ih (N.card - 2) (by omega) ((N.erase a).erase b) card'
      have mem' : ∀ u, u ∈ (N.erase a).erase b ↔ u ≠ b ∧ u ≠ a ∧ u ∈ N := by
        intro u
        rw [mem_erase,mem_erase]
      obtain ⟨π,hπ⟩ : ∃ π : L → L,
          ∀ u, π u = if u = a then b else if u = b then a else π' u := ⟨_,fun _ => rfl⟩
      have πa : π a = b := by rw [hπ,ite_eq_left rfl]
      have πb : π b = a := by rw [hπ,ite_eq_right ne.symm,ite_eq_left rfl]
      have πo : ∀ u, u ≠ a → u ≠ b → π u = π' u := by
        intro u h1 h2
        rw [hπ,ite_eq_right h1,ite_eq_right h2]
      refine ⟨π,?_,?_⟩
      · intro u hu
        by_cases ua : u = a
        · rw [ua,πa,πb]
          exact ⟨hb,rfl⟩
        · by_cases ub : u = b
          · rw [ub,πb,πa]
            exact ⟨ha,rfl⟩
          · obtain ⟨m,i⟩ := inv' u ((mem' u).mpr ⟨ub,ua,hu⟩)
            have m' := (mem' _).mp m
            rw [πo u ua ub,πo (π' u) m'.2.1 m'.1]
            exact ⟨m'.2.2,i⟩
      · have same : (N.filter fun u => π u = u) =
            ((N.erase a).erase b).filter fun u => π' u = u := by
          ext u
          rw [mem_filter,mem_filter,mem']
          constructor
          · rintro ⟨hu,fx⟩
            have ua : u ≠ a := by
              intro ua
              rw [ua,πa] at fx
              exact ne fx.symm
            have ub : u ≠ b := by
              intro ub
              rw [ub,πb] at fx
              exact ne fx
            rw [πo u ua ub] at fx
            exact ⟨⟨ub,ua,hu⟩,fx⟩
          · rintro ⟨⟨ub,ua,hu⟩,fx⟩
            rw [← πo u ua ub] at fx
            exact ⟨hu,fx⟩
        rw [same,fix',card']
        omega

/-- The pairings at all vertices of a finite graph. -/
private theorem exists_pairing [Fintype L] (F : SimpleGraph L) :
    ∃ π : L → L → L, (∀ v u, F.Adj v u → F.Adj v (π v u)) ∧
      (∀ v u, F.Adj v u → π v (π v u) = u) ∧
      ∀ v, ((F.neighborFinset v).filter fun u => π v u = u).card = F.degree v % 2 := by
  have ex := fun v => exists_involution _ (F.neighborFinset v) rfl
  choose π hπ hfix using ex
  refine ⟨π,fun v u h => ?_,fun v u h => ?_,fun v => ?_⟩
  · exact (F.mem_neighborFinset v _).mp (hπ v u ((F.mem_neighborFinset v u).mpr h)).1
  · exact (hπ v u ((F.mem_neighborFinset v u).mpr h)).2
  · rw [hfix v,F.card_neighborFinset_eq_degree]

/-- The walk follows the continuations of the pairing `π`: it passes from
`x` through `v` to `π v x`, which is different from `x`. -/
private def Linked (π : L → L → L) : ∀ {x y : L}, F.Walk x y → Prop
  | _, _, .nil => True
  | _, _, .cons' x v _ _ q => (q.Nil ∨ (π v x = q.snd ∧ q.snd ≠ x)) ∧ Linked π q

/-- The edges of a walk that follows the continuations. An edge at `v`
towards `w` on the walk is continued through `v` by the edge towards
`π v w ≠ w`, unless it is the first edge, at the start, or the last edge, at
the end. -/
private theorem linked_edges (π : L → L → L) (B : ∀ v u, F.Adj v u → π v (π v u) = u) :
    ∀ {x y : L} (p : F.Walk x y), Linked π p → ¬ p.Nil → ∀ a b, s(a,b) ∈ p.edges →
      (s(a,π a b) ∈ p.edges ∧ π a b ≠ b) ∨ (a = x ∧ b = p.snd) ∨
        (a = y ∧ b = p.penultimate) := by
  intro x y p
  induction p with
  | nil =>
    intro _ hn
    exact (hn SimpleGraph.Walk.Nil.nil).elim
  | @cons x v y h q ih =>
    intro hl _ a b hab
    obtain ⟨step,hq⟩ := hl
    rw [SimpleGraph.Walk.edges_cons,List.mem_cons] at hab
    have sndp : (SimpleGraph.Walk.cons h q).snd = v := SimpleGraph.Walk.snd_cons q h
    cases q with
    | nil =>
      rcases hab with hab | hab
      · rcases Sym2.eq_iff.mp hab with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · exact Or.inr (Or.inl ⟨ha,by rw [sndp]; exact hb⟩)
        · exact Or.inr (Or.inr ⟨ha,by rw [SimpleGraph.Walk.penultimate_cons_nil]; exact hb⟩)
      · rw [SimpleGraph.Walk.edges_nil] at hab
        exact absurd hab List.not_mem_nil
    | @cons _ v₂ _ h' q' =>
      have qnn : ¬ (SimpleGraph.Walk.cons h' q').Nil := SimpleGraph.Walk.not_nil_cons
      have sndq : (SimpleGraph.Walk.cons h' q').snd = v₂ := SimpleGraph.Walk.snd_cons q' h'
      have st : π v x = v₂ ∧ v₂ ≠ x := by
        rcases step with n | st
        · exact (qnn n).elim
        · rw [sndq] at st
          exact st
      have first : s(v,v₂) ∈ (SimpleGraph.Walk.cons h' q').edges := by
        rw [SimpleGraph.Walk.edges_cons]
        exact List.mem_cons_self
      rcases hab with hab | hab
      · rcases Sym2.eq_iff.mp hab with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · exact Or.inr (Or.inl ⟨ha,by rw [sndp]; exact hb⟩)
        · left
          rw [ha,hb,st.1,SimpleGraph.Walk.edges_cons]
          exact ⟨List.mem_cons_of_mem _ first,st.2⟩
      · rcases ih hq qnn a b hab with ⟨h1,h2⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
        · left
          rw [SimpleGraph.Walk.edges_cons]
          exact ⟨List.mem_cons_of_mem _ h1,h2⟩
        · left
          rw [sndq] at hb
          have back : π v v₂ = x := by
            rw [← st.1]
            exact B v x h.symm
          rw [ha,hb,back,SimpleGraph.Walk.edges_cons]
          exact ⟨List.mem_cons.mpr (Or.inl Sym2.eq_swap),fun eq => st.2 eq.symm⟩
        · right
          right
          rw [SimpleGraph.Walk.penultimate_cons_of_not_nil h _ qnn]
          exact ⟨ha,hb⟩

/-- "They cannot form a closed trail because the graph is a forest": in a
forest a walk that follows the continuations is a path. -/
private theorem linked_isPath (hF : F.IsAcyclic) (π : L → L → L) :
    ∀ {x y : L} (p : F.Walk x y), Linked π p → p.IsPath := by
  intro x y p
  induction p with
  | nil =>
    intro _
    exact SimpleGraph.Walk.IsPath.nil
  | @cons x v y h q ih =>
    intro hl
    obtain ⟨step,hq⟩ := hl
    rw [SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨ih hq,fun hx => ?_⟩
    have eq := hF.eq_snd_of_adj_start (ih hq) h.symm hx
    rcases step with qn | ⟨_,ne⟩
    · cases qn
      rw [SimpleGraph.Walk.support_nil,List.mem_singleton] at hx
      exact h.ne hx
    · exact ne eq.symm

/-- "Follow an edge and continue through the edge paired with its incidence
at the next label": from the edge `xu`, the continuations give a walk that
ends at an unpaired incidence or has more than `n` edges. -/
private theorem follow (π : L → L → L) (A : ∀ v u, F.Adj v u → F.Adj v (π v u))
    (S : Finset (Sym2 L)) (clos : ∀ v u, s(v,u) ∈ S → s(v,π v u) ∈ S) :
    ∀ (n : ℕ) (x u : L), F.Adj x u → s(x,u) ∈ S →
      ∃ (y : L) (p : F.Walk x y), ¬ p.Nil ∧ p.snd = u ∧ Linked π p ∧
        (∀ e ∈ p.edges, e ∈ S) ∧ (π y p.penultimate = p.penultimate ∨ n < p.length) := by
  intro n
  induction n with
  | zero =>
    intro x u h hS
    refine ⟨u,SimpleGraph.Walk.cons h SimpleGraph.Walk.nil,SimpleGraph.Walk.not_nil_cons,
      SimpleGraph.Walk.snd_cons _ h,⟨Or.inl SimpleGraph.Walk.Nil.nil,trivial⟩,?_,Or.inr ?_⟩
    · intro e he
      rw [SimpleGraph.Walk.edges_cons,SimpleGraph.Walk.edges_nil,List.mem_singleton] at he
      rw [he]
      exact hS
    · rw [SimpleGraph.Walk.length_cons]
      omega
  | succ n ih =>
    intro x u h hS
    by_cases fix : π u x = x
    · refine ⟨u,SimpleGraph.Walk.cons h SimpleGraph.Walk.nil,SimpleGraph.Walk.not_nil_cons,
        SimpleGraph.Walk.snd_cons _ h,⟨Or.inl SimpleGraph.Walk.Nil.nil,trivial⟩,?_,Or.inl ?_⟩
      · intro e he
        rw [SimpleGraph.Walk.edges_cons,SimpleGraph.Walk.edges_nil,List.mem_singleton] at he
        rw [he]
        exact hS
      · rw [SimpleGraph.Walk.penultimate_cons_nil]
        exact fix
    · have h' : F.Adj u (π u x) := A u x h.symm
      have hS' : s(u,π u x) ∈ S := clos u x (by rw [Sym2.eq_swap]; exact hS)
      obtain ⟨y,q,qn,qsnd,ql,qS,qend⟩ := ih u (π u x) h' hS'
      refine ⟨y,SimpleGraph.Walk.cons h q,SimpleGraph.Walk.not_nil_cons,
        SimpleGraph.Walk.snd_cons _ h,⟨Or.inr ⟨by rw [qsnd],by rw [qsnd]; exact fix⟩,ql⟩,?_,?_⟩
      · intro e he
        rw [SimpleGraph.Walk.edges_cons,List.mem_cons] at he
        rcases he with he | he
        · rw [he]
          exact hS
        · exact qS e he
      · rw [SimpleGraph.Walk.penultimate_cons_of_not_nil h q qn,SimpleGraph.Walk.length_cons]
        rcases qend with e | l
        · exact Or.inl e
        · exact Or.inr (by omega)

/-- "These continuations divide the forest edges into paths. Each path has
two unpaired end incidences": a set `S` of edges of a forest that is closed
under the pairing is divided into paths that start and end at unpaired
incidences, and every unpaired incidence of `S` is the start or the end of
one of them. -/
private theorem divide [Fintype L] (hF : F.IsAcyclic) (π : L → L → L)
    (A : ∀ v u, F.Adj v u → F.Adj v (π v u)) (B : ∀ v u, F.Adj v u → π v (π v u) = u) :
    ∀ (n : ℕ) (S : Finset (Sym2 L)), S.card = n → (∀ v u, s(v,u) ∈ S → F.Adj v u) →
      (∀ v u, s(v,u) ∈ S → s(v,π v u) ∈ S) →
      ∃ paths : List (Σ x y : L, F.Walk x y),
        (∀ P ∈ paths, P.2.2.IsPath ∧ ¬ P.2.2.Nil ∧ (∀ e ∈ P.2.2.edges, e ∈ S) ∧
          π P.1 P.2.2.snd = P.2.2.snd ∧ π P.2.1 P.2.2.penultimate = P.2.2.penultimate) ∧
        (∀ e ∈ S, ∃! P, P ∈ paths ∧ e ∈ P.2.2.edges) ∧
        ∀ v u, s(v,u) ∈ S → π v u = u →
          ∃ P ∈ paths, (v = P.1 ∧ u = P.2.2.snd) ∨ (v = P.2.1 ∧ u = P.2.2.penultimate) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hSF clos
    rcases S.eq_empty_or_nonempty with empty | ⟨e₀,he₀⟩
    · refine ⟨[],fun P hP => absurd hP List.not_mem_nil,?_,?_⟩
      · intro e he
        rw [empty] at he
        exact absurd he (notMem_empty _)
      · intro v u hvu
        rw [empty] at hvu
        exact absurd hvu (notMem_empty _)
    induction e₀ using Sym2.ind with
    | _ a b =>
    have hab := hSF a b he₀
    obtain ⟨y₁,p₁,n₁,_,l₁,s₁,end₁⟩ := follow π A S clos (Fintype.card L) a b hab he₀
    have path₁ := linked_isPath hF π p₁ l₁
    have fix₁ : π y₁ p₁.penultimate = p₁.penultimate := by
      rcases end₁ with h | h
      · exact h
      · exact absurd path₁.length_lt (by omega)
    have adj₁ : F.Adj y₁ p₁.penultimate := (p₁.adj_penultimate n₁).symm
    have in₁ : s(y₁,p₁.penultimate) ∈ S := by
      rw [Sym2.eq_swap]
      exact s₁ _ (p₁.mk_penultimate_end_mem_edges n₁)
    obtain ⟨y,p,np,psnd,lp,sp,endp⟩ :=
      follow π A S clos (Fintype.card L) y₁ p₁.penultimate adj₁ in₁
    have pathp := linked_isPath hF π p lp
    have fixEnd : π y p.penultimate = p.penultimate := by
      rcases endp with h | h
      · exact h
      · exact absurd pathp.length_lt (by omega)
    have fixStart : π y₁ p.snd = p.snd := by
      rw [psnd]
      exact fix₁
    have struct := linked_edges π B p lp np
    have closP : ∀ v w, s(v,w) ∈ p.edges → s(v,π v w) ∈ p.edges := by
      intro v w hvw
      rcases struct v w hvw with ⟨h,_⟩ | ⟨hv,hw⟩ | ⟨hv,hw⟩
      · exact h
      · rw [hv,hw,fixStart]
        rw [hv,hw] at hvw
        exact hvw
      · rw [hv,hw,fixEnd]
        rw [hv,hw] at hvw
        exact hvw
    obtain ⟨S',hS'⟩ : ∃ S' : Finset (Sym2 L), S' = S.filter fun e => e ∉ p.edges := ⟨_,rfl⟩
    have memS' : ∀ e, e ∈ S' ↔ e ∈ S ∧ e ∉ p.edges := by
      intro e
      rw [hS',mem_filter]
    have firstEdge := p.mk_start_snd_mem_edges np
    have lt : S'.card < n := by
      rw [← hn,hS']
      apply card_lt_card
      rw [filter_ssubset]
      exact ⟨s(y₁,p.snd),sp _ firstEdge,fun h => h firstEdge⟩
    obtain ⟨paths,good,part,ends⟩ := ih S'.card lt S' rfl
      (fun v u h => hSF v u ((memS' _).mp h).1)
      (fun v u h => (memS' _).mpr ⟨clos v u ((memS' _).mp h).1,fun hin => by
        have back := closP v (π v u) hin
        rw [B v u (hSF v u ((memS' _).mp h).1)] at back
        exact ((memS' _).mp h).2 back⟩)
    refine ⟨⟨y₁,y,p⟩ :: paths,?_,?_,?_⟩
    · intro P hP
      rcases List.mem_cons.mp hP with eq | hP
      · rw [eq]
        exact ⟨pathp,np,sp,fixStart,fixEnd⟩
      · obtain ⟨a1,a2,a3,a4,a5⟩ := good P hP
        exact ⟨a1,a2,fun e he => ((memS' e).mp (a3 e he)).1,a4,a5⟩
    · intro e he
      by_cases hep : e ∈ p.edges
      · refine ⟨⟨y₁,y,p⟩,⟨List.mem_cons_self,hep⟩,?_⟩
        rintro P ⟨hP,heP⟩
        rcases List.mem_cons.mp hP with eq | hP
        · exact eq
        · exact absurd hep ((memS' e).mp ((good P hP).2.2.1 e heP)).2
      · obtain ⟨P,⟨hP,heP⟩,uniq⟩ := part e ((memS' e).mpr ⟨he,hep⟩)
        refine ⟨P,⟨List.mem_cons_of_mem _ hP,heP⟩,?_⟩
        rintro P' ⟨hP',heP'⟩
        rcases List.mem_cons.mp hP' with eq | hP'
        · rw [eq] at heP'
          exact absurd heP' hep
        · exact uniq P' ⟨hP',heP'⟩
    · intro v u hvu fx
      by_cases hep : s(v,u) ∈ p.edges
      · refine ⟨⟨y₁,y,p⟩,List.mem_cons_self,?_⟩
        rcases struct v u hep with ⟨_,ne⟩ | h | h
        · exact absurd fx ne
        · exact Or.inl h
        · exact Or.inr h
      · obtain ⟨P,hP,h⟩ := ends v u ((memS' _).mpr ⟨hvu,hep⟩) fx
        exact ⟨P,List.mem_cons_of_mem _ hP,h⟩

/-- The pairing of the odd labels by the paths of a forest (lines
2345–2353): "every odd label supplies exactly one such end, so the paths
pair the odd labels." -/
theorem forestPathPairing : ForestPathPairing.{u} := by
  intro L _ F hF
  obtain ⟨π,A,B,count⟩ := exists_pairing F
  have one : ∀ v u u', F.Adj v u → F.Adj v u' → π v u = u → π v u' = u' → u = u' := by
    intro v u u' hu hu' fu fu'
    have le : ((F.neighborFinset v).filter fun w => π v w = w).card ≤ 1 := by
      rw [count v]
      omega
    exact card_le_one.mp le u (mem_filter.mpr ⟨(F.mem_neighborFinset v u).mpr hu,fu⟩) u'
      (mem_filter.mpr ⟨(F.mem_neighborFinset v u').mpr hu',fu'⟩)
  have oddOf : ∀ v u, F.Adj v u → π v u = u → Odd (F.degree v) := by
    intro v u hu fu
    have pos : 0 < ((F.neighborFinset v).filter fun w => π v w = w).card :=
      card_pos.mpr ⟨u,mem_filter.mpr ⟨(F.mem_neighborFinset v u).mpr hu,fu⟩⟩
    rw [count v] at pos
    rw [Nat.odd_iff]
    omega
  obtain ⟨paths,good,part,ends⟩ := divide hF π A B _ F.edgeFinset rfl
    (fun v u h => (SimpleGraph.mem_edgeSet F).mp (SimpleGraph.mem_edgeFinset.mp h))
    (fun v u h => SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet F).mpr
      (A v u ((SimpleGraph.mem_edgeSet F).mp (SimpleGraph.mem_edgeFinset.mp h)))))
  have startEdge : ∀ P ∈ paths, F.Adj P.1 P.2.2.snd ∧ s(P.1,P.2.2.snd) ∈ P.2.2.edges :=
    fun P hP => ⟨P.2.2.adj_snd (good P hP).2.1,P.2.2.mk_start_snd_mem_edges (good P hP).2.1⟩
  have endEdge : ∀ P ∈ paths, F.Adj P.2.1 P.2.2.penultimate ∧
      s(P.2.1,P.2.2.penultimate) ∈ P.2.2.edges := by
    intro P hP
    refine ⟨(P.2.2.adj_penultimate (good P hP).2.1).symm,?_⟩
    rw [Sym2.eq_swap]
    exact P.2.2.mk_penultimate_end_mem_edges (good P hP).2.1
  refine ⟨paths,?_,?_,?_,?_⟩
  · intro P hP
    refine ⟨(good P hP).1,fun eq => ?_⟩
    obtain ⟨x,y,p⟩ := P
    have eq' : x = y := eq
    subst eq'
    have isPath : p.IsPath := (good _ hP).1
    have notNil : ¬ p.Nil := (good _ hP).2.1
    exact notNil (SimpleGraph.Walk.isPath_iff_nil.mp isPath)
  · intro e he
    exact part e (SimpleGraph.mem_edgeFinset.mpr he)
  · intro j hj
    have pos : 0 < ((F.neighborFinset j).filter fun w => π j w = w).card := by
      rw [count j]
      rw [Nat.odd_iff] at hj
      omega
    obtain ⟨u,hu⟩ := card_pos.mp pos
    obtain ⟨hnb,fu⟩ := mem_filter.mp hu
    have adj : F.Adj j u := (F.mem_neighborFinset j u).mp hnb
    have inS : s(j,u) ∈ F.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet F).mpr adj)
    have onPath : ∀ P ∈ paths, (j = P.1 ∨ j = P.2.1) → s(j,u) ∈ P.2.2.edges := by
      intro P hP hj'
      rcases hj' with eq | eq
      · have su := one j u P.2.2.snd adj (eq ▸ (startEdge P hP).1) fu
          (by rw [eq]; exact (good P hP).2.2.2.1)
        rw [su,eq]
        exact (startEdge P hP).2
      · have su := one j u P.2.2.penultimate adj (eq ▸ (endEdge P hP).1) fu
          (by rw [eq]; exact (good P hP).2.2.2.2)
        rw [su,eq]
        exact (endEdge P hP).2
    obtain ⟨P,hP,hjP⟩ := ends j u inS fu
    have jP : j = P.1 ∨ j = P.2.1 := hjP.imp (fun h => h.1) fun h => h.1
    obtain ⟨Q,_,uniq⟩ := part s(j,u) inS
    refine ⟨P,⟨hP,jP⟩,?_⟩
    rintro P' ⟨hP',jP'⟩
    rw [uniq P' ⟨hP',onPath P' hP' jP'⟩,uniq P ⟨hP,onPath P hP jP⟩]
  · intro P hP
    exact ⟨oddOf _ _ (startEdge P hP).1 (good P hP).2.2.2.1,
      oddOf _ _ (endEdge P hP).1 (good P hP).2.2.2.2⟩

end Overfull.V64.Crossings
