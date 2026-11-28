import Overfull.FourLabel
import Mathlib.Data.Fintype.EquivFin

/-! Induction over supported labels in the tight-cut decomposition. -/

namespace Overfull.FourContract

open Finset ContractCircuit
open scoped Classical
universe u

structure Instance {V P E : Type*} (G : System V P E) (es : Finset E) (T : Finset V) : Prop where
  supported : ∀ e ∈ es, (G.left e).1∈T ∧ (G.right e).1∈T
  loopless : ∀ e ∈ es, (G.left e).1≠(G.right e).1
  even : EvenCuts G es.val
  admissible : Admissible G es.val

structure TightShore {V P E : Type*} (G : System V P E) (es : Finset E) (T : Finset V) where
  shore : Finset V
  subset : shore⊆T
  occupied : shore.Nonempty
  size : shore.card+1<T.card
  anchor : Port V P
  active : anchor.1∈T
  outside : anchor.1∉shore
  tight : slack G es.val (pullSide (shore : Set V) (atLabel none)) (portMark G anchor) = 0

private theorem entry {X Y : Type*} (f : X→Multiset Y) (ls : List X) {x : X} (hx : x∈ls) :
    f x ≤ (ls.map f).sum := by
  induction ls with
  | nil => simp at hx
  | cons a ls ih =>
    rcases List.mem_cons.mp hx with rfl|later
    · simp
    · exact (ih later).trans (by simp)

private theorem route_supported {V P E : Type*} (G : System V P E) {a b : Port V P}
    {es : Multiset E} {vs : Multiset V} (r : Route G a b es vs) (ok : V→Prop)
    (ends : ∀ e∈es, ok (G.left e).1 ∧ ok (G.right e).1) :
    ok a.1 ∧ ok b.1 ∧ ∀ x∈vs, ok x := by
  induction r with
  | forward e => exact ⟨(ends e (by simp)).1,(ends e (by simp)).2,by simp⟩
  | backward e => exact ⟨(ends e (by simp)).2,(ends e (by simp)).1,by simp⟩
  | join _ _ eq ne ih jh =>
    obtain ⟨ha,hb,hs⟩ := ih (fun e h => ends e (Multiset.mem_add.mpr (Or.inl h)))
    obtain ⟨hc,hd,ht⟩ := jh (fun e h => ends e (Multiset.mem_add.mpr (Or.inr h)))
    refine ⟨ha,hd,?_⟩
    intro x hx
    simp only [Multiset.mem_add,Multiset.mem_singleton] at hx
    rcases hx with (h|rfl)|h
    · exact hs _ h
    · exact hb
    · exact ht _ h

private theorem positive {V P E : Type*} {G : System V P E} {a b : Port V P}
    {es : Multiset E} {vs : Multiset V} (r : Route G a b es vs) : 0<es.card := by
  induction r with
  | forward e => simp
  | backward e => simp
  | join _ _ _ _ ih jh => rw [Multiset.card_add]; omega

private theorem distinct_index {X Y : Type*} (f : X→Multiset Y) (ls : List X)
    (nonempty : ∀ x, 0<(f x).card) (nd : (ls.map f).sum.Nodup) : ls.Nodup := by
  classical
  induction ls with
  | nil => simp
  | cons x rest ih =>
    change (f x+(rest.map f).sum).Nodup at nd
    obtain ⟨_,tail,dis⟩ := Multiset.nodup_add.mp nd
    apply List.nodup_cons.mpr
    refine ⟨?_,ih tail⟩
    intro hx
    obtain ⟨e,he⟩ := Multiset.card_pos_iff_exists_mem.mp (nonempty x)
    exact Multiset.disjoint_left.mp dis he (Multiset.mem_of_le (entry f rest hx) he)

/-- Solve a tight cut using induction only on the actual inner and outer
inventories. The set of allowed labels strictly shrinks in both calls, and
each retained or compressed edge preserves a distinct identity. -/
theorem decompose_smaller {V P E : Type u} (G : System V P E) (es : Finset E) (T : Finset V)
    (good : Instance G es T) (cut : TightShore G es T)
    (ih : ∀ {W Q D : Type u} (K : System W Q D) (fs : Finset D) (U : Finset W),
      U.card<T.card → Instance K fs U → HasDecomposition K fs.val) : HasDecomposition G es.val := by
  classical
  let S := cut.shore
  let shore := (S : Set V)
  let a := cut.anchor
  let outside (e : E) := (G.left e).1∉shore ∧ (G.right e).1∉shore
  let B := es.subtype outside
  let base := B.toList
  let sub := es.filter (fun e => ¬outside e)
  have baseEq : ((base.map Subtype.val : List E) : Multiset E)=(es.filter outside).val := by
    change (B.toList.map Subtype.val : Multiset E)=_
    rw [← Multiset.map_coe,Finset.coe_toList]
    exact congrArg Finset.val (Finset.subtype_map outside (s:=es))
  have split : (↑(base.map Subtype.val) : Multiset E)+sub.val=es.val := by
    rw [baseEq]
    exact Multiset.filter_add_not _ _
  have baseOut (e : E) (he : e∈(↑(base.map Subtype.val) : Multiset E)) : outside e := by
    rw [baseEq] at he
    exact (mem_filter.mp he).2
  have meets (e : E) (he : e∈sub) : (G.left e).1∈shore ∨ (G.right e).1∈shore := by
    by_cases h : (G.left e).1∈shore
    · exact Or.inl h
    · exact Or.inr (by by_contra hr; exact (mem_filter.mp he).2 ⟨h,hr⟩)
  let K := contracted G shore a
  let Z := insert none (S.map ⟨some,Option.some_injective V⟩)
  have inZ (p : Port V P) : (crush shore a p).1∈Z := by
    by_cases h : p.1∈S <;> simp [crush,shore,Z,h]
  have zsize : Z.card<T.card := by
    rw [show Z.card=S.card+1 by simp [Z]]
    exact cut.size
  have ki : Instance K sub Z := by
    refine ⟨fun e _ => ⟨inZ _,inZ _⟩,?_,?_,?_⟩
    · intro e he
      have ne := good.loopless e (mem_filter.mp he).1
      change (crush shore a (G.left e)).1≠(crush shore a (G.right e)).1
      by_cases hl : (G.left e).1∈shore
      · by_cases hr : (G.right e).1∈shore
        · simpa [crush,hl,hr] using ne
        · simp [crush,hl,hr]
      · have hr := (meets e he).resolve_left hl
        simp [crush,hl,hr]
    · exact contracted_even_cuts G shore a _ sub.val baseOut (split.symm ▸ good.even)
    · exact contracted_admissible G shore a cut.outside _ sub.val baseOut meets
        (fun e he => good.loopless e (mem_filter.mp he).1) (split.symm ▸ good.admissible) (split.symm ▸ cut.tight)
  obtain ⟨inner,cover⟩ := ih K sub Z zsize ki
  have original : (↑(base.map Subtype.val) : Multiset E)+(inner.map Circuit.edges).sum=es.val := cover ▸ split
  obtain ⟨kept,paths,safe,pair,adm,glue⟩ := tight_cut_reduction G shore a cut.outside base inner
    (by rw [cover]; exact meets) (original.symm ▸ es.nodup) (original.symm ▸ good.admissible)
  have pi : (kept.map Circuit.edges).sum+(paths.map CrossingPath.edges).sum=sub.val := pair.trans cover
  have em := outer_even_cuts G shore a cut.outside base kept paths safe
    (by rw [pi]; exact meets) (by rw [pi,split]; exact good.even)
  let O := outerSystem G shore a
  let bag := outerInventory G shore a base paths
  have pathNd : paths.Nodup := distinct_index CrossingPath.edges paths (fun p => positive p.walk)
    (Multiset.nodup_add.mp (pi.symm ▸ sub.nodup)).2.1
  have bn : bag.Nodup := by
    change (base.map Sum.inl ++ paths.map Sum.inr : List _).Nodup
    apply List.Nodup.append
    · exact B.nodup_toList.map Sum.inl_injective
    · exact pathNd.map Sum.inr_injective
    · intro x hx hy
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,eq⟩ := List.mem_map.mp hy
      contradiction
  let fs : Finset _ := ⟨bag,bn⟩
  have ssize : (T\S).card<T.card := by
    rw [card_sdiff_of_subset cut.subset]
    have pos := card_pos.mpr cut.occupied
    have le := card_le_card cut.subset
    change 0<S.card at pos
    change S.card≤T.card at le
    change T.card-S.card<T.card
    omega
  have oi : Instance O fs (T\S) := by
    refine ⟨?_,?_,em,adm⟩
    · rintro (x|p) he
      · have bx : x∈base := by simpa [fs,bag,outerInventory] using he
        have hs : x.val∈es := (Finset.mem_subtype.mp (Finset.mem_toList.mp bx))
        have ends := good.supported x.val hs
        exact ⟨mem_sdiff.mpr ⟨ends.1,x.property.1⟩,mem_sdiff.mpr ⟨ends.2,x.property.2⟩⟩
      · have px : p∈paths := by simpa [fs,bag,outerInventory] using he
        have sup (e : E) (he : e∈p.edges) : (G.left e).1∈T ∧ (G.right e).1∈T := by
          have hs : e∈(paths.map CrossingPath.edges).sum := Multiset.mem_of_le (entry _ _ px) he
          have su : e∈sub.val := pi ▸ Multiset.mem_add.mpr (Or.inr hs)
          exact good.supported e (mem_filter.mp su).1
        exact ⟨mem_sdiff.mpr ⟨cut.active,cut.outside⟩,mem_sdiff.mpr ⟨(route_supported G p.walk _ sup).2.1,p.outside⟩⟩
    · rintro (x|p) he
      · have bx : x∈base := by simpa [fs,bag,outerInventory] using he
        exact good.loopless _ (Finset.mem_subtype.mp (Finset.mem_toList.mp bx))
      · exact p.different.symm
  obtain ⟨outer,eq⟩ := ih O fs (T\S) ssize oi
  exact original ▸ glue outer eq

def movePort {V W P : Type*} (f : V→W) (p : Port V P) : Port W P := (f p.1,p.2)

def rename {V W P E : Type*} (f : V→W) (G : System V P E) : System W P E :=
  ⟨fun e => movePort f (G.left e),fun e => movePort f (G.right e)⟩

private theorem moveRoute {V W P E : Type*} {G : System V P E} (H : System W P E)
    (f : V→W) {a b} {es vs} (r : Route G a b es vs)
    (ends : ∀ e∈es, H.left e=movePort f (G.left e) ∧ H.right e=movePort f (G.right e)) :
    Route H (movePort f a) (movePort f b) es (vs.map f) := by
  induction r with
  | forward e =>
    obtain ⟨l,r⟩ := ends e (by simp)
    simpa only [Multiset.map_zero,←l,←r] using (Route.forward (G:=H) e)
  | backward e =>
    obtain ⟨l,r⟩ := ends e (by simp)
    simpa only [Multiset.map_zero,←l,←r] using (Route.backward (G:=H) e)
  | join r t eq ne ih jh =>
    have hr := ih (fun e he => ends e (Multiset.mem_add.mpr (Or.inl he)))
    have ht := jh (fun e he => ends e (Multiset.mem_add.mpr (Or.inr he)))
    simpa only [movePort,Multiset.map_add,Multiset.map_singleton] using Route.join hr ht (congrArg f eq) ne

/-- A relabeling injective on the supported labels lifts an entire
decomposition and preserves all the edge identities of every circuit. -/
theorem move_decomposition {V W P E : Type*} (G : System V P E) (H : System W P E)
    (f : V→W) (T : Finset V) (es : Multiset E)
    (injective : Set.InjOn f (T : Set V))
    (support : ∀ e∈es, (G.left e).1∈T ∧ (G.right e).1∈T)
    (endMap : ∀ e∈es, H.left e=movePort f (G.left e) ∧ H.right e=movePort f (G.right e))
    (decomp : HasDecomposition G es) : HasDecomposition H es := by
  classical
  obtain ⟨cs,cover⟩ := decomp
  have single (c : Circuit G) (hc : c∈cs) : ∃ c' : Circuit H, c'.edges=c.edges := by
    have belong (e : E) (he : e∈c.edges) : e∈es := cover ▸ Multiset.mem_of_le (entry _ _ hc) he
    have walk := moveRoute H f c.walk (fun e he => endMap e (belong e he))
    have inside := route_supported G c.walk (·∈T) (fun e he => support e (belong e he))
    have all {v} (hv : v∈c.start.1 ::ₘ c.interior) : v∈T := by
      rcases Multiset.mem_cons.mp hv with rfl|h
      · exact inside.1
      · exact inside.2.2 _ h
    have simp' := c.simple.map_on (fun x hx y hy eq => injective (all hx) (all hy) eq)
    refine ⟨⟨movePort f c.start,movePort f c.finish,c.edges,c.interior.map f,walk,
      congrArg f c.closed,c.allowed,?_,c.distinctEdges⟩,rfl⟩
    simpa only [movePort,Multiset.map_cons] using simp'
  choose g kept using single
  refine ⟨cs.pmap g (fun _ h => h),?_⟩
  rw [List.map_pmap]
  have eq : cs.pmap (fun c h => (g c h).edges) (fun _ h => h)=cs.map Circuit.edges := by
    have funcs : (fun c (h : c∈cs) => (g c h).edges) = (fun c _ => c.edges) := by
      funext c h
      exact kept c h
    rw [funcs,List.pmap_eq_map]
  exact eq ▸ cover

structure Placement {V : Type*} (T : Finset V) where
  encode : V→Fin 4
  decode : Fin 4→V
  inverse : ∀ v∈T, decode (encode v)=v

theorem placement {V : Type*} (T : Finset V) (pos : T.Nonempty) (small : T.card≤4) :
    Nonempty (Placement T) := by
  classical
  let e : T ↪ Fin 4 := (Fintype.equivFin T).toEmbedding.trans (Fin.castLEEmb (by simpa using small))
  obtain ⟨v₀,hv⟩ := pos
  let f (v : V) := if h : v∈T then e ⟨v,h⟩ else 0
  let g (u : Fin 4) := if h : ∃ w : T, e w=u then (h.choose).val else v₀
  refine ⟨⟨f,g,?_⟩⟩
  intro v hv
  let w : T := ⟨v,hv⟩
  have yes : ∃ w' : T,e w'=e w := ⟨w,rfl⟩
  have stage : f v=e w := by simp [f,hv,w]
  rw [stage]
  change (if h : ∃ w' : T, e w'=e w then (h.choose).val else v₀)=v
  split
  · rename_i hy
    exact congrArg Subtype.val (e.injective hy.choose_spec)
  · contradiction

namespace Placement

variable {V P E : Type u} {T : Finset V} (q : Placement T) (G : System V P E) (es : Finset E)

noncomputable def labels := T.image q.encode

theorem belongs {v} (h : v∈T) : q.encode v∈q.labels := mem_image_of_mem _ h

theorem inv {v} (h : v∈q.labels) : q.encode (q.decode v)=v := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h
  rw [q.inverse w hw]

theorem dec_mem {v} (h : v∈q.labels) : q.decode v∈T := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h
  rwa [q.inverse w hw]

theorem count : q.labels.card=T.card :=
  card_image_of_injOn fun x hx y hy e => (q.inverse x hx).symm.trans ((congrArg q.decode e).trans (q.inverse y hy))

private theorem sum_nonnegative (xs : Multiset ℤ) (h : ∀ x∈xs,0≤x) : 0≤xs.sum := by
  induction xs using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
    rw [Multiset.sum_cons]
    exact add_nonneg (h _ (Multiset.mem_cons_self ..)) (ih (fun z hz => h _ (Multiset.mem_cons_of_mem hz)))

theorem instance_rename (good : Instance G es T) : Instance (rename q.encode G) es q.labels := by
  classical
  let K := rename q.encode G
  have left (e : E) (he : e∈es) := q.inverse _ (good.supported e he).1
  have right (e : E) (he : e∈es) := q.inverse _ (good.supported e he).2
  refine ⟨fun e he => ⟨q.belongs (good.supported e he).1,q.belongs (good.supported e he).2⟩,?_,
    fun s => good.even (s ∘ q.encode),?_⟩
  · intro e he eq
    exact good.loopless e he ((left e he).symm.trans ((congrArg q.decode eq).trans (right e he)))
  · intro s p
    by_cases active : p.1∈q.labels
    · have equiv (u : Port V P) (hu : u.1∈T) : movePort q.encode u=p ↔ u=movePort q.decode p := by
        constructor
        · intro eq
          apply Prod.ext
          · exact (q.inverse _ hu).symm.trans (congrArg q.decode (congrArg Prod.fst eq))
          · exact congrArg (fun x : Port (Fin 4) P => x.2) eq
        · intro eq
          apply Prod.ext
          · exact (congrArg q.encode (congrArg Prod.fst eq)).trans (q.inv active)
          · exact congrArg (fun x : Port V P => x.2) eq
      have masks (e : E) (he : e∈es) : portMark K p e = portMark G (movePort q.decode p) e := by
        simp only [portMark,K,rename,equiv _ (good.supported e he).1,equiv _ (good.supported e he).2]
      have eq : slack K es.val s (portMark K p) =
          slack G es.val (s ∘ q.encode) (portMark G (movePort q.decode p)) := by
        apply congrArg Multiset.sum
        exact Multiset.map_congr rfl fun e he => congrArg (score _ _) (masks e he)
      exact eq.symm ▸ good.admissible _ _
    · have no (u : Port V P) (inside : u.1∈T) : movePort q.encode u≠p :=
        fun eq => active (congrArg Prod.fst eq ▸ q.belongs inside)
      apply sum_nonnegative
      intro z hz
      obtain ⟨e,he,rfl⟩ := Multiset.mem_map.mp hz
      have mark : portMark K p e = false := by
        simp [portMark,K,rename,no _ (good.supported e he).1,no _ (good.supported e he).2]
      change 0≤score (s (K.left e).1) (s (K.right e).1) (portMark K p e)
      rw [mark]
      cases s (K.left e).1 <;> cases s (K.right e).1 <;> decide

theorem lift (good : Instance G es T) (dec : HasDecomposition (rename q.encode G) es.val) :
    HasDecomposition G es.val := by
  apply move_decomposition (rename q.encode G) G q.decode q.labels _ _ _ _ dec
  · intro x hx y hy eq
    exact (q.inv hx).symm.trans ((congrArg q.encode eq).trans (q.inv hy))
  · exact (q.instance_rename G es good).supported
  · intro e he
    obtain ⟨left,right⟩ := good.supported e he
    exact ⟨Prod.ext (q.inverse _ left).symm rfl,Prod.ext (q.inverse _ right).symm rfl⟩

end Placement

/-- A cut that agrees on the active labels with neither a trivial cut nor the
marked label's own star has a nonempty opposite shore and at least two labels
on the anchor side. -/
theorem shore_of_nonstar {V P E : Type*} (G : System V P E) (es : Finset E) (T : Finset V)
    (good : Instance G es T) (s : V→Bool) (p : Port V P) (hp : p.1∈T)
    (zero : slack G es.val s (portMark G p)=0)
    (bad : ¬∃ t : V→Bool, ((t=(fun _ => false) ∨ t=(fun _ => true)) ∨
      (t=atLabel p.1 ∨ t=(fun x => !atLabel p.1 x))) ∧ ∀ v∈T, s v=t v) :
    Nonempty (TightShore G es T) := by
  classical
  let S := T.filter (fun x => s x≠s p.1)
  have nonempty : S.Nonempty := by
    by_contra h
    apply bad
    refine ⟨fun _ => s p.1,Or.inl (by cases s p.1 <;> simp),?_⟩
    intro x hx
    by_contra ne
    exact h ⟨x,mem_filter.mpr ⟨hx,ne⟩⟩
  have other : ∃ w∈T, w≠p.1 ∧ s w=s p.1 := by
    by_contra! h
    apply bad
    cases val : s p.1 with
    | false =>
      refine ⟨fun x => !atLabel p.1 x,Or.inr (Or.inr rfl),?_⟩
      intro x hx
      by_cases eq : x=p.1
      · simp [eq,atLabel,val]
      · have ne := h x hx eq
        cases hv : s x <;> simp_all [atLabel]
    | true =>
      refine ⟨atLabel p.1,Or.inr (Or.inl rfl),?_⟩
      intro x hx
      by_cases eq : x=p.1
      · simp [eq,atLabel,val]
      · have ne := h x hx eq
        cases hv : s x <;> simp_all [atLabel]
  obtain ⟨w,hw,ne,ws⟩ := other
  have out : p.1∉S := by simp [S]
  have clear : w∉S := by simp [S,ws]
  have room : insert p.1 (insert w S) ⊆ T :=
    insert_subset hp (insert_subset hw (filter_subset _ _))
  have less := card_le_card room
  rw [card_insert_of_notMem (show p.1∉insert w S by simp [ne.symm,out]),card_insert_of_notMem clear] at less
  refine ⟨⟨S,filter_subset _ _,nonempty,by omega,p,hp,out,?_⟩⟩
  let side := pullSide (S : Set V) (atLabel none)
  have side_eq (x : V) (hx : x∈T) : side x=decide (s x=s p.1) := by
    by_cases eq : s x=s p.1 <;> simp [side,pullSide,atLabel,S,hx,eq]
  have adjust : ∀ a b c d : Bool, score (decide (a=d)) (decide (b=d)) c=score a b c := by decide
  change slack G es.val side (portMark G p)=0
  rw [←zero]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro e he
  rw [side_eq _ (good.supported e he).1,side_eq _ (good.supported e he).2]
  apply adjust

/-- A terminal reduction changes only the forbidden parts before either
contracting a tight shore or extracting a compatible circuit. The remaining
edge inventory is required to be genuinely smaller. -/
def LocalReduction : Prop :=
  ∀ {P E : Type} (G : System (Fin 4) P E) (es : Finset E) (T : Finset (Fin 4)),
    es.Nonempty → Instance G es T → ∃ (Q : Type) (H : System (Fin 4) Q E),
      Instance H es T ∧ (HasDecomposition H es.val → HasDecomposition G es.val) ∧
      (Nonempty (TightShore H es T) ∨ ∃ (c : Circuit H) (rest : Finset E),
        rest.val+c.edges=es.val ∧ rest.card<es.card ∧ Instance H rest T)

/-- Lexicographic induction on the number of supported labels and the number
of distinct edge copies. Every invocation of the terminal reduction has
exactly four available labels and its actual supported subset. -/
theorem decompose_four (reduce : LocalReduction) {V P E : Type} (G : System V P E)
    (es : Finset E) (T : Finset V) (small : T.card≤4) (good : Instance G es T) :
    HasDecomposition G es.val := by
  classical
  let Goal (n k : ℕ) := ∀ {W Q D : Type} (H : System W Q D) (fs : Finset D) (U : Finset W),
    U.card=n → fs.card=k → U.card≤4 → Instance H fs U → HasDecomposition H fs.val
  have all (n : ℕ) : ∀ k,Goal n k := by
    induction n using Nat.strong_induction_on with
    | h n below =>
      intro k
      induction k using Nat.strong_induction_on with
      | h k fewer =>
        intro W Q D H fs U order size max lab
        by_cases pos : fs.Nonempty
        · obtain ⟨e,he⟩ := pos
          obtain ⟨q⟩ := placement U ⟨_,(lab.supported e he).1⟩ max
          obtain ⟨Q',J,jg,lift,split⟩ := reduce (rename q.encode H) fs q.labels ⟨e,he⟩ (q.instance_rename H fs lab)
          apply q.lift H fs lab ∘ lift
          rcases split with ⟨cut⟩|⟨c,rest,eq,smaller,rg⟩
          · apply decompose_smaller J fs q.labels jg (Classical.choice cut)
            intro A B C K as U' smaller kg
            have less : U'.card<n := smaller.trans_eq (q.count.trans order)
            exact below U'.card less as.card K as U' rfl rfl (less.le.trans (order ▸ max)) kg
          · obtain ⟨circuits,eq'⟩ := fewer rest.card (smaller.trans_eq size) J rest q.labels
              (q.count.trans order) rfl (q.count ▸ max) rg
            refine ⟨c::circuits,?_⟩
            change c.edges+(circuits.map Circuit.edges).sum=fs.val
            rw [eq',add_comm,eq]
        · have emp := not_nonempty_iff_eq_empty.mp pos
          exact ⟨[],by simp [emp]⟩
  exact all _ _ G es T rfl rfl small good

theorem terminal_reduction : LocalReduction := by
  classical
  intro P E G es T pos good
  let H := FourLabel.normalized G es.val
  have hg : Instance H es T := ⟨good.supported,good.loopless,good.even,
    FourLabel.normalized_admissible G es.val good.loopless good.admissible⟩
  refine ⟨Option P,H,hg,FourLabel.lift_changed_decomposition G _ es.val,?_⟩
  by_cases stars : FourLabel.TightStarsOn H es.val T
  · obtain ⟨c,r,eq,_,_,smaller,nd,adm,even⟩ := FourLabel.peel_terminal_on H es T pos hg.supported
      hg.loopless hg.admissible hg.even (FourLabel.normalized_complemented G es.val good.loopless) stars
    have sub (e : E) (he : e∈r) : e∈es := by
      change e∈es.val
      rw [←eq]
      exact Multiset.mem_add.mpr (Or.inl he)
    exact Or.inr ⟨c,⟨r,nd⟩,eq,smaller,fun e he => hg.supported e (sub e he),
      fun e he => hg.loopless e (sub e he),even,adm⟩
  · obtain ⟨s,p,active,zero,bad⟩ : ∃ s p, p.1∈T ∧ slack H es.val s (portMark H p)=0 ∧
        ¬∃ t : Fin 4→Bool, (FourLabel.TrivialCut t ∨ FourLabel.OwnStar t p.1) ∧ ∀ v∈T,s v=t v := by
      by_contra! no
      exact stars no
    exact Or.inl (shore_of_nonstar H es T hg s p active zero bad)

/-- The elementary four-label decomposition for an inventory of distinct
edge copies, with arbitrary parallel multiplicities and forbidden parts. -/
theorem four_label_copies {V P E : Type} (G : System V P E) (es : Finset E) (T : Finset V)
    (small : T.card≤4) (good : Instance G es T) : HasDecomposition G es.val :=
  decompose_four terminal_reduction G es T small good

/-- Unconditional four-label compatible circuit decomposition, including
multiset inventories with repeated identifiers. -/
theorem four_label_decomposition {V P E : Type} (G : System V P E) : FourLabelDecomposition G := by
  apply FourLabel.of_occurrence_decompositions
  intro n f T small supported loopless even adm
  exact four_label_copies (FourLabel.reindex G f) univ T small
    ⟨fun e _ => supported e,fun e _ => loopless e,even,adm⟩

/-- The nontrivial tight-cut branch of the five-label lemma uses only the
four-label theorem established above. -/
theorem five_label_tight_cut {V P E : Type} (G : System V P E) (es : Finset E) (T : Finset V)
    (small : T.card≤5) (good : Instance G es T) (cut : TightShore G es T) :
    HasDecomposition G es.val := by
  apply decompose_smaller G es T good cut
  intro W Q D H fs U lt hg
  exact four_label_copies H fs U (by omega) hg

end Overfull.FourContract
