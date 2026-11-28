import Mathlib.Data.Multiset.Bind
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Ring.Int.Parity

/-! Expansion of the contracted paths in the tight-cut reduction of §4.1.
An edge has a distinct identity even when its two endpoints are parallel
to those of another edge. Ports record labels and their forbidden parts. -/

namespace Overfull.ContractCircuit

abbrev Port (V P : Type*) := V × P

structure System (V P E : Type*) where
  left : E → Port V P
  right : E → Port V P

variable {V P E D : Type*}

/-- A nonempty walk with a direction of traversal. A join checks both the
common label and the distinction between its two forbidden parts. The
multisets count actual edges and internal vertex occurrences, respectively. -/
inductive Route (G : System V P E) :
    Port V P → Port V P → Multiset E → Multiset V → Prop where
  | forward (e : E) : Route G (G.left e) (G.right e) {e} 0
  | backward (e : E) : Route G (G.right e) (G.left e) {e} 0
  | join {a b c d : Port V P} {es fs : Multiset E} {ks js : Multiset V}
      (first : Route G a b es ks) (second : Route G c d fs js)
      (same : b.1 = c.1) (allowed : b.2 ≠ c.2) :
      Route G a d (es + fs) (ks + {b.1} + js)

theorem Route.reverse {G : System V P E} {a b : Port V P} {es : Multiset E} {vs : Multiset V}
    (r : Route G a b es vs) : Route G b a es vs := by
  induction r with
  | forward => exact .backward _
  | backward => exact .forward _
  | join _ _ same allowed h₁ h₂ =>
    simpa only [← same, add_comm, add_left_comm, add_assoc] using
      Route.join h₂ h₁ same.symm allowed.symm

/-- A simple compatible closed walk, including a digon on distinct parallel
edges. The initial label is counted just once in the simplicity check. -/
structure Circuit (G : System V P E) where
  start : Port V P
  finish : Port V P
  edges : Multiset E
  interior : Multiset V
  walk : Route G start finish edges interior
  closed : finish.1 = start.1
  allowed : finish.2 ≠ start.2
  simple : (start.1 ::ₘ interior).Nodup
  distinctEdges : edges.Nodup

/-- The path replacing one outer edge. Its endpoints include the precise
forbidden parts of the two original boundary incidences. An unchanged
edge has an empty interior. -/
structure Replacement (G : System V P E) (H : System V P D) (e : E) where
  edges : Multiset D
  interior : Multiset V
  walk : Route H (G.left e) (G.right e) edges interior
  simple : interior.Nodup

variable {G : System V P E} {H : System V P D}

/-- Splice paths into an outer walk in its actual order of traversal.
Reversed edges use the reversed path and keep their original end ports. -/
theorem expand_route (r : ∀ e, Replacement G H e)
    {a b : Port V P} {es : Multiset E} {vs : Multiset V} (walk : Route G a b es vs) :
    Route H a b (es.bind (fun e => (r e).edges)) (vs + es.bind (fun e => (r e).interior)) := by
  induction walk with
  | forward e => simpa using (r e).walk
  | backward e => simpa using (r e).walk.reverse
  | join _ _ eq ne h₁ h₂ =>
    simpa only [Multiset.add_bind, add_comm, add_left_comm, add_assoc] using Route.join h₁ h₂ eq ne

private theorem join_charge [DecidableEq V] [DecidableEq P] (p b c : Port V P)
    (same : b.1 = c.1) (allowed : b.2 ≠ c.2) :
    (if b = p then 1 else 0) + (if c = p then 1 else 0) ≤
      (if p.1 = b.1 then 1 else 0 : ℕ) := by
  by_cases h : b = p
  · subst p
    have hc : c ≠ b := fun eq => allowed (congrArg Prod.snd eq.symm)
    simp [hc]
  · by_cases hc : c = p
    · subst p; simp [h, same]
    · simp [h, hc]

/-- A specified vertex of the contracted shore can occur at most once per
incidence of the common outside port. This counts occurrences with
multiplicity even for walks which are not simple. -/
theorem replacement_charge [DecidableEq V] [DecidableEq P] (r : ∀ e, Replacement G H e)
    (p : Port V P) (anchored : ∀ e, (r e).interior ≠ 0 → G.left e = p ∨ G.right e = p)
    (x : V) {a b : Port V P} {es : Multiset E} {vs : Multiset V} (walk : Route G a b es vs) :
    (es.bind (fun e => (r e).interior)).count x ≤
      vs.count p.1 + (if a = p then 1 else 0) + (if b = p then 1 else 0) := by
  have single (e : E) : (r e).interior.count x ≤
      (if G.left e = p then 1 else 0) + (if G.right e = p then 1 else 0) := by
    by_cases hz : (r e).interior = 0
    · simp [hz]
    have hb := Multiset.nodup_iff_count_le_one.mp (r e).simple x
    rcases anchored e hz with left | right
    · simp [left]; omega
    · simp [right]; omega
  induction walk with
  | forward e => simpa using single e
  | backward e => simpa [add_comm] using single e
  | join _ _ same allowed h₁ h₂ =>
    have joint := join_charge p _ _ same allowed
    simp only [Multiset.add_bind, Multiset.count_add, Multiset.count_singleton]
    omega

/-- Labels in the original outer circuit are all outside the contracted
shore. Its replacement paths cannot repeat a label of that shore. -/
theorem lifted_simple [DecidableEq V] [DecidableEq P] (r : ∀ e, Replacement G H e)
    (p : Port V P) (shore : Set V)
    (anchored : ∀ e, (r e).interior ≠ 0 → G.left e = p ∨ G.right e = p)
    (inside : ∀ e x, x ∈ (r e).interior → x ∈ shore) (c : Circuit G)
    (outside : ∀ x ∈ c.start.1 ::ₘ c.interior, x ∉ shore) :
    (c.start.1 ::ₘ (c.interior + c.edges.bind (fun e => (r e).interior))).Nodup := by
  apply Multiset.nodup_iff_count_le_one.mpr
  intro x
  rw [← Multiset.cons_add, Multiset.count_add]
  by_cases hx : x ∈ shore
  · have hn : x ∉ c.start.1 ::ₘ c.interior := fun h => outside x h hx
    have charge := replacement_charge r p anchored x c.walk
    have joint := join_charge p c.finish c.start c.closed c.allowed
    have once := Multiset.nodup_iff_count_le_one.mp c.simple p.1
    rw [Multiset.count_cons] at once
    rw [Multiset.count_eq_zero.mpr hn]
    rw [c.closed] at joint
    omega
  · have hn : x ∉ c.edges.bind (fun e => (r e).interior) := by
      intro h
      obtain ⟨e, _, he⟩ := Multiset.mem_bind.mp h
      exact hx (inside e x he)
    simpa only [Multiset.count_eq_zero.mpr hn, Nat.add_zero] using
      Multiset.nodup_iff_count_le_one.mp c.simple x

/-- The edges of the lifted circuit occur with precisely their prescribed
multiplicities. The two closing incidences have their original parts. -/
def liftCircuit [DecidableEq V] [DecidableEq P] (r : ∀ e, Replacement G H e)
    (p : Port V P) (shore : Set V)
    (anchored : ∀ e, (r e).interior ≠ 0 → G.left e = p ∨ G.right e = p)
    (inside : ∀ e x, x ∈ (r e).interior → x ∈ shore) (c : Circuit G)
    (outside : ∀ x ∈ c.start.1 ::ₘ c.interior, x ∉ shore)
    (disjointEdges : (c.edges.bind (fun e => (r e).edges)).Nodup) : Circuit H where
  start := c.start
  finish := c.finish
  edges := c.edges.bind (fun e => (r e).edges)
  interior := c.interior + c.edges.bind (fun e => (r e).interior)
  walk := expand_route r c.walk
  closed := c.closed
  allowed := c.allowed
  simple := lifted_simple r p shore anchored inside c outside
  distinctEdges := disjointEdges

private theorem entry_le_sum {A B : Type*} (f : A → Multiset B) (ls : List A)
    (x : A) (hx : x ∈ ls) : f x ≤ (ls.map f).sum := by
  induction ls with
  | nil => simp at hx
  | cons a ls ih =>
    rcases List.mem_cons.mp hx with rfl | later
    · simp [Multiset.zero_le]
    · exact (ih later).trans (by simp [Multiset.zero_le])

/-- Glue all outer circuits and adjoin the original circuits kept
separately. The inventory equation is the partition of old edge identities
into the replacement paths and the kept circuits. It implies edge
simplicity for each lifted circuit as well as exact global coverage. -/
theorem glue_decomposition [DecidableEq V] [DecidableEq P] (r : ∀ e, Replacement G H e)
    (p : Port V P) (shore : Set V)
    (anchored : ∀ e, (r e).interior ≠ 0 → G.left e = p ∨ G.right e = p)
    (inside : ∀ e x, x ∈ (r e).interior → x ∈ shore)
    (outer : List (Circuit G)) (kept : List (Circuit H))
    (outside : ∀ c ∈ outer, ∀ x ∈ c.start.1 ::ₘ c.interior, x ∉ shore)
    (inventory : Multiset D) (unique : inventory.Nodup)
    (cover : (outer.map (fun c => c.edges.bind (fun e => (r e).edges))).sum +
      (kept.map Circuit.edges).sum = inventory) :
    ∃ cycles : List (Circuit H), (cycles.map Circuit.edges).sum = inventory := by
  have each (c : Circuit G) (hc : c ∈ outer) : (c.edges.bind (fun e => (r e).edges)).Nodup := by
    apply Multiset.nodup_of_le _ unique
    rw [← cover]
    exact (entry_le_sum (fun d : Circuit G => d.edges.bind (fun e => (r e).edges)) outer c hc).trans
      (le_add_of_nonneg_right (Multiset.zero_le _))
  let lifted := outer.attach.map (fun c => liftCircuit r p shore anchored inside c.val
    (outside c.val c.property) (each c.val c.property))
  refine ⟨lifted ++ kept, ?_⟩
  simpa [lifted, List.map_map, Function.comp_def, liftCircuit] using cover

/-- Open a walk at a specified internal visit. Both new end ports are
identified, including the compatible transition between their parts. -/
theorem Route.split_at {a b : Port V P} {es : Multiset E} {vs : Multiset V}
    (walk : Route G a b es vs) (x : V) (hx : x ∈ vs) :
    ∃ u v es₁ es₂ vs₁ vs₂, Route G a u es₁ vs₁ ∧ Route G v b es₂ vs₂ ∧
      u.1 = x ∧ v.1 = x ∧ u.2 ≠ v.2 ∧ es = es₁ + es₂ ∧ vs = vs₁ + {x} + vs₂ := by
  induction walk with
  | forward => simp at hx
  | backward => simp at hx
  | @join a b c d es fs is js first second same allowed ih₁ ih₂ =>
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
    rcases hx with (left | rfl) | right
    · obtain ⟨u,v,e,f,k,j,pa,pb,eu,ev,hp,he,hk⟩ := ih₁ left
      refine ⟨u,v,e,f+fs,k,j+{b.1}+js,pa,.join pb second same allowed,eu,ev,hp,?_,?_⟩
      · rw [he, add_assoc]
      · rw [hk]; ac_rfl
    · exact ⟨b,c,es,fs,is,js,first,second,rfl,same.symm,allowed,rfl,rfl⟩
    · obtain ⟨u,v,e,f,k,j,pa,pb,eu,ev,hp,he,hk⟩ := ih₂ right
      refine ⟨u,v,es+e,f,is+{b.1}+k,j,.join first pa same allowed,pb,eu,ev,hp,?_,?_⟩
      · rw [he, add_assoc]
      · rw [hk]; ac_rfl

/-- Rotate a circuit to any indicated label without changing its physical
edges or vertex occurrences. -/
theorem Circuit.root_at (c : Circuit G) (x : V) (hx : x ∈ c.start.1 ::ₘ c.interior) :
    ∃ d : Circuit G, d.start.1 = x ∧ d.edges = c.edges ∧
      d.start.1 ::ₘ d.interior = c.start.1 ::ₘ c.interior := by
  rcases Multiset.mem_cons.mp hx with h | h
  · exact ⟨c,h.symm,rfl,rfl⟩
  obtain ⟨u,v,e,f,k,j,pa,pb,eu,ev,hp,he,hk⟩ := c.walk.split_at x h
  have all : v.1 ::ₘ (j + {c.finish.1} + k) = c.start.1 ::ₘ c.interior := by
    rw [hk, c.closed, ev, ← Multiset.singleton_add, ← Multiset.singleton_add]
    ac_rfl
  have edges : f + e = c.edges := by rw [he, add_comm]
  exact ⟨{ start := v, finish := u, edges := f+e, interior := j+{c.finish.1}+k
           walk := .join pb pa c.closed c.allowed, closed := eu.trans ev.symm
           allowed := hp, simple := all ▸ c.simple, distinctEdges := edges ▸ c.distinctEdges },
    ev, edges, all⟩

/-- Crushing the complement of the shore creates one new label, represented
by `none`. Its two parts distinguish the specified outside port from
every other boundary incidence. Original shore ports retain their parts. -/
noncomputable def crush (shore : Set V) (anchor u : Port V P) : Port (Option V) (P ⊕ Bool) := by
  classical
  exact if u.1 ∈ shore then (some u.1, Sum.inl u.2) else (none, Sum.inr (decide (u = anchor)))

noncomputable def contracted (G : System V P E) (shore : Set V) (anchor : Port V P) :
    System (Option V) (P ⊕ Bool) E where
  left e := crush shore anchor (G.left e)
  right e := crush shore anchor (G.right e)

private theorem shore_join (shore : Set V) (anchor u v : Port V P)
    (inside : (crush shore anchor u).1 ≠ none)
    (same : (crush shore anchor u).1 = (crush shore anchor v).1)
    (allowed : (crush shore anchor u).2 ≠ (crush shore anchor v).2) :
    u.1 = v.1 ∧ u.2 ≠ v.2 ∧ some u.1 = (crush shore anchor u).1 ∧ u.1 ∈ shore := by
  classical
  by_cases hu : u.1 ∈ shore <;> by_cases hv : v.1 ∈ shore <;> simp_all [crush]

/-- A contracted walk whose internal visits avoid the contracted label
lifts to the same original edge identities in traversal order. This
recovers both actual end ports from the input walk, without assuming where
its outside edge ends in the original graph. -/
theorem open_lift (G : System V P E) (shore : Set V) (anchor : Port V P)
    {a b : Port (Option V) (P ⊕ Bool)} {es : Multiset E} {ks : Multiset (Option V)}
    (r : Route (contracted G shore anchor) a b es ks) (inside : none ∉ ks) :
    ∃ u v is, crush shore anchor u = a ∧ crush shore anchor v = b ∧
      Route G u v es is ∧ is.map some = ks ∧ ∀ x ∈ is, x ∈ shore := by
  induction r with
  | forward e => exact ⟨_,_,0,rfl,rfl,.forward e,by simp,by simp⟩
  | backward e => exact ⟨_,_,0,rfl,rfl,.backward e,by simp,by simp⟩
  | @join a b c d es fs ks js first second same allowed ih₁ ih₂ =>
    have hn : none ∉ ks ∧ none ≠ b.1 ∧ none ∉ js := by
      simpa only [Multiset.mem_add, Multiset.mem_singleton, not_or, and_assoc] using inside
    obtain ⟨u,v,is,hu,hv,r₁,ei,si⟩ := ih₁ hn.1
    obtain ⟨w,z,ts,hw,hz,r₂,et,st⟩ := ih₂ hn.2.2
    obtain ⟨eq,ne,id,sh⟩ := shore_join shore anchor v w (hv ▸ hn.2.1.symm)
      (by simpa only [hv, hw] using same) (by simpa only [hv, hw] using allowed)
    refine ⟨u,z,is+{v.1}+ts,hu,hz,.join r₁ r₂ eq ne,?_,?_⟩
    · simp only [Multiset.map_add, Multiset.map_singleton, ei, et, id, hv]
    · intro x hx
      rcases Multiset.mem_add.mp hx with first | last
      · rcases Multiset.mem_add.mp first with earlier | atJoin
        · exact si x earlier
        · exact (Multiset.mem_singleton.mp atJoin) ▸ sh
      · exact st x last

/-- Through the contracted label a compatible circuit joins a boundary
edge of the anchor part to a boundary edge outside that part. It yields an
original simple path with all its internal vertices in the shore. -/
theorem cut_path (G : System V P E) (shore : Set V) (anchor : Port V P)
    (c : Circuit (contracted G shore anchor)) (hits : none ∈ c.start.1 ::ₘ c.interior) :
    ∃ v is, v ≠ anchor ∧ v.1 ∉ shore ∧
      Route G anchor v c.edges is ∧ is.Nodup ∧ ∀ x ∈ is, x ∈ shore := by
  classical
  obtain ⟨d, start, edges, _⟩ := c.root_at none hits
  have finish : d.finish.1 = none := d.closed.trans start
  have hs := d.simple
  rw [Multiset.nodup_cons, start] at hs
  obtain ⟨u,v,is,hu,hv,r,id,sh⟩ := open_lift G shore anchor d.walk hs.1
  have nodup : is.Nodup := by
    exact (Multiset.nodup_map_iff_of_injective (Option.some_injective V)).mp (id ▸ hs.2)
  have ou : u.1 ∉ shore := by
    intro hi
    have key := (congrArg Prod.fst hu).trans start
    simp [crush, hi] at key
  have ov : v.1 ∉ shore := by
    intro hi
    have key := (congrArg Prod.fst hv).trans finish
    simp [crush, hi] at key
  have diff := d.allowed
  rw [← hu, ← hv] at diff
  rw [edges] at r
  by_cases eq : u = anchor
  · subst u
    have ne : v ≠ anchor := fun h => diff (h ▸ rfl)
    exact ⟨v,is,ne,ov,r,nodup,sh⟩
  · have ev : v = anchor := by
      by_contra ne
      simp [crush, ou, ov, ne, eq] at diff
    subst v
    exact ⟨u,is,eq,ou,r.reverse,nodup,sh⟩

private theorem avoiding_lift (G : System V P E) (shore : Set V) (anchor : Port V P)
    (c : Circuit (contracted G shore anchor)) (avoids : none ∉ c.start.1 ::ₘ c.interior) :
    ∃ d : Circuit G, d.edges = c.edges ∧ d.start.1 ∈ shore ∧ d.finish.1 ∈ shore ∧
      ∀ x ∈ d.interior, x ∈ shore := by
  classical
  have hn := not_or.mp (fun h => avoids (Multiset.mem_cons.mpr h))
  obtain ⟨u,v,is,hu,hv,walk,id,inside⟩ := open_lift G shore anchor c.walk hn.2
  have last : (crush shore anchor v).1 ≠ none := by rw [hv, c.closed]; exact fun h => hn.1 h.symm
  obtain ⟨closed,allowed,endV,endsIn⟩ := shore_join shore anchor v u last
    (by simpa only [hv, hu] using c.closed) (by simpa only [hv, hu] using c.allowed)
  have whole : (u.1 ::ₘ is).map some = c.start.1 ::ₘ c.interior := by
    simp only [Multiset.map_cons, id, ← closed, endV, hv, c.closed]
  exact ⟨{ start := u, finish := v, edges := c.edges, interior := is, walk := walk
           closed := closed, allowed := allowed
           simple := (Multiset.nodup_map_iff_of_injective (Option.some_injective V)).mp
             (whole ▸ c.simple), distinctEdges := c.distinctEdges },
    rfl, closed ▸ endsIn, endsIn, inside⟩

/-- The original incidences of a path which becomes an actual outer edge.
Paths returning to the anchor label are closed separately. -/
structure CrossingPath (G : System V P E) (shore : Set V) (anchor : Port V P) where
  target : Port V P
  different : target.1 ≠ anchor.1
  outside : target.1 ∉ shore
  edges : Multiset E
  interior : Multiset V
  walk : Route G anchor target edges interior
  simple : interior.Nodup
  inside : ∀ x ∈ interior, x ∈ shore

/-- A retained circuit lies in the shore or comes from a path which
returns at the anchor label through a different forbidden part. -/
def Retained (shore : Set V) (anchor : Port V P) (c : Circuit G) : Prop :=
  (∀ x ∈ c.interior, x ∈ shore) ∧ ((c.start.1 ∈ shore ∧ c.finish.1 ∈ shore) ∨
    (c.start = anchor ∧ c.finish.1 = anchor.1 ∧ c.finish ≠ anchor))

theorem prepare_with_ports (G : System V P E) (shore : Set V) (anchor : Port V P)
    (outside : anchor.1 ∉ shore) (inner : List (Circuit (contracted G shore anchor))) :
    ∃ (kept : List (Circuit G)) (paths : List (CrossingPath G shore anchor)),
      (∀ c ∈ kept, Retained shore anchor c) ∧
      (kept.map Circuit.edges).sum + (paths.map CrossingPath.edges).sum =
        (inner.map Circuit.edges).sum := by
  classical
  induction inner with
  | nil => exact ⟨[],[],by simp,by simp⟩
  | cons c cs ih =>
    obtain ⟨kept, paths, safe, eq⟩ := ih
    have consSafe (d : Circuit G) (hd : Retained shore anchor d) :
        ∀ c ∈ d :: kept, Retained shore anchor c := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | later
      · exact hd
      · exact safe _ later
    have keep (d : Circuit G) (e : d.edges = c.edges) :
        (Circuit.edges d + (kept.map Circuit.edges).sum) + (paths.map CrossingPath.edges).sum =
          c.edges + (cs.map Circuit.edges).sum := by rw [add_assoc, eq, e]
    by_cases visits : none ∈ c.start.1 ::ₘ c.interior
    · obtain ⟨t,is,ne,ot,r,simple,inside⟩ := cut_path G shore anchor c visits
      by_cases closes : t.1 = anchor.1
      · have part : t.2 ≠ anchor.2 := fun same => ne (Prod.ext closes same)
        have no : anchor.1 ∉ is := fun h => outside (inside _ h)
        let d : Circuit G := ⟨anchor,t,c.edges,is,r,closes,part,
          Multiset.nodup_cons.mpr ⟨no,simple⟩,c.distinctEdges⟩
        exact ⟨d :: kept, paths, consSafe d ⟨inside, Or.inr ⟨rfl,closes,ne⟩⟩, keep d rfl⟩
      · let path : CrossingPath G shore anchor := ⟨t,closes,ot,c.edges,is,r,simple,inside⟩
        refine ⟨kept,path :: paths,safe,?_⟩
        change _ + (c.edges + _) = c.edges + _
        rw [add_left_comm]
        exact congrArg (c.edges + ·) eq
    · obtain ⟨d,edge,u,v,ints⟩ := avoiding_lift G shore anchor c visits
      exact ⟨d :: kept,paths,consSafe d ⟨ints,Or.inl ⟨u,v⟩⟩, keep d edge⟩

/-- Split the entire inner decomposition into original circuits and actual
boundary-to-boundary paths, with no loss of edge identities. -/
theorem prepare_inner (G : System V P E) (shore : Set V) (anchor : Port V P)
    (outside : anchor.1 ∉ shore) (inner : List (Circuit (contracted G shore anchor))) :
    ∃ (kept : List (Circuit G)) (paths : List (CrossingPath G shore anchor)),
      (kept.map Circuit.edges).sum + (paths.map CrossingPath.edges).sum =
        (inner.map Circuit.edges).sum := by
  obtain ⟨kept,paths,_,cover⟩ := prepare_with_ports G shore anchor outside inner
  exact ⟨kept,paths,cover⟩

abbrev OutsideEdge (G : System V P E) (shore : Set V) :=
  {e : E // (G.left e).1 ∉ shore ∧ (G.right e).1 ∉ shore}

abbrev OuterEdge (G : System V P E) (shore : Set V) (anchor : Port V P) :=
  OutsideEdge G shore ⊕ CrossingPath G shore anchor

def outerSystem (G : System V P E) (shore : Set V) (anchor : Port V P) :
    System V P (OuterEdge G shore anchor) where
  left := Sum.elim (fun e => G.left e.val) (fun _ => anchor)
  right := Sum.elim (fun e => G.right e.val) CrossingPath.target

def expandEdge (G : System V P E) (shore : Set V) (anchor : Port V P)
    (e : OuterEdge G shore anchor) : Replacement (outerSystem G shore anchor) G e := by
  cases e with
  | inl a => exact ⟨{a.val},0,.forward a.val,by simp⟩
  | inr p => exact ⟨p.edges,p.interior,p.walk,p.simple⟩

private theorem route_vertices {G : System V P E} (ok : V → Prop)
    (ends : ∀ e, ok (G.left e).1 ∧ ok (G.right e).1)
    {a b : Port V P} {es : Multiset E} {vs : Multiset V} (walk : Route G a b es vs) :
    ok a.1 ∧ ok b.1 ∧ ∀ x ∈ vs, ok x := by
  induction walk with
  | forward e => exact ⟨(ends e).1,(ends e).2,by simp⟩
  | backward e => exact ⟨(ends e).2,(ends e).1,by simp⟩
  | join _ _ _ _ h₁ h₂ =>
    refine ⟨h₁.1,h₂.2.1,?_⟩
    intro x hx
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
    rcases hx with (left | rfl) | right
    · exact h₁.2.2 _ left
    · exact h₁.2.1
    · exact h₂.2.2 _ right

/-- The compressed graph has one original outside edge per base entry
and one new edge per path extracted from an inner circuit. -/
def outerInventory (G : System V P E) (shore : Set V) (anchor : Port V P)
    (base : List (OutsideEdge G shore)) (paths : List (CrossingPath G shore anchor)) :
    Multiset (OuterEdge G shore anchor) :=
  ((base.map Sum.inl ++ paths.map Sum.inr : List (OuterEdge G shore anchor)) : Multiset _)

private theorem expand_inventory (G : System V P E) (shore : Set V) (anchor : Port V P)
    (base : List (OutsideEdge G shore)) (paths : List (CrossingPath G shore anchor)) :
    (outerInventory G shore anchor base paths).bind (fun e => (expandEdge G shore anchor e).edges) =
      (↑(base.map Subtype.val) : Multiset E) + (paths.map CrossingPath.edges).sum := by
  induction base with
  | nil =>
    induction paths with
    | nil => simp [outerInventory]
    | cons p ps ih =>
      change ((Sum.inr p) ::ₘ (outerInventory G shore anchor [] ps)).bind _ = 0 + (p.edges + _)
      rw [Multiset.cons_bind, ih]
      change p.edges + (0 + _) = 0 + (p.edges + _)
      simp
      rfl
  | cons a as ih =>
    change ((Sum.inl a) ::ₘ (outerInventory G shore anchor as paths)).bind _ =
      (a.val ::ₘ (↑(as.map Subtype.val) : Multiset E)) + _
    rw [Multiset.cons_bind, ih, Multiset.cons_add]
    exact Multiset.singleton_add _ _

private theorem bind_circuits (G : System V P E) {B : Type*} (f : E → Multiset B)
    (cs : List (Circuit G)) :
    (cs.map (fun c => c.edges.bind f)).sum = ((cs.map Circuit.edges).sum).bind f := by
  induction cs with
  | nil => simp
  | cons a cs ih => simp [Multiset.add_bind,ih]

/-- Starting with a decomposition of the contraction, produce the actual
smaller outer multigraph. Any compatible decomposition of that graph
lifts to a decomposition of the full original edge inventory. -/
theorem gluing_with_ports (G : System V P E) (shore : Set V) (anchor : Port V P)
    (outside : anchor.1 ∉ shore) (base : List (OutsideEdge G shore))
    (inner : List (Circuit (contracted G shore anchor)))
    (unique : ((↑(base.map Subtype.val) : Multiset E) + (inner.map Circuit.edges).sum).Nodup) :
    ∃ (kept : List (Circuit G)) (paths : List (CrossingPath G shore anchor)),
      (∀ c ∈ kept, Retained shore anchor c) ∧
      (kept.map Circuit.edges).sum + (paths.map CrossingPath.edges).sum =
        (inner.map Circuit.edges).sum ∧
      ∀ outer : List (Circuit (outerSystem G shore anchor)),
        (outer.map Circuit.edges).sum = outerInventory G shore anchor base paths →
        ∃ original : List (Circuit G), (original.map Circuit.edges).sum =
          (↑(base.map Subtype.val) : Multiset E) + (inner.map Circuit.edges).sum := by
  classical
  obtain ⟨kept,paths,safe,partition⟩ := prepare_with_ports G shore anchor outside inner
  refine ⟨kept,paths,safe,partition,?_⟩
  intro outer covers
  apply glue_decomposition (expandEdge G shore anchor) anchor shore _ _ outer kept _ _ unique
  · rw [bind_circuits, covers, expand_inventory, ← partition]
    ac_rfl
  · rintro (e | p)
    · simp [expandEdge]
    · exact fun _ => Or.inl rfl
  · rintro (e | p) x
    · simp [expandEdge]
    · exact p.inside x
  · intro c _ x hx
    have ends (e : OuterEdge G shore anchor) :
        (outerSystem G shore anchor |>.left e).1 ∉ shore ∧
          (outerSystem G shore anchor |>.right e).1 ∉ shore := by
      cases e with
      | inl e => exact e.property
      | inr p => exact ⟨outside,p.outside⟩
    have vs := route_vertices (fun x => x ∉ shore) ends c.walk
    rcases Multiset.mem_cons.mp hx with eq | h
    · exact eq ▸ vs.1
    · exact vs.2.2 _ h

theorem tight_cut_gluing (G : System V P E) (shore : Set V) (anchor : Port V P)
    (outside : anchor.1 ∉ shore) (base : List (OutsideEdge G shore))
    (inner : List (Circuit (contracted G shore anchor)))
    (unique : ((↑(base.map Subtype.val) : Multiset E) + (inner.map Circuit.edges).sum).Nodup) :
    ∃ (kept : List (Circuit G)) (paths : List (CrossingPath G shore anchor)),
      (kept.map Circuit.edges).sum + (paths.map CrossingPath.edges).sum =
        (inner.map Circuit.edges).sum ∧
      ∀ outer : List (Circuit (outerSystem G shore anchor)),
        (outer.map Circuit.edges).sum = outerInventory G shore anchor base paths →
        ∃ original : List (Circuit G), (original.map Circuit.edges).sum =
          (↑(base.map Subtype.val) : Multiset E) + (inner.map Circuit.edges).sum := by
  obtain ⟨kept, paths, _, cover, glue⟩ := gluing_with_ports G shore anchor outside base inner unique
  exact ⟨kept,paths,cover,glue⟩

/-- Contribution of an edge to the size of a cut minus twice the number
of its edges in the tested forbidden part. -/
def score (left right marked : Bool) : ℤ :=
  if left = right then 0 else if marked then -1 else 1

def slack (G : System V P E) (es : Multiset E) (side : V → Bool) (mark : E → Bool) : ℤ :=
  (es.map (fun e => score (side (G.left e).1) (side (G.right e).1) (mark e))).sum

noncomputable def portMark (G : System V P E) (p : Port V P) (e : E) : Bool := by
  classical exact decide (G.left e = p) || decide (G.right e = p)

def Admissible (G : System V P E) (es : Multiset E) : Prop :=
  ∀ side p, 0 ≤ slack G es side (portMark G p)

noncomputable def atLabel (v x : V) : Bool := by classical exact decide (x = v)

noncomputable def complementMark (G : System V P E) (p : Port V P) (e : E) : Bool := by
  classical exact (atLabel p.1 (G.left e).1 && !decide (G.left e = p)) ||
    (atLabel p.1 (G.right e).1 && !decide (G.right e = p))

private theorem toggle_table : ∀ s t a b f g : Bool,
    (a = true → b = false) → (f = true → a = true) → (g = true → b = true) →
    score s t ((a && !f) || (b && !g)) + score a b (f || g) =
      score (s ^^ a) (t ^^ b) (f || g) := by decide

/-- Toggling the tested label gives an exact cut-slack identity for its
complementary part, on an arbitrary loopless multigraph. -/
theorem complement_slack (G : System V P E) (es : Multiset E) (s : V → Bool) (p : Port V P)
    (loopless : ∀ e ∈ es, (G.left e).1 ≠ (G.right e).1) :
    slack G es s (complementMark G p) + slack G es (atLabel p.1) (portMark G p) =
      slack G es (fun v => s v ^^ atLabel p.1 v) (portMark G p) := by
  classical
  induction es using Multiset.induction_on with
  | empty => simp [slack]
  | cons e es ih =>
    have rest := ih (fun x hx => loopless x (Multiset.mem_cons_of_mem hx))
    have ne := loopless e (Multiset.mem_cons_self _ _)
    have term := toggle_table (s (G.left e).1) (s (G.right e).1) (atLabel p.1 (G.left e).1)
      (atLabel p.1 (G.right e).1) (decide (G.left e = p)) (decide (G.right e = p))
      (by simp only [atLabel, decide_eq_true_eq, decide_eq_false_iff_not]; grind)
      (by simp only [atLabel, decide_eq_true_eq]; exact congrArg Prod.fst)
      (by simp only [atLabel, decide_eq_true_eq]; exact congrArg Prod.fst)
    simp only [slack, Multiset.map_cons, Multiset.sum_cons] at rest ⊢
    change score _ _ ((atLabel _ _ && !decide (_ = _)) || _) + _ +
      (score _ _ (decide (_ = _) || _) + _) = score _ _ (decide (_ = _) || _) + _
    omega

/-- A tight singleton part can be complemented without losing the cut
inequalities. -/
theorem complement_admissible (G : System V P E) (es : Multiset E) (p : Port V P)
    (loopless : ∀ e ∈ es, (G.left e).1 ≠ (G.right e).1)
    (tight : slack G es (atLabel p.1) (portMark G p) = 0)
    (adm : ∀ t, 0 ≤ slack G es t (portMark G p)) (s : V → Bool) :
    0 ≤ slack G es s (complementMark G p) := by
  have eq := complement_slack G es s p loopless
  rw [tight, add_zero] at eq
  exact eq ▸ adm _

noncomputable def pullSide (shore : Set V) (s : Option V → Bool) (v : V) : Bool := by
  classical exact if v ∈ shore then s (some v) else s none

private theorem pull_port (shore : Set V) (a u : Port V P) (s : Option V → Bool) :
    s (crush shore a u).1 = pullSide shore s u.1 := by
  classical
  by_cases h : u.1 ∈ shore <;> simp [crush,pullSide,h]

/-- All outside edges disappear when both their ends are sent to the
contracted label. Every other edge keeps its exact cut contribution. -/
theorem crush_slack (G : System V P E) (shore : Set V) (a : Port V P)
    (base inner : Multiset E) (out : ∀ e ∈ base, (G.left e).1 ∉ shore ∧ (G.right e).1 ∉ shore)
    (s : Option V → Bool) (mark : E → Bool) :
    slack (contracted G shore a) inner s mark = slack G (base + inner) (pullSide shore s) mark := by
  classical
  have zero : slack G base (pullSide shore s) mark = 0 := by
    induction base using Multiset.induction_on with
    | empty => simp [slack]
    | cons e es ih =>
      have ⟨hl,hr⟩ := out e (Multiset.mem_cons_self _ _)
      have rest := ih (fun x hx => out x (Multiset.mem_cons_of_mem hx))
      simpa only [slack, Multiset.map_cons, Multiset.sum_cons, pullSide, ite_eq_right hl,
        ite_eq_right hr, score, ite_true, zero_add] using rest
  have add : slack G (base + inner) (pullSide shore s) mark =
      slack G base (pullSide shore s) mark + slack G inner (pullSide shore s) mark := by
    simp [slack]
  rw [add, zero, zero_add]
  simp only [slack, contracted, pull_port]

private theorem score_mono : ∀ s t a b : Bool, (b = true → a = true) →
    score s t a ≤ score s t b := by decide

private theorem slack_mono (G : System V P E) (es : Multiset E) (s : V → Bool)
    (a b : E → Bool) (le : ∀ e, b e = true → a e = true) :
    slack G es s a ≤ slack G es s b := by
  induction es using Multiset.induction_on with
  | empty => simp [slack]
  | cons e es ih =>
    have h := score_mono (s (G.left e).1) (s (G.right e).1) (a e) (b e) (le e)
    simp only [slack, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    exact add_le_add h ih

/-- Admissibility passes to the actual inner contraction. Tightness is
tested on the original cut, represented by the pullback of the singleton
side of the new label. All inequalities for the complementary part at
that label follow from the toggle identity. -/
theorem contracted_admissible (G : System V P E) (shore : Set V) (anchor : Port V P)
    (outside : anchor.1 ∉ shore) (base inner : Multiset E)
    (baseEnds : ∀ e ∈ base, (G.left e).1 ∉ shore ∧ (G.right e).1 ∉ shore)
    (meets : ∀ e ∈ inner, (G.left e).1 ∈ shore ∨ (G.right e).1 ∈ shore)
    (loopless : ∀ e ∈ inner, (G.left e).1 ≠ (G.right e).1)
    (original : Admissible G (base + inner))
    (tight : slack G (base + inner) (pullSide shore (atLabel none)) (portMark G anchor) = 0) :
    Admissible (contracted G shore anchor) inner := by
  classical
  let K := contracted G shore anchor
  let A : Port (Option V) (P ⊕ Bool) := (none, Sum.inr true)
  let B : Port (Option V) (P ⊕ Bool) := (none, Sum.inr false)
  have inherited (s : Option V → Bool) (q : Port (Option V) (P ⊕ Bool)) (p : Port V P)
      (bound : ∀ u, crush shore anchor u = q → u = p) : 0 ≤ slack K inner s (portMark K q) := by
    rw [crush_slack G shore anchor base inner baseEnds]
    apply (original (pullSide shore s) p).trans
    apply slack_mono
    intro e
    simp only [portMark, Bool.or_eq_true, decide_eq_true_eq]
    exact fun h => h.elim (fun e => Or.inl (bound _ e)) (fun e => Or.inr (bound _ e))
  have flagA (u : Port V P) : crush shore anchor u = A ↔ u = anchor := by
    by_cases hi : u.1 ∈ shore
    · have ne : u ≠ anchor := fun e => outside (e ▸ hi)
      simp [crush, hi, A, ne]
    · simp [crush, hi, A]
  have aOld : portMark K A = portMark G anchor := by
    funext e
    simp only [K, contracted, portMark, flagA]
  have aTight : slack K inner (atLabel A.1) (portMark K A) = 0 := by
    rw [aOld, crush_slack G shore anchor base inner baseEnds]
    exact tight
  have kLoop (e : E) (he : e ∈ inner) : (K.left e).1 ≠ (K.right e).1 := by
    have ne := loopless e he
    have hi := meets e he
    change (crush shore anchor (G.left e)).1 ≠ (crush shore anchor (G.right e)).1
    by_cases hl : (G.left e).1 ∈ shore
    · by_cases hr : (G.right e).1 ∈ shore
      · simpa [crush,hl,hr] using ne
      · simp [crush,hl,hr]
    · have hr := hi.resolve_left hl
      simp [crush,hl,hr]
  have comp : complementMark K A = portMark K B := by
    funext e
    by_cases hl : (G.left e).1 ∈ shore <;> by_cases hr : (G.right e).1 ∈ shore <;>
      by_cases la : G.left e = anchor <;> by_cases ra : G.right e = anchor <;>
      simp [complementMark,portMark,K,contracted,atLabel,crush,A,B,hl,hr,la,ra,outside]
  intro s q
  rcases q with ⟨z,k⟩
  cases z with
  | none =>
    cases k with
    | inl k =>
      apply inherited s _ anchor
      intro u
      by_cases hi : u.1 ∈ shore <;> simp [crush,hi]
    | inr bit =>
      cases bit with
      | false =>
        change 0 ≤ slack K inner s (portMark K B)
        rw [← comp]
        exact complement_admissible K inner A kLoop aTight
          (fun t => inherited t A anchor fun u => (flagA u).mp) s
      | true => exact inherited s A anchor (fun u => (flagA u).mp)
  | some x =>
    cases k with
    | inl k =>
      apply inherited s _ (x,k)
      intro u
      by_cases hi : u.1 ∈ shore <;> simp [crush,hi,Prod.ext_iff]
    | inr b =>
      apply inherited s _ anchor
      intro u
      by_cases hi : u.1 ∈ shore <;> simp [crush,hi]

/-- For the tested anchor part put the whole shore on the side opposite
the anchor. For all other parts put it on the anchor side. -/
noncomputable def fill (shore : Set V) (s : V → Bool) (q : Bool) (x : V) : Bool := by
  classical exact if x ∈ shore then q else s x

noncomputable def samePort (a b : Port V P) : Bool := by classical exact decide (a = b)

noncomputable def endCost (shore : Set V) (s : V → Bool) (q : Bool)
    (p u : Port V P) : ℤ := by
  classical exact if u.1 ∈ shore then 0 else score (s u.1) q (samePort u p)

private theorem score_symm : ∀ s t a, score s t a = score t s a := by decide

private theorem slack_add (G : System V P E) (a b : Multiset E) (s : V → Bool) (m : E → Bool) :
    slack G (a + b) s m = slack G a s m + slack G b s m := by simp [slack]

private theorem slack_cons (G : System V P E) (e : E) (es : Multiset E) (s : V → Bool)
    (m : E → Bool) : slack G (e ::ₘ es) s m =
      score (s (G.left e).1) (s (G.right e).1) (m e) + slack G es s m := by simp [slack]

private theorem endpoint_score (shore : Set V) (s : V → Bool) (q : Bool) (p a b : Port V P)
    (outside : p.1 ∉ shore) (touches : a.1 ∈ shore ∨ b.1 ∈ shore) :
    score (fill shore s q a.1) (fill shore s q b.1) (portMark (⟨fun _ : Unit => a,fun _ => b⟩)
      p ()) = endCost shore s q p a + endCost shore s q p b := by
  classical
  by_cases ha : a.1 ∈ shore
  · have na : a ≠ p := fun eq => outside (eq ▸ ha)
    by_cases hb : b.1 ∈ shore
    · simp [fill,endCost,ha,hb,score]
    · simpa [fill,endCost,portMark,samePort,ha,hb,na] using score_symm q (s b.1) (decide (b = p))
  · have hb := touches.resolve_left ha
    have nb : b ≠ p := fun eq => outside (eq ▸ hb)
    simp [fill,endCost,portMark,samePort,ha,hb,nb]

/-- If every edge meets the shore and every internal visit is in it, a path's
entire cut slack is the sum of the two exterior endpoint charges. -/
theorem path_slack (G : System V P E) (shore : Set V) (s : V → Bool) (q : Bool)
    (p : Port V P) (outside : p.1 ∉ shore) {a b : Port V P} {es : Multiset E} {vs : Multiset V}
    (r : Route G a b es vs) (inside : ∀ x ∈ vs, x ∈ shore)
    (touches : ∀ e ∈ es, (G.left e).1 ∈ shore ∨ (G.right e).1 ∈ shore) :
    slack G es (fill shore s q) (portMark G p) = endCost shore s q p a + endCost shore s q p b := by
  classical
  induction r with
  | forward e =>
    simpa only [slack,Multiset.map_singleton,Multiset.sum_singleton,portMark] using
      endpoint_score shore s q p (G.left e) (G.right e) outside (touches _ (by simp))
  | backward e =>
    rw [add_comm]
    simpa only [slack,Multiset.map_singleton,Multiset.sum_singleton,portMark] using
      endpoint_score shore s q p (G.left e) (G.right e) outside (touches _ (by simp))
  | @join a b c d es fs ks js l r same _ ih₁ ih₂ =>
    have joint : b.1 ∈ shore := inside _ (by simp)
    have joint' : c.1 ∈ shore := same ▸ joint
    rw [slack_add, ih₁ (fun x hx => inside x (by simp [hx])) (fun e he => touches e (by simp [he])),
      ih₂ (fun x hx => inside x (by simp [hx])) (fun e he => touches e (by simp [he]))]
    simp only [endCost,ite_eq_left joint,ite_eq_left joint',zero_add,add_zero]

private theorem outside_score_table : ∀ t a b : Bool, (a = true → b = false) →
    score true (!a) a + score t (!a) b = score true t (a || b) := by decide

private theorem boundary_cost (shore : Set V) (s : V → Bool)
    (p anchor t : Port V P)
    (side : s anchor.1 = true) (oa : anchor.1 ∉ shore) (ot : t.1 ∉ shore) (ne : t ≠ anchor) :
    endCost shore s (!(samePort anchor p)) p anchor + endCost shore s (!(samePort anchor p)) p t =
      score (s anchor.1) (s t.1) (samePort anchor p || samePort t p) := by
  classical
  simp only [endCost,ite_eq_right oa,ite_eq_right ot,side]
  apply outside_score_table
  simp only [samePort,decide_eq_true_eq,decide_eq_false_iff_not]
  exact fun h => h ▸ ne

private theorem slack_sum {A : Type*} (G : System V P E) (f : A → Multiset E)
    (xs : List A) (s : V → Bool) (m : E → Bool) :
    slack G (xs.map f).sum s m = (xs.map (fun x => slack G (f x) s m)).sum := by
  induction xs with
  | nil => simp [slack]
  | cons a xs ih => simp only [List.map_cons,List.sum_cons,slack_add,ih]

private theorem slack_base (G : System V P E) (shore : Set V) (anchor p : Port V P)
    (base : List (OutsideEdge G shore)) (s : V → Bool) (q : Bool) :
    slack (outerSystem G shore anchor) ((base.map Sum.inl : List (OuterEdge G shore anchor)) : Multiset _)
      s (portMark (outerSystem G shore anchor) p) =
    slack G (↑(base.map Subtype.val)) (fill shore s q) (portMark G p) := by
  induction base with
  | nil => simp [slack]
  | cons a base ih =>
    change slack (outerSystem G shore anchor)
      ((Sum.inl a : OuterEdge G shore anchor) ::ₘ ↑(base.map Sum.inl : List (OuterEdge G shore anchor)))
      s (portMark (outerSystem G shore anchor) p) =
      slack G (a.val ::ₘ (↑(base.map Subtype.val) : Multiset E)) (fill shore s q) (portMark G p)
    rw [slack_cons,slack_cons,ih]
    apply congrArg (· + _)
    rw [show fill shore s q (G.left a.val).1 = s (G.left a.val).1 by simp [fill,a.property.1],
      show fill shore s q (G.right a.val).1 = s (G.right a.val).1 by simp [fill,a.property.2]]
    by_cases la : G.left a.val = p <;> by_cases ra : G.right a.val = p <;>
      simp [outerSystem,portMark,la,ra]

private theorem slack_paths (G : System V P E) (shore : Set V)
    (anchor p : Port V P)
    (oa : anchor.1 ∉ shore) (op : p.1 ∉ shore) (s : V → Bool) (side : s anchor.1 = true)
    (paths : List (CrossingPath G shore anchor))
    (meets : ∀ path ∈ paths, ∀ e ∈ path.edges, (G.left e).1 ∈ shore ∨ (G.right e).1 ∈ shore) :
    slack (outerSystem G shore anchor) ((paths.map Sum.inr : List (OuterEdge G shore anchor)) : Multiset _)
      s (portMark (outerSystem G shore anchor) p) =
    slack G (paths.map CrossingPath.edges).sum (fill shore s (!(samePort anchor p))) (portMark G p) := by
  classical
  induction paths with
  | nil => simp [slack]
  | cons a paths ih =>
    have rest := ih (fun u hu => meets u (List.mem_cons_of_mem a hu))
    have ne : a.target ≠ anchor := fun e => a.different (congrArg Prod.fst e)
    have charge := path_slack G shore s (!(samePort anchor p)) p op a.walk a.inside
      (meets a (by simp))
    rw [boundary_cost shore s p anchor a.target side oa a.outside ne] at charge
    change slack (outerSystem G shore anchor)
      ((Sum.inr a : OuterEdge G shore anchor) ::ₘ ↑(paths.map Sum.inr : List (OuterEdge G shore anchor)))
      s (portMark (outerSystem G shore anchor) p) =
      slack G (a.edges + (paths.map CrossingPath.edges).sum) (fill shore s (!(samePort anchor p))) (portMark G p)
    rw [slack_add, charge, ← rest]
    rw [slack_cons]
    apply congrArg (· + _)
    by_cases la : anchor = p <;> by_cases ra : a.target = p <;>
      simp [outerSystem,portMark,samePort,la,ra]

/-- The exact comparison of outer slack to original slack. The tested
anchor port uses the cut omitting the shore; all other outside ports use
the cut containing the shore. Kept circuits contribute zero. -/
theorem outer_slack (G : System V P E) (shore : Set V)
    (anchor p : Port V P) (oa : anchor.1 ∉ shore) (op : p.1 ∉ shore)
    (s : V → Bool) (side : s anchor.1 = true) (base : List (OutsideEdge G shore))
    (kept : List (Circuit G)) (paths : List (CrossingPath G shore anchor))
    (retained : ∀ c ∈ kept, Retained shore anchor c)
    (meets : ∀ e ∈ (kept.map Circuit.edges).sum + (paths.map CrossingPath.edges).sum,
      (G.left e).1 ∈ shore ∨ (G.right e).1 ∈ shore) :
    slack (outerSystem G shore anchor) (outerInventory G shore anchor base paths) s
      (portMark (outerSystem G shore anchor) p) =
    slack G ((↑(base.map Subtype.val) : Multiset E) +
      ((kept.map Circuit.edges).sum + (paths.map CrossingPath.edges).sum))
      (fill shore s (!(samePort anchor p))) (portMark G p) := by
  classical
  let q := !(samePort anchor p)
  have zero (c : Circuit G) (hc : c ∈ kept) : slack G c.edges (fill shore s q) (portMark G p) = 0 := by
    have good := retained c hc
    have charge := path_slack G shore s q p op c.walk good.1 (fun e he =>
      meets e (Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le (entry_le_sum _ _ c hc) he))))
    rw [charge]
    rcases good.2 with ⟨u,v⟩ | ⟨firstPort,lastLabel,ne⟩
    · simp [endCost,u,v]
    · have ot : c.finish.1 ∉ shore := lastLabel ▸ oa
      rw [firstPort]
      rw [boundary_cost shore s p anchor c.finish side oa ot ne]
      simp [score,lastLabel]
  have allzero : slack G (kept.map Circuit.edges).sum (fill shore s q) (portMark G p) = 0 := by
    rw [slack_sum]
    have ez : kept.map (fun c => slack G c.edges (fill shore s q) (portMark G p)) =
        kept.map (fun _ => (0 : ℤ)) := List.map_congr_left zero
    simp [ez]
  have pathMeets (a : CrossingPath G shore anchor) (ha : a ∈ paths) (e : E) (he : e ∈ a.edges) :=
    meets e (Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_le (entry_le_sum _ _ a ha) he)))
  unfold outerInventory
  rw [← Multiset.coe_add]
  rw [slack_add,slack_add,slack_add,allzero,zero_add,slack_base G shore anchor p base s q,
    slack_paths G shore anchor p oa op s side paths pathMeets]

private theorem flip_score : ∀ a b c, score (!a) (!b) c = score a b c := by decide

private theorem slack_flip (G : System V P E) (es : Multiset E) (s : V → Bool) (mark : E → Bool) :
    slack G es (fun x => !s x) mark = slack G es s mark := by simp only [slack,flip_score]

private theorem slack_unmarked (G : System V P E) (es : Multiset E) (s : V → Bool) (p : Port V P)
    (absent : ∀ e, G.left e ≠ p ∧ G.right e ≠ p) : 0 ≤ slack G es s (portMark G p) := by
  classical
  induction es using Multiset.induction_on with
  | empty => simp [slack]
  | cons e es ih =>
    have hb (s t : Bool) : 0 ≤ score s t false := by cases s <;> cases t <;> decide
    simpa only [slack,Multiset.map_cons,Multiset.sum_cons,portMark,
      decide_eq_false (absent e).1,decide_eq_false (absent e).2,Bool.false_or] using
      add_nonneg (hb (s (G.left e).1) (s (G.right e).1)) ih

/-- Given the inner decomposition, the outer graph constructed by the
tight-cut argument is admissible and its compatible circuit decompositions
lift to compatible circuit decompositions of the given edge inventory. -/
theorem tight_cut_reduction (G : System V P E) (shore : Set V) (anchor : Port V P)
    (outside : anchor.1 ∉ shore) (base : List (OutsideEdge G shore))
    (inner : List (Circuit (contracted G shore anchor)))
    (meets : ∀ e ∈ (inner.map Circuit.edges).sum, (G.left e).1 ∈ shore ∨ (G.right e).1 ∈ shore)
    (unique : ((↑(base.map Subtype.val) : Multiset E) + (inner.map Circuit.edges).sum).Nodup)
    (original : Admissible G ((↑(base.map Subtype.val) : Multiset E) + (inner.map Circuit.edges).sum)) :
    ∃ (kept : List (Circuit G)) (paths : List (CrossingPath G shore anchor)),
      (∀ c ∈ kept, Retained shore anchor c) ∧
      (kept.map Circuit.edges).sum + (paths.map CrossingPath.edges).sum = (inner.map Circuit.edges).sum ∧
      Admissible (outerSystem G shore anchor) (outerInventory G shore anchor base paths) ∧
      ∀ outer : List (Circuit (outerSystem G shore anchor)),
        (outer.map Circuit.edges).sum = outerInventory G shore anchor base paths →
        ∃ original : List (Circuit G), (original.map Circuit.edges).sum =
          (↑(base.map Subtype.val) : Multiset E) + (inner.map Circuit.edges).sum := by
  classical
  obtain ⟨kept,paths,safe,partition,glue⟩ := gluing_with_ports G shore anchor outside base inner unique
  refine ⟨kept,paths,safe,partition,?_,glue⟩
  intro s p
  by_cases op : p.1 ∈ shore
  · apply slack_unmarked
    have ne (v : Port V P) (out : v.1 ∉ shore) : v ≠ p := fun eq => out (eq ▸ op)
    rintro (e | x)
    · exact ⟨ne _ e.property.1,ne _ e.property.2⟩
    · exact ⟨ne _ outside,ne _ x.outside⟩
  · have normalized (u : V → Bool) (side : u anchor.1 = true) :
        0 ≤ slack (outerSystem G shore anchor) (outerInventory G shore anchor base paths) u
          (portMark (outerSystem G shore anchor) p) := by
      rw [outer_slack G shore anchor p outside op u side base kept paths safe (by
        rw [partition]; exact meets),partition]
      apply original
    cases hs : s anchor.1 with
    | true => exact normalized s hs
    | false =>
      have h := normalized (fun x => !s x) (by simp [hs])
      rw [slack_flip] at h
      exact h

/-- The Euler condition in cut form. On finite label sets it is equivalent
to even cardinality of each singleton cut. -/
def EvenCuts (G : System V P E) (es : Multiset E) : Prop :=
  ∀ s, Even (slack G es s (fun _ => false))

private theorem mark_adjust : ∀ s t b, Even (score s t b - score s t false) := by
  rintro (_ | _) (_ | _) (_ | _) <;> first | exact ⟨0,rfl⟩ | exact ⟨-1,rfl⟩

private theorem marked_even (G : System V P E) (es : Multiset E) (s : V → Bool) (mark : E → Bool) :
    Even (slack G es s mark) ↔ Even (slack G es s (fun _ => false)) := by
  have adjust : Even (slack G es s mark - slack G es s (fun _ => false)) := by
    induction es using Multiset.induction_on with
    | empty => exact ⟨0,by simp [slack]⟩
    | cons e es ih =>
      obtain ⟨u,hu⟩ := mark_adjust (s (G.left e).1) (s (G.right e).1) (mark e)
      obtain ⟨w,hw⟩ := ih
      refine ⟨u+w,?_⟩
      rw [slack_cons,slack_cons]
      omega
  obtain ⟨k,hk⟩ := adjust
  constructor <;> rintro ⟨j,hj⟩
  · exact ⟨j-k,by omega⟩
  · exact ⟨j+k,by omega⟩

private theorem xor_adjust : ∀ a b c d : Bool, Even
    (score (a ^^ c) (b ^^ d) false - score a b false - score c d false) := by
  rintro (_ | _) (_ | _) (_ | _) (_ | _) <;> first | exact ⟨0,rfl⟩ | exact ⟨-1,rfl⟩

private theorem even_xor (G : System V P E) (es : Multiset E) (s t : V → Bool)
    (hs : Even (slack G es s (fun _ => false))) (ht : Even (slack G es t (fun _ => false))) :
    Even (slack G es (fun x => s x ^^ t x) (fun _ => false)) := by
  have delta : Even (slack G es (fun x => s x ^^ t x) (fun _ => false) -
      slack G es s (fun _ => false) - slack G es t (fun _ => false)) := by
    clear hs ht
    induction es using Multiset.induction_on with
    | empty => exact ⟨0,by simp [slack]⟩
    | cons e es ih =>
      obtain ⟨u,hu⟩ := xor_adjust (s (G.left e).1) (s (G.right e).1)
        (t (G.left e).1) (t (G.right e).1)
      obtain ⟨w,hw⟩ := ih
      refine ⟨u+w,?_⟩
      rw [slack_cons,slack_cons,slack_cons]
      omega
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := ht
  obtain ⟨k,hk⟩ := delta
  exact ⟨i+j+k,by omega⟩

theorem even_cuts_iff_singletons [Fintype V] (G : System V P E) (es : Multiset E) :
    EvenCuts G es ↔ ∀ v, Even (slack G es (atLabel v) (fun _ => false)) := by
  classical
  refine ⟨fun all v => all _,?_⟩
  intro single s
  have all (T : Finset V) : Even (slack G es (fun x => decide (x ∈ T)) (fun _ => false)) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨0,by simp [slack,score]⟩
    | insert a T ha ih =>
      have side : (fun x => decide (x ∈ insert a T)) = (fun x => decide (x ∈ T) ^^ atLabel a x) := by
        funext x
        by_cases h : x = a
        · subst x; simp [atLabel,ha]
        · simp [atLabel,h]
      rw [side]
      exact even_xor G es _ _ ih (single a)
  convert all (Finset.univ.filter (fun x => s x = true)) using 1
  congr 2
  funext x
  cases h : s x <;> simp [h]

theorem contracted_even_cuts (G : System V P E) (shore : Set V) (a : Port V P)
    (base inner : Multiset E) (out : ∀ e ∈ base, (G.left e).1 ∉ shore ∧ (G.right e).1 ∉ shore)
    (even : EvenCuts G (base + inner)) : EvenCuts (contracted G shore a) inner := by
  intro s
  rw [crush_slack G shore a base inner out]
  exact even _

/-- Outer Euler parity holds for the same retained circuits and paths that
are used in the admissibility and lifting proofs. -/
theorem outer_even_cuts (G : System V P E) (shore : Set V) (anchor : Port V P)
    (outside : anchor.1 ∉ shore) (base : List (OutsideEdge G shore))
    (kept : List (Circuit G)) (paths : List (CrossingPath G shore anchor))
    (safe : ∀ c ∈ kept, Retained shore anchor c)
    (meets : ∀ e ∈ (kept.map Circuit.edges).sum + (paths.map CrossingPath.edges).sum,
      (G.left e).1 ∈ shore ∨ (G.right e).1 ∈ shore)
    (even : EvenCuts G ((↑(base.map Subtype.val) : Multiset E) +
      ((kept.map Circuit.edges).sum + (paths.map CrossingPath.edges).sum))) :
    EvenCuts (outerSystem G shore anchor) (outerInventory G shore anchor base paths) := by
  intro s
  have normalized (u : V → Bool) (side : u anchor.1 = true) :
      Even (slack (outerSystem G shore anchor) (outerInventory G shore anchor base paths) u
        (fun _ => false)) := by
    apply (marked_even _ _ _ (portMark (outerSystem G shore anchor) anchor)).mp
    rw [outer_slack G shore anchor anchor outside outside u side base kept paths safe meets]
    exact (marked_even _ _ _ _).mpr (even _)
  cases hs : s anchor.1 with
  | true => exact normalized s hs
  | false =>
    have h := normalized (fun x => !s x) (by simp [hs])
    rw [slack_flip] at h
    exact h

def HasDecomposition (G : System V P E) (es : Multiset E) : Prop :=
  ∃ cs : List (Circuit G), (cs.map Circuit.edges).sum = es

/-- The instance of the Fleischner--Frank planar decomposition theorem
needed here: all active labels lie in a set of size at most four. -/
def FourLabelDecomposition (G : System V P E) : Prop :=
  ∀ (es : Multiset E) (labels : Finset V), labels.card ≤ 4 →
    (∀ e ∈ es, (G.left e).1 ∈ labels ∧ (G.right e).1 ∈ labels) →
    (∀ e ∈ es, (G.left e).1 ≠ (G.right e).1) →
    EvenCuts G es → Admissible G es → HasDecomposition G es

/-- The tight-cut step of the five-label proof, conditional only on the
decomposition theorem for the two kinds of smaller graph. The original
edges are partitioned into outside edges and edges meeting the shore.
Both new graphs have at most four active labels. -/
theorem decompose_across_tight_cut [Fintype V] (G : System V P E) (S : Finset V)
    (order : Fintype.card V ≤ 5) (nonempty : S.Nonempty) (small : S.card ≤ 3)
    (anchor : Port V P) (outside : anchor.1 ∉ S) (base : List (OutsideEdge G (S : Set V)))
    (innerBag : Multiset E) (meets : ∀ e ∈ innerBag, (G.left e).1 ∈ S ∨ (G.right e).1 ∈ S)
    (loopless : ∀ e, (G.left e).1 ≠ (G.right e).1)
    (unique : ((↑(base.map Subtype.val) : Multiset E) + innerBag).Nodup)
    (even : EvenCuts G ((↑(base.map Subtype.val) : Multiset E) + innerBag))
    (adm : Admissible G ((↑(base.map Subtype.val) : Multiset E) + innerBag))
    (tight : slack G ((↑(base.map Subtype.val) : Multiset E) + innerBag)
      (pullSide (S : Set V) (atLabel none)) (portMark G anchor) = 0)
    (solveInner : FourLabelDecomposition (contracted G (S : Set V) anchor))
    (solveOuter : FourLabelDecomposition (outerSystem G (S : Set V) anchor)) :
    HasDecomposition G ((↑(base.map Subtype.val) : Multiset E) + innerBag) := by
  classical
  let shore := (S : Set V)
  let K := contracted G shore anchor
  let Z : Finset (Option V) := insert none (S.map ⟨some,Option.some_injective V⟩)
  have zn : none ∉ S.map ⟨some,Option.some_injective V⟩ := by simp
  have sizeZ : Z.card ≤ 4 := by
    simp only [Z,Finset.card_insert_of_notMem zn,Finset.card_map]
    omega
  have inZ (u : Port V P) : (crush shore anchor u).1 ∈ Z := by
    by_cases h : u.1 ∈ S <;> simp [crush,shore,Z,h]
  have outsideEdges (e : E) (he : e ∈ (↑(base.map Subtype.val) : Multiset E)) :
      (G.left e).1 ∉ shore ∧ (G.right e).1 ∉ shore := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (show e ∈ base.map Subtype.val from he)
    exact x.property
  have loopK (e : E) (he : e ∈ innerBag) : (K.left e).1 ≠ (K.right e).1 := by
    have ne := loopless e
    change (crush shore anchor (G.left e)).1 ≠ (crush shore anchor (G.right e)).1
    by_cases hl : (G.left e).1 ∈ S
    · by_cases hr : (G.right e).1 ∈ S
      · simpa [shore,crush,hl,hr] using ne
      · simp [shore,crush,hl,hr]
    · have hr := (meets e he).resolve_left hl
      simp [shore,crush,hl,hr]
  obtain ⟨inner, originalEdges⟩ := solveInner innerBag Z sizeZ (fun e _ => ⟨inZ _,inZ _⟩) loopK
    (contracted_even_cuts G shore anchor _ innerBag outsideEdges even)
    (contracted_admissible G shore anchor outside _ innerBag outsideEdges meets (fun e _ => loopless e)
      adm tight)
  obtain ⟨kept,paths,safe,partition,outerAdm,glue⟩ := tight_cut_reduction G shore anchor outside
    base inner (by rw [originalEdges]; exact meets) (by rw [originalEdges]; exact unique)
    (by rw [originalEdges]; exact adm)
  have edges : (kept.map Circuit.edges).sum + (paths.map CrossingPath.edges).sum = innerBag :=
    partition.trans originalEdges
  have outerEven := outer_even_cuts G shore anchor outside base kept paths safe
    (by rw [edges]; exact meets) (by rw [edges]; exact even)
  have sizeOutside : Sᶜ.card ≤ 4 := by
    rw [Finset.card_compl]
    have := Finset.card_pos.mpr nonempty
    omega
  let L := outerSystem G shore anchor
  have outEnds (e : OuterEdge G shore anchor) : (L.left e).1 ∈ Sᶜ ∧ (L.right e).1 ∈ Sᶜ := by
    cases e with
    | inl x => exact ⟨Finset.mem_compl.mpr x.property.1,Finset.mem_compl.mpr x.property.2⟩
    | inr x => exact ⟨Finset.mem_compl.mpr outside,Finset.mem_compl.mpr x.outside⟩
  have outLoop (e : OuterEdge G shore anchor) : (L.left e).1 ≠ (L.right e).1 := by
    cases e with
    | inl x => exact loopless x.val
    | inr x => exact x.different.symm
  obtain ⟨outer,oa⟩ := solveOuter _ Sᶜ sizeOutside (fun e _ => outEnds e) (fun e _ => outLoop e)
    outerEven outerAdm
  exact originalEdges ▸ glue outer oa

end Overfull.ContractCircuit
