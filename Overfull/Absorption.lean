import Overfull.Palettes

/-! Exact-cover steps of Lemma 5.3. Parts are sets of edges. An index names
a tile, allowing the same index to be used in different alternative covers. -/

namespace Overfull

variable {E I F V C : Type*}

def ExactCover (support : I → Set E) (use : I → Prop) (S : Set E) : Prop :=
  (∀ i, use i → support i ⊆ S) ∧ ∀ e ∈ S, ∃! i, use i ∧ e ∈ support i

def Decomposable (support : I → Set E) (allowed : I → Prop) (S : Set E) : Prop :=
  ∃ use : I → Prop, (∀ i, use i → allowed i) ∧ ExactCover support use S

/-- Disjoint refinements of an exact cover give an exact cover. -/
theorem decomposable_of_partition {support : I → Set E} {allowed : I → Prop}
    {part : F → Set E} {active : F → Prop} {S : Set E}
    (cover : ExactCover part active S)
    (refinePart : ∀ f, active f → Decomposable support allowed (part f)) :
    Decomposable support allowed S := by
  classical
  choose use legal localCover using fun f : {f // active f} => refinePart f.val f.property
  refine ⟨fun i => ∃ f, use f i, ?_, ?_, ?_⟩
  · rintro i ⟨f, hf⟩
    exact legal f i hf
  · rintro i ⟨f, hf⟩
    exact Set.Subset.trans ((localCover f).1 i hf) (cover.1 f.val f.property)
  · intro e he
    obtain ⟨f, ⟨hf, hmem⟩, howner⟩ := cover.2 e he
    let f₀ : {f // active f} := ⟨f, hf⟩
    obtain ⟨i, ⟨hi, hie⟩, unique⟩ := (localCover f₀).2 e hmem
    refine ⟨i, ⟨⟨f₀, hi⟩, hie⟩, ?_⟩
    rintro j ⟨⟨g, hj⟩, hje⟩
    have hg : g.val = f := howner g.val ⟨g.property, (localCover g).1 j hj hje⟩
    have hg' : g = f₀ := Subtype.ext hg
    exact unique j ⟨hg' ▸ hj, hje⟩

/-- Combine two partitions with the same index set over disjoint edge sets. -/
private theorem partition_union {A B : Set E} {a b : F → Set E}
    (ha : ExactCover a (fun _ => True) A) (hb : ExactCover b (fun _ => True) B)
    (apart : Disjoint A B) :
    ExactCover (fun f => a f ∪ b f) (fun _ => True) (A ∪ B) := by
  constructor
  · exact fun f _ => Set.union_subset_union (ha.1 f trivial) (hb.1 f trivial)
  · intro e he
    rcases he with h | h
    · obtain ⟨f, ⟨_, hf⟩, uniq⟩ := ha.2 e h
      refine ⟨f, ⟨trivial, Or.inl hf⟩, ?_⟩
      rintro g ⟨_, hga | hgb⟩
      · exact uniq g ⟨trivial, hga⟩
      · exact (Set.disjoint_left.mp apart h (hb.1 g trivial hgb)).elim
    · obtain ⟨f, ⟨_, hf⟩, uniq⟩ := hb.2 e h
      refine ⟨f, ⟨trivial, Or.inr hf⟩, ?_⟩
      rintro g ⟨_, hga | hgb⟩
      · exact (Set.disjoint_left.mp apart (ha.1 g trivial hga) h).elim
      · exact uniq g ⟨trivial, hgb⟩

/-- The absorber assembly in §5.2. A fixed reserve `B` has disjoint parts
`base f`. Each part permits two decompositions. For each eligible remainder,
the chosen switches must partition the extra edges in `R ∪ J`. -/
theorem absorb_by_local_switches {support : I → Set E} {allowed : I → Prop}
    {balanced : Set E → Prop} {X R B : Set E} (base piece : F → Set E)
    (bases : ExactCover base (fun _ => True) B)
    (apart : Disjoint B (R ∪ X))
    (off : ∀ f, Decomposable support allowed (base f))
    (on : ∀ f, Decomposable support allowed (base f ∪ piece f))
    (route : ∀ J ⊆ X, balanced J → ∃ active : F → Prop, ExactCover piece active (R ∪ J)) :
    ∀ J ⊆ X, balanced J → Decomposable support allowed ((B ∪ R) ∪ J) := by
  classical
  intro J small bal
  obtain ⟨active, cover⟩ := route J small bal
  let added (f : F) : Set E := if active f then piece f else ∅
  have chosen : ExactCover added (fun _ => True) (R ∪ J) := by
    constructor
    · intro f _
      by_cases hf : active f
      · simpa [added, hf] using cover.1 f hf
      · simp [added, hf]
    · intro e he
      obtain ⟨f, ⟨hf, hfe⟩, uniq⟩ := cover.2 e he
      refine ⟨f, ⟨trivial, by simpa [added, hf] using hfe⟩, ?_⟩
      rintro g ⟨_, hge⟩
      by_cases hg : active g
      · exact uniq g ⟨hg, by simpa [added, hg] using hge⟩
      · simp [added, hg] at hge
  rw [Set.union_assoc]
  apply decomposable_of_partition (partition_union bases chosen
    (apart.mono_right (Set.union_subset_union (by rfl) small)))
  intro f _
  by_cases hf : active f
  · simpa [added, hf] using on f
  · simpa [added, hf] using off f

/-- The resources consumed by the triangle consisting of an edge and a color
in the augmented graph of §5. An incidence is indexed by its vertex and color. -/
def triangleSupport (G : SimpleGraph V) (t : G.edgeSet × C) : Set (G.edgeSet ⊕ (V × C))
  | .inl e => e = t.1
  | .inr (v,c) => v ∈ (t.1 : Sym2 V) ∧ c = t.2

def augmentedEdges (G : SimpleGraph V) (P : V → Set C) : Set (G.edgeSet ⊕ (V × C))
  | .inl _ => True
  | .inr (v,c) => c ∈ P v

def allowedTriangle (G : SimpleGraph V) (P : V → Set C) (t : G.edgeSet × C) : Prop :=
  ∀ v ∈ (t.1 : Sym2 V), t.2 ∈ P v

theorem decomposable_iff_palette (G : SimpleGraph V) (P : V → Set C) :
    Decomposable (triangleSupport G) (allowedTriangle G P) (augmentedEdges G P) ↔
    Nonempty (PaletteDecomposition G P) := by
  constructor
  · rintro ⟨use, legal, _, cover⟩
    refine ⟨{ triangle := fun e c => use (e,c)
              allowed := fun h => legal _ h
              original := ?_
              requested := ?_ }⟩
    · intro e
      obtain ⟨⟨e', c⟩, ⟨h, he⟩, uniq⟩ := cover (.inl e) trivial
      change e = e' at he
      subst e'
      exact ⟨c, h, fun c' hc' => congrArg Prod.snd (uniq (e,c') ⟨hc', rfl⟩)⟩
    · intro v c hc
      obtain ⟨⟨e, c'⟩, ⟨h, hv, he⟩, uniq⟩ := cover (.inr (v,c)) hc
      change c = c' at he
      subst c'
      exact ⟨e, ⟨hv, h⟩, fun e' he' => congrArg Prod.fst (uniq (e',c) ⟨he'.2, he'.1, rfl⟩)⟩
  · rintro ⟨T⟩
    refine ⟨fun (e,c) => T.triangle e c, fun _ h => T.allowed h, ?_, ?_⟩
    · rintro ⟨e,c⟩ h (f | ⟨v,a⟩) hp
      · trivial
      · obtain ⟨hv, ha⟩ := hp
        change a = c at ha
        exact ha ▸ T.allowed h v hv
    · rintro (e | ⟨v,c⟩) he
      · obtain ⟨c, hc, uniq⟩ := T.original e
        refine ⟨(e,c), ⟨hc, rfl⟩, ?_⟩
        rintro ⟨f,a⟩ ⟨h, hf⟩
        change e = f at hf
        subst f
        exact Prod.ext rfl (uniq a h)
      · obtain ⟨e, ⟨hv,hc⟩, uniq⟩ := T.requested v c he
        refine ⟨(e,c), ⟨hc, hv, rfl⟩, ?_⟩
        rintro ⟨f,a⟩ ⟨h, hf, ha⟩
        change c = a at ha
        subst a
        exact Prod.ext (uniq f ⟨hf,h⟩) rfl

end Overfull
