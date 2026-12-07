import Overfull.V69PaletteCirculationGeometry

/-! Each cycle that contains no original edge visits at most one original
vertex. This is measured in the listed arc copies. -/

namespace Overfull.V69.Palette.Circulation
open scoped Classical

variable {V W E : Type*}

def oldVisit (ends : E → (V ⊕ W) × (V ⊕ W)) (S : Set E) (v : V) : Prop :=
  ∃ e ∈ S, (ends e).1 = .inl v ∨ (ends e).2 = .inl v

def atMostOneOld (ends : E → (V ⊕ W) × (V ⊕ W)) (S : Set E) : Prop :=
  ∀ u v, oldVisit ends S u → oldVisit ends S v → u=v

private theorem triangle_visit {ends : E → (V ⊕ W) × (V ⊕ W)} {S : Set E}
    {p : ((V ⊕ W) × (V ⊕ W)) × (V ⊕ W)} (cyc : IsTriangle ends S p)
    {v : V} (hv : oldVisit ends S v) : p.1.1=.inl v ∨ p.1.2=.inl v ∨ p.2=.inl v := by
  obtain ⟨_,_,_,f,range,arc⟩ := cyc
  obtain ⟨e,he,ends⟩ := hv
  obtain ⟨j,rfl⟩ := range.symm ▸ he
  rw [arc] at ends
  fin_cases j <;> simp [side] at ends <;> tauto

private theorem clean_triangle {ends : E → (V ⊕ W) × (V ⊕ W)} {S : Set E}
    {p : ((V ⊕ W) × (V ⊕ W)) × (V ⊕ W)} (cyc : IsTriangle ends S p)
    (last : newVertex p.2) (side : newVertex p.1.1 ∨ newVertex p.1.2) : atMostOneOld ends S := by
  have off {x : V ⊕ W} (h : newVertex x) (v : V) : x ≠ .inl v := by rintro rfl; exact h
  intro u v hu hv
  have pick (w : V) (hw : oldVisit ends S w) : p.1.1=.inl w ∨ p.1.2=.inl w :=
    (or_assoc.mpr (triangle_visit cyc hw)).resolve_right (off last w)
  rcases side with a | b
  · exact Sum.inl.inj (((pick u hu).resolve_left (off a u)).symm.trans ((pick v hv).resolve_left (off a v)))
  · exact Sum.inl.inj (((pick u hu).resolve_right (off b u)).symm.trans ((pick v hv).resolve_right (off b v)))

private theorem clean_digon {ends : E → (V ⊕ W) × (V ⊕ W)} {S : Set E} (cyc : IsDigon ends S)
    (fresh : ∀ a ∈ S, newVertex (ends a).1 ∨ newVertex (ends a).2) : atMostOneOld ends S := by
  obtain ⟨a,b,_,_,rev,rfl⟩ := cyc
  have pick (w : V) (hw : oldVisit ends {a,b} w) :
      (ends a).1=.inl w ∨ (ends a).2=.inl w := by
    obtain ⟨e,(rfl|rfl),h⟩ := hw
    · exact h
    · rw [rev] at h; exact h.symm
  have off {x : V ⊕ W} (h : newVertex x) (v : V) : x ≠ .inl v := by rintro rfl; exact h
  intro u v hu hv
  rcases fresh a (Or.inl rfl) with l | r
  · exact Sum.inl.inj (((pick u hu).resolve_left (off l u)).symm.trans ((pick v hv).resolve_left (off l v)))
  · exact Sum.inl.inj (((pick u hu).resolve_right (off r u)).symm.trans ((pick v hv).resolve_right (off r v)))

variable {k s r : ℕ} (T : Templates k s) (t h : E → V) (g : V → Fin s) (c : E → Fin r)
variable [Fintype E]
local notation "R" => requestFrame T t h g c
variable (Q : ∀ l, Templates k ((requestFrame T t h g c).span l))

theorem other_one_old (loop : ∀ e,t e≠h e) (j : Triangles T E r ⊕ ListedDigons (k := k) (R).span Q)
    (noOld : ∀ e : E, Sum.inl e ∉ (R).members (k := k) Q j) :
    atMostOneOld (R).arcEnds ((R).members (k := k) Q j) := by
  rcases j with a | d
  · apply clean_triangle (listed_triangle T t h g c Q loop a)
    · rcases a with ⟨e,i⟩ | ⟨l,p,b⟩
      · fin_cases i <;> trivial
      · trivial
    · rcases a with ⟨e,i⟩ | ⟨l,p,b⟩
      · fin_cases i
        · exact (noOld e ((contains_original T t h g c Q e _).mpr rfl)).elim
        · exact Or.inr trivial
        · exact Or.inl trivial
      · exact Or.inl trivial
  · apply clean_digon (listed_digon T t h g c Q loop d)
    rintro a ⟨z,_,rfl⟩
    exact (aux_properties T t h g c loop ⟨d.1,z⟩).2

end Overfull.V69.Palette.Circulation
