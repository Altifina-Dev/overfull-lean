import Overfull.V69PaletteCirculationCopies

/-! The fixed directed triangles in the extension and the covering property
for every balanced selection of original arcs. -/

namespace Overfull.V69.Palette.Circulation
open Finset
open scoped Classical

variable {E V : Type*} {k s r : ℕ} (T : Templates k s)
variable (t h : E → V) (g : V → Fin s) (c : E → Fin r)

def requestFrame : Frame E (Triangles T E r) (U V s r) where
  corners := vertices T t h g c
  old q := oldArc T q.1 q.2
  origin e := (.inl (e,0),0)
  old_iff := by
    rintro ⟨⟨f,j⟩ | ⟨i,p,b⟩,a⟩ e
    · fin_cases j <;> fin_cases a <;> simp [oldArc,eq_comm]
    · simp [oldArc]

local notation "R" => requestFrame T t h g c

def newVertex {X Y : Type*} : X ⊕ Y → Prop := Sum.elim (fun _ => False) (fun _ => True)

theorem private_new (p : (R).Priv) :
    newVertex ((R).privateEnds p).1 ∨ newVertex ((R).privateEnds p).2 := by
  obtain ⟨⟨⟨e,j⟩ | ⟨i,u,b⟩,q⟩,hq⟩ := p
  · fin_cases j <;> fin_cases q <;>
      simp [Frame.privateEnds,Frame.endAt,requestFrame,oldArc,side,vertices,
        newVertex,original,group,label] at *
    change (some e : Option E) = none at hq
    contradiction
  · fin_cases q <;> simp [Frame.privateEnds,Frame.endAt,requestFrame,side,vertices,
      newVertex,group,label]

theorem private_distinct (loop : ∀ e,t e≠h e) (p : (R).Priv) :
    ((R).privateEnds p).1 ≠ ((R).privateEnds p).2 := by
  obtain ⟨⟨a,j⟩,hj⟩ := p
  have H := distinct_vertices T t h g c loop a
  fin_cases j <;> first | exact H.1 | exact H.2.1 | exact H.2.2

variable [Fintype E] [Fintype V]

omit [Fintype V] in
private theorem sum_private (sel : Triangles T E r → Prop) (Φ : U V s r → U V s r → ℤ) :
    (∑ p : (R).Priv, if sel p.val.1 then Φ ((R).privateEnds p).1 ((R).privateEnds p).2 else 0) =
      ∑ a, if sel a then privateScore T Φ t h g c a else 0 := by
  let f (q : Triangles T E r × Fin 3) : ℤ := if sel q.1 then Φ ((R).endAt q).1 ((R).endAt q).2 else 0
  let W := univ.filter (fun q => (R).old q = none)
  change (∑ p : (R).Priv, f p.val) = _
  rw [←sum_subtype W (by simp [W]) f,sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl; intro a _
  by_cases hp : sel a
  · simp only [hp,ite_true,privateScore]
    apply sum_congr rfl; intro j _
    cases eq : oldArc T a j <;>
      simp [requestFrame,Frame.endAt,eq,f,hp]
  · simp [f,hp]

theorem request_exact_cover (Q : ∀ l, Templates k ((R).span l)) (loop : ∀ e,t e≠h e)
    (proper : ∀ e f, c e=c f → (g (h e)=g (h f) ∨ g (t e)=g (t f)) → e=f)
    (S : Finset E) (bal : ∀ v, (S.filter (fun e => h e=v)).card = (S.filter (fun e => t e=v)).card) :
    ∃ choice, ExactCover (family (R).span Q (R).owner) choice (Sum.elim (fun e => e ∈ S) (fun _ => True)) := by
  obtain ⟨sel,old,zero⟩ := select_triangles T t h g c proper S bal
  apply (R).exact_cover Q _ sel old
  apply directional_counts (R).privateEnds (private_distinct T t h g c loop)
  intro Φ skew
  exact (sum_private T t h g c sel Φ).trans (zero Φ skew)

end Overfull.V69.Palette.Circulation
