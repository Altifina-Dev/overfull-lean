import Overfull.V69SharpExteriorPalette
import Overfull.V69SharpCliqueBoundary

/-! Following a deletion in the large clique, at most two colors are
used on its boundary. Place the even interior in the remaining colors. -/

namespace Overfull.V69.Sharp

open Finset Overfull.V64 Overfull.V64.Multigraph
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] (G : Multigraph V E)

theorem tiny_cut_deletion {D : ℕ} (B : Finset V) (z : V) (bound : ∀ v, G.degree v ≤ D)
    (tiny : (G.boundaryEdges B).card ≤ 2)
    (perVertex : ∀ v : B, (G.edgesBetween {v.val} Bᶜ).card ≤ 1)
    (exterior : (G.inducedOn Bᶜ).Colorable D)
    (inside : (G.inducedOn (B.erase z)).Colorable (D-2)) :
    (G.vertexDeletion z).Colorable D := by
  classical
  obtain ⟨C,outProper⟩ := exterior_palette G B bound exterior
  obtain ⟨c,good⟩ := inside
  let used := (G.boundaryEdges B).image C
  have two : used.card ≤ 2 := card_image_le.trans tiny
  let pool := usedᶜ
  let pick : Fin (D-2) ↪ pool := by
    apply Classical.choice
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_fin,Fintype.card_coe,pool,card_compl]
    omega
  let K := B.erase z
  let U := (univ : Finset V).erase z
  let paint (e : G.inducedEdges U) : Fin D := if h : e.val ∈ G.inducedEdges K
    then (pick (c ⟨e.val,h⟩)).val else C e.val
  have crossing (u : U) (hu : u.val ∈ B) (e : G.inducedEdges U) (inc : G.Incident u.val e.val)
      (no : e.val ∉ G.inducedEdges K) :
      e.val ∈ G.edgesBetween {u.val} Bᶜ ∧ e.val ∈ G.boundaryEdges B := by
    have old := G.mem_inducedEdges.mp e.property
    have notB : e.val ∉ G.inducedEdges B := fun h => no (G.mem_inducedEdges.mpr
      ⟨mem_erase.mpr ⟨(mem_erase.mp old.1).1,(G.mem_inducedEdges.mp h).1⟩,
       mem_erase.mpr ⟨(mem_erase.mp old.2).1,(G.mem_inducedEdges.mp h).2⟩⟩)
    have between := exterior_incident G B hu inc notB
    refine ⟨between,?_⟩
    rw [boundary_between,G.mem_edgesBetween]
    rw [G.mem_edgesBetween] at between
    simp only [mem_singleton] at between
    grind
  have touches {u : U} {e : G.inducedEdges U} (inc : G.Incident u.val e.val) (h : e.val ∈ G.inducedEdges K) : u.val ∈ K := by
    obtain ⟨a,b⟩ := G.mem_inducedEdges.mp h
    rcases inc with eq|eq <;> simpa only [eq]
  refine ⟨paint,?_⟩
  intro u e f he hf same
  have a := (G.incident_inducedOn_iff u e).mp he
  have b := (G.incident_inducedOn_iff u f).mp hf
  by_cases hu : u.val ∈ B
  · have uk : u.val ∈ K := mem_erase.mpr ⟨(mem_erase.mp u.property).1,hu⟩
    have mixed {p q : G.inducedEdges U} (inner : p.val ∈ G.inducedEdges K)
        (outer : q.val ∉ G.inducedEdges K) (inc : G.Incident u.val q.val) (eq : paint p = paint q) : False := by
      have neq := mem_compl.mp (pick (c ⟨p.val,inner⟩)).property
      have usedQ : C q.val ∈ used := mem_image.mpr ⟨q.val,(crossing u hu q inc outer).2,rfl⟩
      simp only [paint,dite_eq_left inner,dite_eq_right outer] at eq
      exact neq (eq ▸ usedQ)
    by_cases ie : e.val ∈ G.inducedEdges K <;> by_cases jf : f.val ∈ G.inducedEdges K
    · simp only [paint,dite_eq_left ie,dite_eq_left jf] at same
      have colors := pick.injective (Subtype.ext same)
      have eq := @good ⟨u.val,uk⟩ ⟨e.val,ie⟩ ⟨f.val,jf⟩ ((G.incident_inducedOn_iff _ _).mpr a)
        ((G.incident_inducedOn_iff _ _).mpr b) colors
      exact Subtype.ext (congrArg (fun x : G.inducedEdges K => x.val) eq)
    · exact (mixed ie jf b same).elim
    · exact (mixed jf ie a same.symm).elim
    · exact Subtype.ext ((card_le_one.mp (perVertex ⟨u.val,hu⟩)) _ (crossing u hu e a ie).1 _ (crossing u hu f b jf).1)
  · have neither {p : G.inducedEdges U} (inc : G.Incident u.val p.val) :
        p.val ∉ G.inducedEdges K := fun h => hu (mem_erase.mp (touches inc h)).2
    simp only [paint,dite_eq_right (neither a),dite_eq_right (neither b)] at same
    exact Subtype.ext (outProper u.val hu _ _ a b same)

end Overfull.V69.Sharp
