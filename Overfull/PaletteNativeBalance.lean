import Overfull.PaletteRequests
import Overfull.Completion

namespace Overfull.PaletteRequests
open Finset SimpleGraph PaletteBalance PaletteFinish PaletteResidual PhysicalPieces
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj]

def shore : CoreShape V → Option (Finset V)
  | .ordinary => none
  | .bipartite A _ => some A

def validColors (s : CoreShape V) (P : V → Finset C) : Prop :=
  match s with
  | .ordinary => ∀ c, Even ((univ.filter fun v => c∈P v).card)
  | .bipartite A B => ∀ c, (A.filter fun v => c∈P v).card=(B.filter fun v => c∈P v).card

omit [Fintype C] [DecidableEq C] [DecidableRel G.Adj] in
theorem crossing (s : CoreShape V) (fits : s.fits G) : ∀ A, shore s=some A → ∀ e, Crosses G A e := by
  intro A hs e
  cases s with
  | ordinary => cases hs
  | bipartite X Y =>
    obtain rfl : X=A := Option.some.inj hs
    obtain ⟨dis,_,c⟩ := fits
    obtain ⟨⟨x,y⟩,eq⟩ := Sym2.mk_surjective e.val
    change s(x,y)=e.val at eq
    have xy : G.Adj x y := G.mem_edgeSet.mp (by rw [eq]; exact e.property)
    rcases c x y xy with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact ⟨x,y,eq,hx,fun h => Finset.disjoint_left.mp dis h hy⟩
    · exact ⟨y,x,(Sym2.eq_swap ..).trans eq,hy,fun h => Finset.disjoint_left.mp dis h hx⟩

theorem native_conditions (H : SimpleGraph V) [DecidableRel H.Adj] (P : V → Finset C)
    (s : CoreShape V) (fits : s.fits G) (sub : H≤G) :
    Balanced G (shore s) ((old G H).disjSum (entries P)) ↔
    (∀ v, (P v).card=H.degree v) ∧ validColors s P := by
  cases s with
  | ordinary => exact ordinary G H P sub
  | bipartite A B =>
    obtain ⟨dis,all,_⟩ := fits
    have eq : Aᶜ=B := by
      ext v
      simpa only [mem_compl] using (show v∉A ↔ v∈B from
        ⟨fun h => (mem_union.mp (all ▸ mem_univ v)).resolve_left h,
         fun hb ha => Finset.disjoint_left.mp dis ha hb⟩)
    simpa only [shore,validColors,eq] using bipartite G H P sub A

theorem residual_conditions (P : V → Finset C) (s : CoreShape V) (fits : s.fits G)
    (F : Finset (Sym2 (V ⊕ C))) :
    Balanced G (shore s) (resources G ((host G P).edgeFinset \ F)) ↔
    (∀ v, (remainingPalette P F v).card=(remainder G F).degree v) ∧ validColors s (remainingPalette P F) := by
  rw [residual_resources]
  exact native_conditions G (remainder G F) _ s fits (G.deleteEdges_le _)

theorem original_balanced {d : ℕ} (P : V → Finset (Fin d)) (s : CoreShape V) {b η : ℝ} {L m₀ : ℕ}
    (H : CompletionHypotheses b η L m₀ d G s P) :
    Balanced G (shore s) (resources G (host G P).edgeFinset) := by
  have eq : resources G (host G P).edgeFinset=(old G G).disjSum (entries P) := by
    ext a
    have same := Set.ext_iff.mp (resources_host G P) a
    rcases a with e|⟨v,c⟩
    · simp only [inl_mem_disjSum,old,mem_filter,mem_univ,true_and,e.property,iff_true]
      exact same.mpr trivial
    · simpa only [inr_mem_disjSum,entries,mem_filter,mem_univ,true_and] using
        (show (Sum.inr (v,c)∈resources G (host G P).edgeFinset) ↔ c∈P v from same)
  rw [eq,native_conditions G G P s H.shape le_rfl]
  refine ⟨H.rowSize,?_⟩
  cases s with
  | ordinary => exact fun c => (H.columns c).1
  | bipartite A B => exact fun c => (H.columns c).1

end Overfull.PaletteRequests
