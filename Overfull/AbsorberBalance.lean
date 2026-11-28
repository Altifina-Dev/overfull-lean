import Overfull.AbsorberPaper
import Overfull.PaletteBalanceCounts

/-! The fixed absorber satisfies the same row and color divisibility
conditions as the remainders in the manuscript. -/
namespace Overfull.AbsorberPaper
open Finset SimpleGraph SwitchAssembly PaletteBalance
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj]

def shore : CoreShape V → Option (Finset V)
  | .ordinary => none
  | .bipartite A _ => some A

theorem Absorbs.balanced {P : V → Finset C} {s : CoreShape V} {O : Finset G.edgeSet}
    {F : Finset (V × C)} {bound : ℕ} {R : Set (Resource G C)} (absorb : Absorbs G P s O F bound R)
    (fits : s.fits G) : PaletteBalance.Balanced G (shore s) R.toFinset := by
  apply of_decomposable G _ _ (fun v => P v) (by simpa using absorb.2.2.1)
  intro A eq e
  cases s with
  | ordinary => cases eq
  | bipartite B D =>
    have h : B=A := Option.some.inj eq
    subst A
    obtain ⟨dis,_,across⟩ := fits
    obtain ⟨⟨u,v⟩,huv⟩ := Sym2.mk_surjective e.val
    change s(u,v)=e.val at huv
    rcases across u v (G.mem_edgeSet.mp (by rw [huv]; exact e.property)) with ⟨ub,vd⟩|⟨ud,vb⟩
    · exact ⟨u,v,huv,ub,fun h => disjoint_left.mp dis h vd⟩
    · exact ⟨v,u,Sym2.eq_swap.trans huv,vb,fun h => disjoint_left.mp dis h ud⟩

end Overfull.AbsorberPaper
