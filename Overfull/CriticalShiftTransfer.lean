import Overfull.CriticalTwoEdgePresence

/-! Moving the hole along a fan transports every other individual colour
on every original edge, including at all three vertices of the change. -/

namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (c : PEC G (Fin D))

omit [Fintype V] [DecidableRel G.Adj] in
theorem shift_preserves_other {x y z : V} (hole : Hole c x y) {a : Fin D}
    (edge : c.col x z=some a) (free : c.IsFree y a) :
    ∃ f : PEC G (Fin D), Hole f x z ∧ f.col x y=some a ∧ f.IsFree z a ∧
      (∀ b, f.IsFree x b ↔ c.IsFree x b) ∧
      ∀ b, b≠a → ∀ u v, f.col u v=some b ↔ c.col u v=some b := by
  obtain ⟨f,hf,hit,off,fix,_,fz⟩ := shift_hole hole edge free
  refine ⟨f,hf,hit,(fz a).mpr (Or.inr rfl),fix,?_⟩
  intro b ne u v
  by_cases first : s(u,v)=s(x,y)
  · rcases Sym2.eq_iff.mp first with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [hit,hole.2.1,ne.symm]
    · rw [c.col_symm,f.col_symm]
      simp [hit,hole.2.1,ne.symm]
  by_cases second : s(u,v)=s(x,z)
  · rcases Sym2.eq_iff.mp second with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [hf.2.1,edge,ne.symm]
    · rw [c.col_symm,f.col_symm]
      simp [hf.2.1,edge,ne.symm]
  rw [off u v first second]

omit [DecidableEq V] in
theorem bad_iff_of_colour {f : PEC G (Fin D)} {u : V} {a : Fin D} {q : ℝ}
    (eq : ∀ v, f.col u v=some a ↔ c.col u v=some a) :
    a∈badColours f q u ↔ a∈badColours c q u := by
  simp only [bad_iff]
  exact ⟨fun h v hv => h v ((eq v).mpr hv),fun h v hv => h v ((eq v).mp hv)⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem missing_iff_of_colour {f : PEC G (Fin D)} {u : V} {a : Fin D}
    (eq : ∀ v, f.col u v=some a ↔ c.col u v=some a) :
    f.IsFree u a ↔ c.IsFree u a :=
  ⟨fun h v hv => h v ((eq v).mpr hv),fun h v hv => h v ((eq v).mp hv)⟩

end Overfull.CaoChen
