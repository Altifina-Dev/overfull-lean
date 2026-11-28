import Overfull.PaletteNativeBalance
import Overfull.PaletteResourceImage
import Overfull.PalettePackReturn
import Overfull.AbsorberPaper

/-! The absorber acts on the physical reserve used for the final packing. -/
namespace Overfull.PaletteFinish
open Finset SimpleGraph PaletteBalance PaletteRequests PalettePacking PalettePackReturn PhysicalPieces SwitchAssembly Reserve
open scoped Classical

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def originals (S : Finset (Req G (C:=C))) : Finset G.edgeSet :=
  univ.filter (fun e => Sum.inl e∈S)

private noncomputable def colors (S : Finset (Req G (C:=C))) : Finset (V×C) :=
  univ.filter (fun e => Sum.inr e∈S)

private theorem split (S : Finset (Req G (C:=C))) :
    (originals G S).disjSum (colors G S)=S := by ext (e|z) <;> simp [originals,colors]

private theorem query_balance (s : CoreShape V) (S : Finset (Req G (C:=C))) (h : Balanced G (shore s) S) :
    (∀ v, ((originals G S).filter fun e => v∈e.val).card=((colors G S).filter fun z => z.1=v).card) ∧
    AbsorberPaper.balancedColors s (colors G S) := by
  rw [←split G S] at h
  cases s with
  | ordinary => exact (ordinary_iff G _ _).mp h
  | bipartite A B => exact (bipartite_iff G _ _ _).mp h

theorem physical_absorber {b α K : ℝ} (hb : 0<b) (ha : 0<α) (ha' : α<1) (hk : 0<K)
    (L : ℕ) (odd : Odd L) (long : 3≤L) :
    ∃ η₀ : ℝ, 0<η₀ ∧ ∃ rate : ℕ→ℕ, PhysicalAbsorber.Sublinear rate ∧ ∃ m₀ : ℕ, 0<m₀ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : V → Finset (Fin d)) (s : CoreShape V) (η : ℝ), 0<η → η≤η₀ → CompletionHypotheses b η L m₀ d G s P →
    ∀ D : Finset (Sym2 (V ⊕ Fin d)), D⊆(host G P).edgeFinset →
    (∀ z, ((atVertex D z).card:ℝ)≤K*(s.size:ℝ)^(1-α)) →
    ∃ R : Finset (Sym2 (V ⊕ Fin d)), R⊆(host G P).edgeFinset ∧ Disjoint D R ∧
      (∀ z, (atVertex R z).card≤rate s.size) ∧ Tiled G P (resources G R) ∧
      ∀ J⊆resources G D, Balanced G (shore s) J → Tiled G P (resources G R∪J) := by
  classical
  obtain ⟨η₀,pos,rate,small,m₀,mp,build⟩ := AbsorberPaper.absorber hb ha ha' hk L odd long
  refine ⟨η₀,pos,rate,small,m₀,mp,?_⟩
  intro V _ _ d G _ P s η ep eb H D Dsub Ds
  let S := resources G D
  have hit : (originals G S).disjSum (colors G S)=S := split G S
  have img : S.image (physical G)=D := image_resources G P D Dsub
  have legal (z : V×Fin d) (hz : z∈colors G S) : z.2∈P z.1 := by
    have inD : physical G (Sum.inr z)∈D := (mem_filter.mp (mem_filter.mp hz).2).2
    exact (host G P).mem_edgeSet.mp ((host G P).mem_edgeFinset.mp (Dsub inD))
  obtain ⟨R,h⟩ := build G P s η ep eb H (originals G S) (colors G S) legal
    (fun z => by rw [hit,img]; exact Ds z)
  let X := R.toFinset.image (physical G)
  have back : resources G X=R.toFinset := resources_image G _
  obtain ⟨off,deg,tiled,absorb⟩ := h
  rw [hit] at off
  have rt : Tiled G P R.toFinset := by simpa only [Tiled,Set.coe_toFinset] using tiled
  have dx : Disjoint D X := Finset.disjoint_left.mpr (by
    intro e he hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact Set.disjoint_left.mp off (Set.mem_toFinset.mp ha) (mem_filter.mpr ⟨mem_univ _,he⟩))
  refine ⟨X,tiled_sub G P rt,dx,deg,back ▸ rt,?_⟩
  intro J sub bal
  obtain ⟨rows,col⟩ := query_balance G s J bal
  have yo : originals G J⊆originals G S := fun _ h => mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp h).2⟩
  have zf : colors G J⊆colors G S := fun _ h => mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp h).2⟩
  have use := absorb (originals G J) yo (colors G J) zf rows col
  rw [split] at use
  rw [back]
  simpa only [Tiled,Finset.coe_union,Set.coe_toFinset] using use

end Overfull.PaletteFinish
