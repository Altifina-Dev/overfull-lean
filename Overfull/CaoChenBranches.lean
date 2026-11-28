import Overfull.CaoChenLow

/-! The first neighborhood count in Cao and Chen's Proposition A at the
quadratic cutoff needed for discharging. -/
namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing CriticalDischarging
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def closed (v : V) := insert v (G.neighborFinset v)
noncomputable def baseColors {D : ℕ} (c : PEC G (Fin D)) (x y : V) := missing c x ∪ missing c y

omit [DecidableEq V] in
theorem outside_colors {x y : V} (c : PEC G (Fin G.maxDegree)) (hole : Hole c y x)
    (crit : Critical G) (k : ℕ) (low : G.degree x≤k) :
    (baseColors G c x y)ᶜ.card≤k-2 := by
  classical
  have notcol := no_coloring G crit
  have sep : Disjoint (missing c x) (missing c y) := Finset.disjoint_left.mpr (fun _ hx hy =>
    center_tip_disjoint hole notcol (first_tip hole) ((mem_missing c _ _).mp hy) ((mem_missing c _ _).mp hx))
  have dx := (hole.reverse c).endpoint c
  have dy := hole.endpoint c
  have hi := G.degree_le_maxDegree y
  rw [card_compl,Fintype.card_fin,baseColors,card_union_of_disjoint sep]
  omega

/-- Good inner neighbors are reached by a color missing at a base
endpoint. Every selected low outer tip lies outside both closed base neighborhoods. -/
noncomputable def goodInner {D : ℕ} (c : PEC G (Fin D)) (x y z : V) : Finset V :=
  (G.neighborFinset z).filter (fun w => w≠y ∧ ∃ b∈baseColors G c x y, c.col z w=some b)

noncomputable def outerTips {D : ℕ} (k : ℕ) (c : PEC G (Fin D)) (x y z : V) : Finset V :=
  (localLow G k z).filter (fun t => t∉closed G z ∧ t∉closed G y ∧
    ∃ w∈goodInner G c x y z, G.Adj w t)

/-- At most `k*(k-1)` low vertices near the donor fail to be usable outer
tips. Counting the donor's entire closed neighborhood allows direct neighbors
of low degree and avoids a separate short Kierstead path assumption. -/
theorem outer_loss (crit : Critical G) {k : ℕ} (two : 2≤k) (large : 2*k≤G.maxDegree)
    {x y z : V} (c : PEC G (Fin G.maxDegree)) (hole : Hole c y x)
    (low : G.degree x≤k) {α : Fin G.maxDegree} (yz : c.col y z=some α) :
    (localLow G k z).card≤k*(k-1)+(outerTips G k c x y z).card := by
  classical
  let A := baseColors G c x y
  let E := (G.neighborFinset z).filter (fun w => ∃ b∈Aᶜ, c.col z w=some b)
  let F (w : V) := (closed G w).filter (fun t => G.degree t≤k)
  let R := insert z (insert y E)
  let T := R.biUnion F
  have nx : z≠x := fun eq => by rw [eq,hole.2.1] at yz; contradiction
  have ny := (c.col_adj yz).ne'
  have ebound : E.card≤k-2 := by
    have witness (w : E) : ∃ b∈Aᶜ, c.col z w.val=some b := (mem_filter.mp w.property).2
    let col (w : E) := (witness w).choose
    have prop (w : E) : col w∈Aᶜ ∧ c.col z w.val=some (col w) := (witness w).choose_spec
    have bound := card_le_card_of_injOn col (s:=univ) (t:=Aᶜ) (fun w _ => (prop w).1)
      (fun u _ v _ eq => Subtype.ext (c.col_proper ((prop u).2.trans (congrArg some eq)) (prop v).2))
    simp only [card_univ,Fintype.card_coe] at bound
    exact bound.trans (outside_colors G c hole crit k low)
  have rbound : R.card≤k := by
    have r1 := card_insert_le z (insert y E)
    have r2 := card_insert_le y E
    dsimp only [R]
    omega
  have small (w : V) : (F w).card≤k-1 := closed_low G crit two large w
  have count : T.card≤k*(k-1) := (card_biUnion_le_card_mul R F (k-1)
    (fun w _ => small w)).trans (Nat.mul_le_mul_right _ rbound)
  have incl : localLow G k z ⊆ T ∪ outerTips G k c x y z := by
    intro t ht
    obtain ⟨lt,diff,near⟩ := (mem_filter.mp ht).2
    by_cases seen : t∈T
    · exact mem_union_left _ seen
    · apply mem_union_right
      have away {w : V} (hw : w∈R) : t∉closed G w := fun h =>
        seen (mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨h,lt.le⟩⟩)
      have az := away (show z∈R by simp [R])
      have ay := away (show y∈R by simp [R])
      refine mem_filter.mpr ⟨ht,az,ay,?_⟩
      rcases near with direct|⟨w,zw,wt⟩
      · exact (az (mem_insert_of_mem ((G.mem_neighborFinset ..).mpr direct))).elim
      · have notY : w≠y := fun eq => ay (mem_insert_of_mem ((G.mem_neighborFinset ..).mpr (eq ▸ wt)))
        have nedge : s(z,w)≠s(y,x) := fun eq =>
          (Sym2.eq_iff.mp eq).elim (fun h => ny h.1) (fun h => nx h.1)
        obtain ⟨b,edge⟩ := Option.ne_none_iff_exists'.mp (hole.2.2 z w zw nedge)
        have inside : b∈A := by
          by_contra no
          have bad : w∈E := mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr zw,b,mem_compl.mpr no,edge⟩
          exact away (show w∈R from mem_insert_of_mem (mem_insert_of_mem bad))
            (mem_insert_of_mem ((G.mem_neighborFinset ..).mpr wt))
        exact ⟨w,mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr zw,notY,b,inside,edge⟩,wt⟩
  exact (card_le_card incl).trans ((card_union_le ..).trans (Nat.add_le_add_right count _))

theorem many_outer (crit : Critical G) {k : ℕ} (two : 2≤k) (large : 2*k≤G.maxDegree)
    {x y z : V} (c : PEC G (Fin G.maxDegree)) (hole : Hole c y x) (low : G.degree x≤k)
    {α : Fin G.maxDegree} (yz : c.col y z=some α) (many : 2*k^2<(localLow G k z).card) :
    (k+1)*(k-1)+(k-2)<(outerTips G k c x y z).card := by
  have bound := outer_loss G crit two large c hole low yz
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le two
  have a : 2+l-1=l+1 := by omega
  have b : 2+l-2=l := by omega
  rw [a] at bound ⊢
  rw [b]
  nlinarith

end Overfull.CaoChen
