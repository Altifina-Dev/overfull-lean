import Overfull.CriticalGoodColours

namespace Overfull.CaoChen
open Finset SimpleGraph LeanPool.Vizing CriticalDischarging
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} (c : PEC G (Fin D))

noncomputable def otherBad (q : ℝ) (x z : V) :=
  (badColours c q z).filter fun a => c.col x z≠some a

omit [DecidableEq V] in
theorem missing_exact_off {x y z : V} (hole : Hole c y x) (zy : z≠y) (zx : z≠x) :
    (missing c z).card+G.degree z=D := by
  have eq := bad_colours_card c hole zy zx 0
  have none : badColours c 0 z = missing c z := by
    ext b
    simp [badColours,missing]
  have empty : lowerNeighbors G 0 z=∅ := by
    simp [lowerNeighbors]
  simpa [none,empty] using eq

omit [DecidableEq V] in
theorem missing_exact_at {x y : V} (hole : Hole c x y) :
    (missing c x).card+G.degree x=D+1 := by
  classical
  let f := neighborColor c x
  have eq : univ.map f=(G.neighborFinset x).erase y := by
    ext w
    constructor
    · intro hw
      obtain ⟨b,_,rfl⟩ := mem_map.mp hw
      have col := neighborColor_eq c x b
      have ne : f b≠y := by
        intro h
        change c.col x (f b)=_ at col
        rw [h,hole.2.1] at col
        contradiction
      exact mem_erase.mpr ⟨ne,(G.mem_neighborFinset ..).mpr (c.col_adj col)⟩
    · intro hw
      obtain ⟨wy,near⟩ := mem_erase.mp hw
      have hne : s(x,w)≠s(x,y) := fun he => (Sym2.eq_iff.mp he).elim
        (fun eq => wy eq.2) (fun eq => hole.1.ne eq.1)
      obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp (hole.2.2 _ _ ((G.mem_neighborFinset ..).mp near) hne)
      let b' : ↥(missing c x)ᶜ := ⟨b,mem_compl.mpr (fun h => (mem_missing ..).mp h w hb)⟩
      exact mem_map.mpr ⟨b',mem_univ _,c.col_proper (neighborColor_eq c x b') hb⟩
  have num := congrArg Finset.card eq
  simp only [card_map,card_univ,Fintype.card_coe,card_compl,Fintype.card_fin,
    card_erase_of_mem ((G.mem_neighborFinset ..).mpr hole.1),G.card_neighborFinset_eq_degree] at num
  have dpos := hole.1.degree_pos_left
  have cap := (card_le_univ (missing c x)).trans_eq (Fintype.card_fin _)
  omega

omit [DecidableEq V] in
theorem other_rows_count {x y z : V} (hole : Hole c y x) (zx : z≠x) (zy : z≠y)
    {q : ℝ} (low : (G.degree x:ℝ)<q) {b : Fin D} (edge : c.col x z=some b) :
    missing c z ⊆ otherBad c q x z ∧
    ((otherBad c q x z \ missing c z).card)+1=(lowerNeighbors G q z).card := by
  classical
  have sub : missing c z ⊆ otherBad c q x z := by
    intro a ha
    have free := (mem_missing ..).mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inl free⟩,fun he => free x ((c.col_symm ..).trans he)⟩
  have bad : b∈badColours c q z :=
    mem_filter.mpr ⟨mem_univ _,Or.inr ⟨x,(c.col_symm ..).trans edge,low⟩⟩
  have erase : otherBad c q x z=(badColours c q z).erase b := by
    ext a
    simp [otherBad,edge,ne_comm, and_comm]
  refine ⟨sub,?_⟩
  rw [card_sdiff_of_subset sub]
  have total := missing_exact_off c hole zy zx
  have cnt := bad_colours_card c hole zy zx q
  have hi := card_le_card sub
  have nb := card_pos.mpr ⟨b,bad⟩
  rw [erase,card_erase_of_mem bad] at hi ⊢
  omega

end Overfull.CaoChen
