import Overfull.V69PaletteAbsorberFootprints
import Overfull.PhysicalAbsorber

/-! The fixed physical absorber for a circulation lift. The replacement
trails and all local switches are constructed once and work for every
subsequent balanced query. -/

namespace Overfull.V69.Palette.Absorber
open Circulation SimpleGraph Finset PhysicalPieces HostTrails SwitchAssembly CirculationPieces
open scoped Classical

variable {V C U E : Type} [Fintype V] [Fintype C] [Fintype U] [Fintype E]
variable [DecidableEq V] [DecidableEq C] (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Finset C)
variable {D : Extension U E} {t h : E → U} {β : ℕ} (H : D.Valid t h β)
variable (old : U ↪ Mark V C) (new : D.W ↪ C)

private theorem edge_in_box {Z : Type*} [DecidableEq Z] {s : Finset Z} (e : Sym2 Z)
    (h : ∀ z∈e, z∈s) : e∈clique s := by
  induction e using Sym2.inductionOn with
  | _ u v => exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨h u (Sym2.mem_mk_left _ _),h v (Sym2.mem_mk_right _ _)⟩,rfl⟩

include H new in
theorem assemble (A B : Finset V) (valid : ∀ e, Step G P (old (t e)) (old (h e)))
    (allowed : ∀ u, available A B univ (old u))
    (X : Set (Resource G C)) (F : Finset (Sym2 (V ⊕ C))) (reserve : ∀ a ∈ X, physical G a ∈ F)
    {gain missing d q l m : ℕ}
    (den : Density (host G P) (A.image Sum.inl) (B.image Sum.inl) ((univ : Finset C).image Sum.inr) gain missing)
    (degree : ∀ x, incident D x ≤ d) (initial : ∀ z, (forbiddenNeighbors F z).card≤d)
    (count : Fintype.card (U ⊕ D.W) ≤ 5*m) (hq : 0<q) (hl : 1≤l)
    (rowMiss : ∀ v, (P v)ᶜ.card≤missing) (colMiss : ∀ c, (univ.filter (fun v => c∉P v)).card≤missing)
    (maxdeg : ∀ v, G.degree v≤m)
    (space : 4*(5*m*d)/q+18*β+6+2*(d+6*(2*d+(q+β))) < gain)
    (colors : let K := 5*(2*l+2)+6; let Z := d+6*(2*d+(q+β))+K*(2*d+(q+β)+q)
      K*(5*m*d)/q+5+10*(missing+Z) < Fintype.card C)
    (walks : let K := 5*(2*l+2)+6; let Z := d+6*(2*d+(q+β))+K*(2*d+(q+β)+q)
      ∀ a∈A, ∀ b∈B, a ≠ b →
      ((2*l)*(K*(5*m*d)/q+2*(missing+Z)+10+5*(2*l+2))+(2*l+1)*Z+(2*l)*(2*l+1))*m^(2*l-1) <
        (G.finsetWalkLength (2*l+1) a b).card) :
    ∃ R : Set (Resource G C), ∃ blocked : Finset (Sym2 (V ⊕ C)),
      Disjoint R X ∧ (∀ a ∈ X ∪ R, physical G a ∈ blocked) ∧
      (∀ z, (forbiddenNeighbors blocked z).card ≤
        d+6*(2*d+(q+β))+(5*(2*l+2)+6)*(2*d+(q+β)+q)) ∧
      Decomposable (triangleSupport G) (allowedTriangle G (fun v => P v)) R ∧
      ∀ Y ⊆ X, PhysicalAbsorber.projects G t h old Y →
        Decomposable (triangleSupport G) (allowedTriangle G (fun v => P v)) (R∪Y) := by
  classical
  let rr (a : D.A) := (row H old new a).kind
  let K := 5*(2*l+2)+6
  let d₁ := d+6*(2*d+(q+β))
  let p := 2*d+(q+β)
  let Z := d₁+K*(p+q)
  have total : ∑ x, incident D x ≤ 5*m*d := by
    calc _ ≤ ∑ _x : U ⊕ D.W,d := sum_le_sum (fun x _ => degree x)
         _ ≤ _ := by simpa using Nat.mul_le_mul_right d count
  have num := (member_count D H).trans total
  have weight := (aux_frequency D).trans total
  have guard : 4*(∑ a : D.A,freq D (.inr a))/q+18*β+6+2*d₁<gain := by
    apply lt_of_le_of_lt _ space
    dsimp only [d₁]; gcongr
  obtain ⟨xs,layout,load,deg⟩ := weighted_trails (host G P) den univ rr (auxIn D) F
    (fun a _ => valid_row H old new A B univ allowed (fun _ => mem_univ _) a)
    (auxIn_small H) (fun a => (freq_aux D a).le.trans (H.frequency _))
    (fun a => freq D (.inr a)) (fun a _ => freq_pos D H _) (fun a _ => H.frequency _)
    initial (plain_endpoints H old new degree) hq guard
  choose f small footprint side using realize_piece H old new G P valid A B univ layout allowed (fun _ => mem_univ _)
  let fp (i : D.I) := (f i).paired G
  let F₁ := F ∪ usedEdges rr xs univ
  have sizes (j : D.I) : (fp j).pairs ≤ 5 := small j
  have size (j : D.I) : (fp j).pairs*(2*l+2)+(fp j).pairs+1≤K := by
    have H := Nat.mul_le_mul_right (2*l+2) (sizes j)
    have pairs := sizes j
    dsimp only [K]; omega
  have charges := switch_charges G P H old new xs f footprint degree load
  have listCount : K*(univ : Finset D.I).card/q ≤ K*(5*m*d)/q := by
    rw [card_univ]; gcongr
  have cols (j : D.I) : K*(univ : Finset D.I).card/q+(fp j).pairs+
      ((fp j).pairs*2)*(missing+Z) < Fintype.card C := by
    apply lt_of_le_of_lt _ colors
    change _ ≤ _+5+(5*2)*(missing+Z)
    gcongr <;> exact sizes j
  have walk (j : D.I) (i : Fin (fp j).pairs) :
      (2*l)*(K*(univ : Finset D.I).card/q+2*(missing+Z)+(fp j).pairs*2+(fp j).pairs*(2*l+2))*m^(2*l-1)+
      (2*l+1)*Z*m^(2*l-1)+(2*l)*(2*l+1)*m^(2*l-1) <
      (G.finsetWalkLength (2*l+1) ((fp j).ends (i,false)) ((fp j).ends (i,true))).card := by
    have left := (side j i).1
    have right := (side j ((f j).next.symm i)).2
    have ne : (fp j).ends (i,false) ≠ (fp j).ends (i,true) := by
      intro eq; exact Bool.false_ne_true (congrArg Prod.snd ((fp j).ends.injective eq))
    have W := walks _ left _ right ne
    change ((2*l)*(K*(5*m*d)/q+2*(missing+Z)+10+5*(2*l+2))+(2*l+1)*Z+(2*l)*(2*l+1))*m^(2*l-1) < _ at W
    apply lt_of_le_of_lt _ W
    rw [←Nat.add_mul,←Nat.add_mul]
    apply Nat.mul_le_mul_right
    apply Nat.add_le_add_right
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right listCount _) (Nat.mul_le_mul_right 2 (sizes j)))
      (Nat.mul_le_mul_right _ (sizes j))
  obtain ⟨S,R,packed,occ⟩ := pack G P univ fp F₁ q K p l m missing d₁ hq hl maxdeg deg rowMiss colMiss
    (fun j _ => size j) charges (fun j _ => cols j) (fun j _ => walk j)
  let aux : Set (Resource G C) := {e | physical G e∈usedEdges rr xs univ}
  have image := auxiliary_image G P layout
  have all := absorb_lifts G P (host G P) layout (fun e => s((old (t e)).physical,(old (h e)).physical))
    (part (D := D)) f footprint X aux reserve image (PhysicalAbsorber.projects G t h old)
    (fun Y _ pr => by
      obtain ⟨Q,bal,inj,proj⟩ := pr
      obtain ⟨chosen,cov⟩ := formal_cover H Q bal
      exact ⟨Q,chosen,inj,proj,cov⟩) packed
  have off : PhysicalAbsorber.projects G t h old ∅ := ⟨∅,fun _ => by simp,by simp,by simp⟩
  refine ⟨(⋃ j,R j) ∪ aux,occupied F₁ univ S,Set.disjoint_left.mpr ?_,?_,occ,?_,all⟩
  · intro x hx hX
    rcases hx with lifted | he
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp lifted
      exact (packed.localSwitch j (mem_univ _)).avoids x hj (mem_union_left _ (reserve x hX))
    · obtain ⟨i,hi,h⟩ := mem_biUnion.mp he
      exact layout.initial i hi (physical G x) (List.mem_toFinset.mp h) (reserve x hX)
  · rintro x (res|lifted|mem)
    · exact mem_union_left _ (mem_union_left _ (reserve x res))
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp lifted
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,edge_in_box (physical G x)
        ((packed.localSwitch j (mem_univ _)).located x hj)⟩)
    · exact mem_union_left _ (mem_union_right _ mem)
  · simpa only [Set.union_empty] using all ∅ (Set.empty_subset _) off

end Overfull.V69.Palette.Absorber
