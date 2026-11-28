import Overfull.FiveSuppress

/-! Numerical consequences of the native cut inequalities in the
possibly incomplete five-label support. -/

namespace Overfull.FiveSparse

open Finset ContractCircuit FiveCorners FiveActual
open scoped Classical
open private mem_bank Digon Triangle short_native actual_local_bound actual_foreign from Overfull.FiveActual
open private corner_part to_part from Overfull.FiveCorners

variable {P E : Type*} (G : Banks E P)

def busy (v u : L) := (G.bank v u).Nonempty

def block (v u w : L) := u≠w ∧ busy G v u ∧ busy G v w ∧ corner G v u w

def excludes (v u : L) := busy G v u ∧ ∀ x y, x≠u → y≠u → x≠y → busy G v x → busy G v y → corner G v x y

def forces (v u : L) := excludes G v u ∨ ∃ j, j≠u ∧ block G v u j

structure Partial : Prop where
  localBound : ∀ v p, 2*(∑ u, partMass G v u p)≤degree G v
  foreign : ∀ v u, busy G v u → uniform G u v → 2*mass G v u<degree G v
  noDigon : ∀ v u e f, e∈G.bank v u → f∈G.bank v u →
    G.part v e=G.part v f ∨ G.part u e=G.part u f
  noTriangle : ∀ v u w, v≠u → u≠w → w≠v → ∀ e∈G.bank v u, ∀ f∈G.bank u w, ∀ j∈G.bank w v,
    ¬(G.part v e≠G.part v j ∧ G.part u e≠G.part u f ∧ G.part w f≠G.part w j)

theorem not_self (v : L) : ¬busy G v v := by simp [busy,G.diag]

theorem sym_busy (v u : L) : busy G v u ↔ busy G u v := by unfold busy; rw [G.symm v u]

private theorem one_end (h : Partial G) (v u : L) : uniform G v u ∨ uniform G u v := by
  let D := ↥(G.bank v u)
  rcases CircuitReduction.constant_at_one_end (fun e : D => G.part v e.val)
    (fun e : D => G.part u e.val) (fun e f => h.noDigon v u _ _ e.property f.property) with hl | hr
  · exact Or.inl (fun e he f hf => hl ⟨e,he⟩ ⟨f,hf⟩)
  · apply Or.inr
    intro e he f hf
    rw [← G.symm v u] at he hf
    exact hr ⟨e,he⟩ ⟨f,hf⟩

private theorem part_same {v u : L} {p : P} (h : inPart G v u p) :
    partMass G v u p = mass G v u := by simp [partMass,mass,filter_eq_self.mpr h]

theorem mass_bound (h : Partial G) {v u : L} (vu : busy G v u) : 2*mass G v u ≤ degree G v := by
  rcases one_end G h v u with localH | farH
  · obtain ⟨e,he⟩ := vu
    have eq := part_same G (p := G.part v e) (fun f hf => localH f hf e he)
    have bound := h.localBound v (G.part v e)
    have le := single_le_sum (f := fun j => partMass G v j (G.part v e)) (fun _ _ => Nat.zero_le _) (mem_univ u)
    omega
  · exact (h.foreign v u vu farH).le

theorem other_neighbor (h : Partial G) {v u : L} (vu : busy G v u) : ∃ j, j≠u ∧ busy G v j := by
  by_contra! none
  have eq : degree G v=mass G v u := by
    apply sum_eq_single u
    · intro j _ ne
      exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (none _ ne))
    · simp
  have positive : 0<mass G v u := card_pos.mpr vu
  have cap := mass_bound G h vu
  omega

private theorem covered_part {v x y : L} (xy : x≠y) (hx : busy G v x) (hy : busy G v y)
    (all : ∀ a b, a≠b → busy G v a → busy G v b → corner G v a b) :
    ∃ p, ∀ j, busy G v j → inPart G v j p := by
  obtain ⟨p,px,_⟩ := all x y xy hx hy
  obtain ⟨e,he⟩ := hx
  refine ⟨p,?_⟩
  intro j hj
  by_cases eq : x=j
  · exact eq ▸ px
  · obtain ⟨q,qx,qj⟩ := all x j eq ⟨e,he⟩ hj
    exact ((qx e he).symm.trans (px e he)) ▸ qj

theorem open_pair (h : Partial G) {v u : L} (vu : busy G v u) :
    ∃ x y, x≠y ∧ busy G v x ∧ busy G v y ∧ ¬corner G v x y := by
  obtain ⟨j,ju,busyJ⟩ := other_neighbor G h vu
  by_contra! no
  obtain ⟨p,all⟩ := covered_part G ju busyJ vu no
  have copy (w : L) : partMass G v w p = mass G v w := by
    by_cases present : busy G v w
    · exact part_same G (all w present)
    · simp [partMass,mass,not_nonempty_iff_eq_empty.mp present]
  have eq : ∑ w, partMass G v w p = degree G v := sum_congr rfl (fun w _ => copy w)
  have cap := h.localBound v p
  have pos : 0<mass G v u := card_pos.mpr vu
  have le := single_le_sum (f := mass G v) (fun _ _ => Nat.zero_le _) (mem_univ u)
  change mass G v u ≤ degree G v at le
  omega

/-- If all pairs of other neighbors are blocked, the omitted class is
constant here and variable there. With only two neighbors this follows
from the two multiplicity upper bounds, even before their parts are known. -/
theorem excluded_varies (h : Partial G) {v u : L} (flag : excludes G v u) :
    uniform G v u ∧ ¬uniform G u v := by
  obtain ⟨vu,grouped⟩ := flag
  have lower : degree G v≤2*mass G v u := by
    obtain ⟨x,xu,hx⟩ := other_neighbor G h vu
    by_cases more : ∃ y, y≠u ∧ y≠x ∧ busy G v y
    · obtain ⟨y,yu,yx,hy⟩ := more
      obtain ⟨p,px,_⟩ := grouped x y xu yu yx.symm hx hy
      obtain ⟨edge,he⟩ := hx
      have whole (j) (ju : j≠u) : partMass G v j p=mass G v j := by
        by_cases present : busy G v j
        · by_cases jx : j=x
          · exact jx ▸ part_same G px
          · obtain ⟨q,qx,qj⟩ := grouped x j xu ju (Ne.symm jx) ⟨edge,he⟩ present
            exact part_same G (((qx edge he).symm.trans (px edge he)) ▸ qj)
        · simp [mass,partMass,not_nonempty_iff_eq_empty.mp present]
      have total : degree G v = mass G v u + ∑ j∈univ.erase u, mass G v j := (add_sum_erase _ _ (mem_univ u)).symm
      have rest : ∑ j∈univ.erase u, mass G v j ≤ ∑ j, partMass G v j p := by
        calc
          _ = ∑ j∈univ.erase u, partMass G v j p := sum_congr rfl (fun j hj => (whole j (mem_erase.mp hj).1).symm)
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      have cap := h.localBound v p; omega
    · have total : degree G v = mass G v u + mass G v x := by
        calc
          _ = ∑ j∈({u,x} : Finset L), mass G v j := by
            symm; apply sum_subset (subset_univ _)
            intro j _ outside
            have ne : j≠u ∧ j≠x := by simpa using outside
            exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (fun hj => more ⟨j,ne.1,ne.2,hj⟩))
          _ = _ := by simp [xu.symm]
      have cap := mass_bound G h hx; omega
  have far : ¬uniform G u v := fun eq => by have := h.foreign v u vu eq; omega
  exact ⟨(one_end G h v u).resolve_right far,far⟩

theorem forced_uniform (h : Partial G) {v u : L} (flag : forces G v u) : uniform G v u := by
  rcases flag with exc | ⟨j,_,_,_,_,p,pu,_⟩
  · exact (excluded_varies G h exc).1
  · exact fun e he f hf => (pu _ he).trans (pu _ hf).symm

theorem block_symmetric (v u w : L) : block G v u w ↔ block G v w u := by
  constructor <;> rintro ⟨ne,ha,hb,p,px,py⟩ <;> exact ⟨ne.symm,hb,ha,p,py,px⟩

theorem block_transitive {v x y z : L} (yz : y≠z) (xy : block G v x y) (xz : block G v x z) :
    block G v y z := by
  obtain ⟨_,hx,hy,ab⟩ := xy
  obtain ⟨_,_,hz,ac⟩ := xz
  obtain ⟨p,_,py,pz⟩ := corner_part G hx ab ac
  exact ⟨yz,hy,hz,p,py,pz⟩

theorem covered_triangle (h : Partial G) {v u w : L} (vu : v≠u) (uw : u≠w) (wv : w≠v)
    (hv : busy G v u) (hu : busy G u w) (hw : busy G w v) :
    block G v u w ∨ block G u v w ∨ block G w v u := by
  let D := ↥(G.bank v u)
  let B := ↥(G.bank u w)
  let C := ↥(G.bank w v)
  let ap (a : D) := G.part v a.val
  let aq (a : D) := G.part u a.val
  let bq (a : B) := G.part u a.val
  let br (a : B) := G.part w a.val
  let cr (a : C) := G.part w a.val
  let cp (a : C) := G.part v a.val
  have none := mt (CircuitReduction.triangle_iff ap aq bq br cr cp
    (fun e f => h.noDigon v u _ _ e.property f.property)
    (fun e f => h.noDigon u w _ _ e.property f.property)
    (fun e f => h.noDigon w v _ _ e.property f.property)).mpr
    (fun ⟨e,f,j,ev,eu,ew⟩ => h.noTriangle v u w vu uw wv e e.property f f.property j j.property ⟨ev,eu,ew⟩)
  have hrv := (sym_busy G u v).mpr hv
  have hru := (sym_busy G w u).mpr hu
  have hrw := (sym_busy G v w).mpr hw
  by_cases x : CircuitReduction.Blocked ap cp
  · exact Or.inl ⟨uw,hv,hrw,to_part G hv hrw (by intro a b; exact x a ⟨b.val,by rw [G.symm w v]; exact b.property⟩)⟩
  by_cases y : CircuitReduction.Blocked aq bq
  · exact Or.inr (Or.inl ⟨wv.symm,hrv,hu,to_part G hrv hu (by intro a b; exact y ⟨a.val,by rw [G.symm v u]; exact a.property⟩ b)⟩)
  have z : CircuitReduction.Blocked br cr := by_contra fun hz => none ⟨x,y,hz⟩
  exact Or.inr (Or.inr ⟨vu,hw,hru,to_part G hw hru (by intro a b; exact (z ⟨b.val,by rw [G.symm u w]; exact b.property⟩ a).symm)⟩)

end Overfull.FiveSparse
