import Overfull.Statements
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! The factored even-order graph and its odd-order deletion used at each
replacement vertex in the two sharpness constructions. -/

namespace Overfull.ReplacementGadget

open Finset SimpleGraph

abbrev Core (k : ℕ) := ZMod (2*k+1)
abbrev Vertex (k : ℕ) := Option (Core k)

private def half (k : ℕ) : Core k := (k : Core k)+1

private theorem double_half (k : ℕ) : 2 * half k = 1 := by
  have h := ZMod.natCast_self (2*k+1)
  push_cast at h
  unfold half
  linear_combination h

/-- The finite vertices rotate around the midpoint of each pair. -/
def middle {k : ℕ} (x y : Core k) : Core k := half k * (x+y)

private theorem double_middle {k : ℕ} (x y : Core k) : 2 * middle x y = x+y := by
  rw [middle,← mul_assoc,double_half,one_mul]

private theorem middle_reflect {k : ℕ} (x i : Core k) : middle x (2*i-x) = i := by
  unfold middle
  calc
    _ = (2 * half k)*i := by ring
    _ = i := by rw [double_half,one_mul]

private theorem middle_diag {k : ℕ} (x : Core k) : middle x x = x := by
  simpa only [show 2*x-x=x by ring] using middle_reflect x x

def round {k : ℕ} : Vertex k → Vertex k → Core k
  | none, none => 0
  | none, some y => y
  | some x, none => x
  | some x, some y => middle x y

private theorem symmetric {k : ℕ} (x y : Vertex k) : round x y = round y x := by
  cases x <;> cases y <;> simp [round,middle,add_comm]

/-- The opposite endpoint in the perfect matching of round i. -/
def mate {k : ℕ} (i : Core k) : Vertex k → Vertex k
  | none => some i
  | some x => if x=i then none else some (2*i-x)

theorem round_mate {k : ℕ} (i : Core k) (v : Vertex k) : round v (mate i v) = i := by
  cases v with
  | none => rfl
  | some x =>
    by_cases eq : x=i
    · simp [mate,round,eq]
    · simp [mate,round,eq,middle_reflect]

theorem mate_ne {k : ℕ} (i : Core k) (v : Vertex k) : mate i v ≠ v := by
  cases v with
  | none => simp [mate]
  | some x =>
    by_cases h : x=i
    · simp [mate,h]
    · intro eq
      have same := round_mate i (some x)
      rw [eq] at same
      exact h ((middle_diag x).symm.trans same)

theorem mate_round {k : ℕ} {x y : Vertex k} (hne : x ≠ y) : mate (round x y) x = y := by
  cases x with
  | none => cases y with
    | none => contradiction
    | some y => rfl
  | some x => cases y with
    | none => simp [round,mate]
    | some y =>
      have diff : x ≠ middle x y := by
        intro e
        have eq := double_middle x y
        rw [← e] at eq
        exact hne (congrArg some (by linear_combination eq : x=y))
      simp [round,mate,diff]
      linear_combination double_middle x y

/-- Any collection of rounds defines an actual spanning simple graph. -/
def graph {k : ℕ} (P : Finset (Core k)) : SimpleGraph (Vertex k) where
  Adj x y := x ≠ y ∧ round x y ∈ P
  symm.symm _ _ h := ⟨h.1.symm,symmetric .. ▸ h.2⟩
  loopless.irrefl _ h := h.1 rfl

instance {k : ℕ} (P : Finset (Core k)) : DecidableRel (graph P).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

def neighborRounds {k : ℕ} (P : Finset (Core k)) (x : Vertex k) :
    (graph P).neighborSet x ≃ P where
  toFun y := ⟨round x y.val,y.property.2⟩
  invFun i := ⟨mate i.val x,(mate_ne _ _).symm, by simpa only [round_mate] using i.property⟩
  left_inv y := Subtype.ext (mate_round y.property.1)
  right_inv i := Subtype.ext (round_mate _ _)

theorem regular {k : ℕ} (P : Finset (Core k)) : (graph P).IsRegularOfDegree P.card := by
  intro v
  simpa only [SimpleGraph.card_neighborSet_eq_degree, Fintype.card_coe] using
    Fintype.card_congr (neighborRounds P v)

def edgeRound {k : ℕ} : Sym2 (Vertex k) → Core k := Sym2.lift ⟨round,symmetric⟩

private theorem edge_mem {k : ℕ} (P : Finset (Core k)) (e : (graph P).edgeSet) : edgeRound e.val ∈ P := by
  rcases e with ⟨a,h⟩
  induction a using Sym2.inductionOn with
  | _ x y => exact (show (graph P).Adj x y from h).2

def coloring {k : ℕ} (P : Finset (Core k)) : (graph P).lineGraph.Coloring P :=
  SimpleGraph.Coloring.mk (fun e => ⟨edgeRound e.val,edge_mem P e⟩) (by
    rintro ⟨e,he⟩ ⟨f,hf⟩ adj same
    obtain ⟨ne,x,hx,hx'⟩ := lineGraph_adj_iff_exists.mp adj
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
    obtain ⟨z,rfl⟩ := Sym2.mem_iff_exists.mp hx'
    have hy : (graph P).Adj x y := he
    have hz : (graph P).Adj x z := hf
    have eq : round x y = round x z := congrArg Subtype.val same
    have yz := (mate_round hy.1).symm.trans ((congrArg (fun i => mate i x) eq).trans (mate_round hz.1))
    subst z
    exact ne rfl)

theorem factorization {k : ℕ} (P : Finset (Core k)) : OneFactorization (graph P) P.card := by
  apply (oneFactorization_iff_colorable_of_regular (graph P) (regular P)).mpr
  exact ⟨(graph P).lineGraph.recolorOfEquiv (Fintype.equivFinOfCardEq (Fintype.card_coe P)) (coloring P)⟩

theorem all_complete (k : ℕ) : graph (univ : Finset (Core k)) = ⊤ := by
  ext x y
  simp [graph]

theorem all_but_one {k : ℕ} (i : Core k) :
    graph (univ.erase i) = (⊤ : SimpleGraph (Vertex k)) \ graph {i} := by
  ext x y
  simp [graph]
  tauto

theorem single_perfect {k : ℕ} (i : Core k) :
    ∀ x, ∃! y, (graph {i}).Adj x y := by
  intro x
  refine ⟨mate i x,⟨(mate_ne _ _).symm,mem_singleton.mpr (round_mate _ _)⟩,?_⟩
  intro y hy
  have h : (graph {i}).Adj x y := hy
  have eq := mem_singleton.mp h.2
  exact (mate_round h.1).symm.trans (congrArg (fun j => mate j x) eq)

def palette (d : ℕ) : Finset (Core (d/2)) := if Even d then univ.erase 0 else univ

theorem palette_card (d : ℕ) : (palette d).card = d := by
  by_cases e : Even d
  · simp [palette,e,card_erase_of_mem,Core,ZMod.card]
    rw [Nat.even_iff] at e
    omega
  · simp [palette,e,Core,ZMod.card]
    rw [Nat.even_iff] at e
    omega

abbrev gadget (d : ℕ) := graph (palette d)

theorem gadget_regular (d : ℕ) : (gadget d).IsRegularOfDegree d := by
  simpa only [palette_card,gadget] using regular (palette d)

theorem gadget_factored (d : ℕ) : OneFactorization (gadget d) d := by
  simpa only [palette_card,gadget] using factorization (palette d)

def punctured {k : ℕ} (P : Finset (Core k)) : SimpleGraph (Core k) := (graph P).comap some

instance {k : ℕ} (P : Finset (Core k)) : DecidableRel (punctured P).Adj :=
  fun x y => inferInstanceAs (Decidable ((graph P).Adj (some x) (some y)))

theorem punctured_order (d : ℕ) : Fintype.card (Core (d/2)) = 2*(d/2)+1 := ZMod.card _

theorem gadget_order (d : ℕ) : Fintype.card (Vertex (d/2)) = 2*(d/2)+2 := by
  rw [Fintype.card_option,ZMod.card]

theorem punctured_adj {k : ℕ} (P : Finset (Core k)) (x y : Core k) :
    (punctured P).Adj x y ↔ x ≠ y ∧ middle x y ∈ P := by
  change (some x ≠ some y ∧ middle x y ∈ P) ↔ _
  simp

theorem exposed {k : ℕ} (i x : Core k) :
    (¬ ∃ y, (punctured {i}).Adj x y) ↔ x = i := by
  constructor
  · intro missing
    by_contra hn
    have ne := mate_ne i (some x)
    simp [mate,hn] at ne
    exact missing ⟨2*i-x,(punctured_adj _ _ _).mpr
      ⟨Ne.symm ne,mem_singleton.mpr (middle_reflect _ _)⟩⟩
  · intro eq
    subst x
    rintro ⟨y,hy⟩
    obtain ⟨hne,e⟩ := (punctured_adj _ _ _).mp hy
    have h := double_middle i y
    rw [mem_singleton.mp e] at h
    exact hne (by linear_combination h)

theorem unique_internal_mate {k : ℕ} (i x : Core k) (hx : x ≠ i) :
    ∃! y, (punctured {i}).Adj x y := by
  have ne := mate_ne i (some x)
  simp [mate,hx] at ne
  refine ⟨2*i-x,(punctured_adj _ _ _).mpr ⟨Ne.symm ne,mem_singleton.mpr (middle_reflect _ _)⟩,?_⟩
  intro y hy
  have eq := mem_singleton.mp ((punctured_adj _ _ _).mp hy).2
  have h := double_middle x y
  rw [eq] at h
  linear_combination -h

theorem ports {k : ℕ} (P : Finset (Core k)) (x : Core k) : (graph P).Adj none (some x) ↔ x ∈ P := by
  simp [graph,round]

/-- Deleting the distinguished vertex is exactly the graph on the rotation indices. -/
def deletionIso {k : ℕ} (P : Finset (Core k)) :
    punctured P ≃g (graph P).induce {x | x ≠ none} where
  toFun x := ⟨some x,by simp⟩
  invFun x := x.val.getD 0
  left_inv _ := rfl
  right_inv := by rintro ⟨x,hx⟩; cases x with
    | none => exact (hx rfl).elim
    | some x => rfl
  map_rel_iff' := by intros; rfl

theorem punctured_degree {k : ℕ} (P : Finset (Core k)) (x : Core k) :
    (punctured P).degree x = (P.erase x).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply card_bij (fun y _ => middle x y)
  · intro y hy
    obtain ⟨diff,mem⟩ := (punctured_adj _ _ _).mp (((punctured P).mem_neighborFinset _ _).mp hy)
    apply mem_erase.mpr
    refine ⟨?_,mem⟩
    intro eq
    have h := double_middle x y
    rw [eq] at h
    exact diff (by linear_combination h)
  · intro y _ z _ eq
    linear_combination -double_middle x y + double_middle x z + 2*eq
  · intro i hi
    obtain ⟨hn,mem⟩ := mem_erase.mp hi
    obtain ⟨y,hy,_⟩ := unique_internal_mate i x (Ne.symm hn)
    obtain ⟨diff,eq⟩ := (punctured_adj _ _ _).mp hy
    have mid := mem_singleton.mp eq
    exact ⟨y,((punctured P).mem_neighborFinset _ _).mpr ((punctured_adj _ _ _).mpr ⟨diff,mid ▸ mem⟩),mid⟩

theorem punctured_connected (d : ℕ) : (punctured (palette d)).Connected := by
  have hub (x : Core (d/2)) : (punctured (palette d)).Reachable 0 x := by
    by_cases eq : x = 0
    · subst x; rfl
    apply SimpleGraph.Adj.reachable <| (punctured_adj _ _ _).mpr ⟨Ne.symm eq,?_⟩
    have mid : middle 0 x ≠ 0 := by
      intro h
      have sum := double_middle 0 x
      rw [h] at sum
      exact eq (by simpa using sum.symm)
    by_cases even : Even d <;> simp [palette,even,mid]
  exact ⟨fun x y => (hub x).symm.trans (hub y)⟩

end Overfull.ReplacementGadget
