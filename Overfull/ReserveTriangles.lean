import Overfull.RandomReserve
import Overfull.CirculationAsymptotics

/-! Enlarging the preliminary reservoir into edge-disjoint allowed triangles.
The reservoir keeps all the two-edge completions and has controlled degree. -/

namespace Overfull.Reserve
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def atVertex (S : Finset (Sym2 V)) (v : V) := S.filter (fun e => v∈e)

omit [Fintype V] in
private theorem with_end_card (S : Finset (Sym2 V)) (v : V) :
    ((S.biUnion Sym2.toFinset).filter (fun z => s(v,z) ∈ S)).card ≤ (atVertex S v).card := by
  classical
  let f (z : V) := s(v,z)
  have inj : Function.Injective f := by
    intro a b eq
    rcases Sym2.eq_iff.mp eq with same | swapped
    · exact same.2
    · exact swapped.2.trans swapped.1
  rw [← card_image_of_injective _ inj]
  apply card_le_card
  rintro _ he
  obtain ⟨z,hz,rfl⟩ := mem_image.mp he
  exact mem_filter.mpr ⟨(mem_filter.mp hz).2,Sym2.mem_mk_left _ _⟩

def neighborsIn (S : Finset (Sym2 V)) (v : V) :=
  (S.biUnion Sym2.toFinset).filter (fun z => s(v,z) ∈ S)

omit [Fintype V] in
theorem blocked_tips {S : Finset (Sym2 V)} {r : ℕ} (deg : ∀ v, (atVertex S v).card≤r)
    (e : Sym2 V) (choices : Finset V) :
    choices.card ≤ (choices.filter (fun z => Disjoint (sides Sym2.toFinset e z) S)).card+2*r := by
  classical
  let avoid := e.toFinset.biUnion (neighborsIn S)
  have two : e.toFinset.card ≤ 2 := by
    induction e using Sym2.inductionOn with
    | _ a b => rw [Sym2.toFinset_mk_eq]; simpa using card_insert_le a {b}
  have card : avoid.card ≤ 2*r := (card_biUnion_le_card_mul _ _ r
    (fun v _ => (with_end_card S v).trans (deg v))).trans (Nat.mul_le_mul_right r two)
  have sub : choices ⊆ choices.filter (fun z => Disjoint (sides Sym2.toFinset e z) S) ∪ avoid := by
    intro z hz
    by_cases h : Disjoint (sides Sym2.toFinset e z) S
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
    · obtain ⟨a,ha,hs⟩ := not_disjoint_iff.mp h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr
        ⟨mem_biUnion.mpr ⟨_,hs,Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)⟩,hs⟩⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card _))

def triangleAt (tip : Sym2 V → V) (e : Sym2 V) :=
  insert e (sides Sym2.toFinset e (tip e))

omit [Fintype V] in
private theorem incidence_le (e : Sym2 V) (z v : V) :
    (atVertex (insert e (sides Sym2.toFinset e z)) v).card ≤ 3 := by
  have h : (sides Sym2.toFinset e z).card ≤ 2 := by
    apply card_image_le.trans
    induction e using Sym2.inductionOn with
    | _ a b => rw [Sym2.toFinset_mk_eq]; simpa using card_insert_le a {b}
  exact (card_filter_le _ _).trans ((card_insert_le _ _).trans (Nat.add_le_add_right h 1))

omit [Fintype V] in
theorem reserve_degree (S : Finset (Sym2 V)) (tip : Sym2 V → V) (r q : ℕ)
    (deg : ∀ v, (atVertex S v).card≤r) (cap : ∀ v, (S.filter (fun e => tip e=v)).card≤q) (v : V) :
    (atVertex (S.biUnion (triangleAt tip)) v).card ≤ 3*(r+q) := by
  let I := atVertex S v ∪ S.filter (fun e => tip e=v)
  have sub : atVertex (S.biUnion (triangleAt tip)) v ⊆ I.biUnion (fun e => atVertex (triangleAt tip e) v) := by
    intro f hf
    obtain ⟨hf,hv⟩ := mem_filter.mp hf
    obtain ⟨e,he,inside⟩ := mem_biUnion.mp hf
    refine mem_biUnion.mpr ⟨e,?_,mem_filter.mpr ⟨inside,hv⟩⟩
    rcases mem_insert.mp inside with rfl|pair
    · exact mem_union_left _ (mem_filter.mpr ⟨he,hv⟩)
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp pair
      rcases Sym2.mem_iff.mp hv with rfl|rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨he,Sym2.mem_toFinset.mp hu⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨he,rfl⟩)
  apply (card_le_card sub).trans
  apply (card_biUnion_le_card_mul _ _ 3 (fun e _ => incidence_le e _ v)).trans
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left 3 ((card_union_le _ _).trans (Nat.add_le_add (deg v) (cap v)))

theorem total_edges_le (S : Finset (Sym2 V)) (r : ℕ) (deg : ∀ v, (atVertex S v).card≤r) :
    S.card ≤ Fintype.card V*r := by
  have sub : S ⊆ univ.biUnion (atVertex S) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ v w => exact mem_biUnion.mpr ⟨v,mem_univ _,mem_filter.mpr ⟨he,Sym2.mem_mk_left _ _⟩⟩
  simpa only [card_univ] using (card_le_card sub).trans (card_biUnion_le_card_mul _ _ r (fun v _ => deg v))

/-- Cover every preliminary reserve edge once, within the prescribed
triangle system. The reserve produced here has a known integral decomposition. -/
theorem enlarge (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset (Sym2 V))
    (tips : Sym2 V → Finset V) (r q : ℕ) (hq : 0<q) (sub : S ⊆ G.edgeFinset)
    (deg : ∀ v, (atVertex S v).card≤r)
    (legal : ∀ e ∈ G.edgeFinset, ∀ z ∈ tips e, z∉e.toFinset ∧ sides Sym2.toFinset e z ⊆ G.edgeFinset)
    (room : ∀ e ∈ S, S.card/q+4*r+4*q < (tips e).card) :
    ∃ tip : Sym2 V → V, (∀ e ∈ S, tip e ∈ tips e ∧ (triangleAt tip e).card=3) ∧
      (S : Set (Sym2 V)).PairwiseDisjoint (triangleAt tip) ∧ S ⊆ S.biUnion (triangleAt tip) ∧
      S.biUnion (triangleAt tip) ⊆ G.edgeFinset ∧
      ∀ v, (atVertex (S.biUnion (triangleAt tip)) v).card ≤ 3*(r+q) := by
  classical
  let C (e : Sym2 V) := (tips e).filter (fun z => Disjoint (sides Sym2.toFinset e z) S)
  have candidates (e : Sym2 V) (he : e∈S) : S.card / q+2*(r+2*q)<(C e).card := by
    have h := blocked_tips deg e (tips e)
    have hr := room e he
    change (tips e).card≤(C e).card+2*r at h
    omega
  have simple e (he : e∈S) := G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp (sub he))
  obtain ⟨tip,selected,cap,apart⟩ := pack_from_reserve S (G.edgeFinset \ S) C r q hq
    disjoint_sdiff_self_right simple (fun v => by simpa [atVertex] using deg v) (by
      intro e he z hz
      obtain ⟨hz,apart⟩ := mem_filter.mp hz
      obtain ⟨outside,host⟩ := legal e (sub he) z hz
      exact ⟨outside,fun x hx => mem_sdiff.mpr ⟨host hx,disjoint_left.mp apart hx⟩⟩) candidates
  refine ⟨tip,fun e he => ⟨(mem_filter.mp (selected e he).1).1,(selected e he).2.2.2⟩,apart,?_,?_,reserve_degree S tip r q deg cap⟩
  · intro e he
    exact mem_biUnion.mpr ⟨e,he,mem_insert_self _ _⟩
  · intro f hf
    obtain ⟨e,he,inside⟩ := mem_biUnion.mp hf
    rcases mem_insert.mp inside with rfl|h
    · exact sub he
    · exact (mem_sdiff.mp ((selected e he).2.2.1 h)).1

end Overfull.Reserve
