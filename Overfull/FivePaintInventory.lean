import Overfull.FivePreparedPairs
import Overfull.FiveFinalBanks
import Overfull.FiveSinglePainting

/-! Paint the complete selected inventory on the original indexed
circuits in each of the three possible pairing cases. -/

namespace Overfull.BoundaryAugment

open Finset ContractCircuit ColorCircuits FiveCorners FiveInventory
open scoped Classical

variable {P E : Type} [Fintype E] {d : ℕ} (A : System L P E)

theorem paint_inventory (r : Option Bool) (pin : Kind r→Bool→L) (tag : E→Fin d)
    (K keep lost : Finset (Fin d)) (sub : keep⊆K) (few : lost.card≤31)
    (cs : List (Circuit (system A pin d))) (final : bag (system A pin d) cs=
      ∑ c∈K,(classEdges (T:=Kind r) (realClass univ tag c) c).val)
    (intact : ∀ c∈keep\lost,∀ u v : Kind r,u≠v → ∀ i : Fin cs.length,
      (.inr (u,c) : AuxEdge E (Kind r) d)∈(cs.get i).edges → ∀ j : Fin d,(.inr (v,j) : AuxEdge E (Kind r) d)∉(cs.get i).edges)
    (b : ℕ)
    (degree : ∀ p,(((univ.filter (fun e=>tag e∈K)).map (Function.Embedding.inl : E ↪ AuxEdge E (Kind r) d)).filter
      (Hits (system A pin d) p)).card≤b) (room : 20*b+31<keep.card) :
    let ink := (univ.filter (fun e=>tag e∈K)).map (Function.Embedding.inl : E ↪ AuxEdge E (Kind r) d)
    ∃ (paint : Fin cs.length→K) (edgeColor : ink→K),Realizes (system A pin d) ink cs.get paint edgeColor ∧
      ∀ t : Kind r,Function.Bijective (fun i : typeSet A pin cs.get t=>paint i.val) := by
  classical
  let ink := (univ.filter (fun e=>tag e∈K)).map (Function.Embedding.inl : E ↪ AuxEdge E (Kind r) d)
  obtain ⟨unique,physical,types,_,belongs⟩ := final_owners A pin univ tag K cs final
  have cover (e) (he : e∈ink) : ∃ i,e∈(cs.get i).edges := by
    obtain ⟨x,hx,same⟩ := mem_map.mp he
    change x∈univ.filter (fun z => tag z∈K) at hx
    obtain ⟨i,hi,_⟩ := (physical x).mp ⟨mem_univ _,(mem_filter.mp hx).2⟩
    exact ⟨i,same ▸ hi⟩
  have counts (t : Kind r) : (typeSet A pin cs.get t).card=Fintype.card K := by
    obtain ⟨chart,_⟩ := bank_bijection A pin cs.get K t (types t) (fun i c=>belongs i t c)
    simpa using (Fintype.card_congr chart).symm
  have total : 10*b<Fintype.card K := by
    have hs := card_le_card sub
    rw [Fintype.card_coe]
    omega
  have long (a b' : Kind r) (ne : a≠b') :
      16*b≤(typeSet A pin cs.get a \ typeSet A pin cs.get b').card := by
    have eq := intact_count A pin cs.get (K:=K) (R:=keep) (removed:=lost) sub (a:=a) (b:=b')
      (types a) (fun i c=>belongs i a c) (fun c hc=>intact c hc a b' ne)
    apply (show ∀ q : ℕ,keep.card≤q+lost.card → 16*b≤q from by omega)
    convert eq using 2
    apply congrArg Finset.card
    ext j
    simp only [mem_sdiff]
  have marked (i : Fin cs.length) (t : Kind r) (hit : i∈typeSet A pin cs.get t) :
      ∃ e∈(cs.get i).edges,e∉ink := by
    obtain ⟨c,hc⟩ := (mem_filter.mp hit).2
    exact ⟨.inr (t,c),hc,by simp [ink]⟩
  rcases r with _|(_|_)
  · obtain ⟨paint,color,works⟩ := paint_zero (C:=K) (system A pin d) _ cs.get cover unique (by simp) b degree total
    exact ⟨paint,color,works,fun t=>nomatch t⟩
  · obtain ⟨paint,color,works,once⟩ := paint_one (C:=K) (system A pin d) _ cs.get _ (counts ())
      cover unique (by simp) b degree total
    exact ⟨paint,color,works,fun t=>by cases t;exact once⟩
  · let S := typeSet A pin cs.get false
    let T := typeSet A pin cs.get true
    have extra (i) (hi : i∈S∪T) : ∃ e∈(cs.get i).edges,e∉ink :=
      (mem_union.mp hi).elim (marked i false) (marked i true)
    obtain ⟨paint,color,works,left,right⟩ := paint_marked_two (C:=K) S T (system A pin d)
      _ cs.get cover unique (by simp) extra b degree (counts false) (counts true) (long false true Bool.false_ne_true) total
    exact ⟨paint,color,works,fun t=>by cases t;exact left;exact right⟩

end Overfull.BoundaryAugment
