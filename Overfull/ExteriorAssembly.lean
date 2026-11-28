import Overfull.NativeBalance
import Overfull.ExteriorEstimate
import Overfull.ReturnBalance

/-! The signed exterior step in both main reductions. The construction
inserts the missing same-shore edges, balances the completed graph, and
returns to the original graph with palettes defined before leaf deletion. -/

namespace Overfull.GeneralAssembly
open Finset SimpleGraph Partition KempeSelection PaletteBounds
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m h b : ℝ} {L : ℕ} (p : BasePartition G m h b L)

private theorem edges_of_core (i : Component p) (u v : V) :
    (∃ e : (finiteCore p i).edgeSet, ((insertCore p i).toLineGraphEmbedding e).val=s(u,v)) ↔
    ∃ x y, (finiteCore p i).Adj x y ∧ insertCore p i x=u ∧ insertCore p i y=v := by
  constructor
  · rintro ⟨⟨e,he⟩,eq⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      change s(insertCore p i x,insertCore p i y)=s(u,v) at eq
      rcases Sym2.eq_iff.mp eq with ⟨hx,hy⟩|⟨hx,hy⟩
      · exact ⟨x,y,he,hx,hy⟩
      · exact ⟨y,x,(show (finiteCore p i).Adj x y from he).symm,hy,hx⟩
  · rintro ⟨x,y,adj,rfl,rfl⟩
    exact ⟨⟨s(x,y),adj⟩,rfl⟩

theorem outside_native (e : G.edgeSet) :
    (∃ a, (Copy.ofLE _ _ (native_le p)).toLineGraphEmbedding a=e) ↔
    ¬∃ i a, (insertCore p i).toLineGraphEmbedding a=e := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    constructor
    · rintro ⟨a,eq⟩ ⟨i,x,ex⟩
      have raw' := congrArg Subtype.val eq
      change a.val.map id=s(u,v) at raw'
      have raw : a.val=s(u,v) := by simpa using raw'
      have ext : (nativeExterior p).Adj u v := (nativeExterior p).mem_edgeSet.mp (raw ▸ a.property)
      exact ext.2 ⟨i,(edges_of_core p i u v).mp ⟨x,congrArg Subtype.val ex⟩⟩
    · intro no
      have ok : (nativeExterior p).Adj u v := by
        refine ⟨he,?_⟩
        rintro ⟨i,inside⟩
        obtain ⟨x,eq⟩ := (edges_of_core p i u v).mpr inside
        exact no ⟨i,x,Subtype.ext eq⟩
      exact ⟨⟨s(u,v),ok⟩,rfl⟩

private theorem bundle_exterior {α η : ℝ} {M D : ℕ} (prep : Prepared G α η b L M D)
    (g : (nativeCompleted prep.partition).lineGraph.Coloring (Fin G.maxDegree))
    (even : ∀ i c, Even ((coreOrder prep.partition i:ℤ) - covered g (corePoints prep.partition i) univ c))
    (sign : ∀ W c, partScore g c (completedTag prep.partition) (some (some (.inr W)))
      (completedSide prep.partition)=nativeTarget prep.partition W)
    (budget : ∀ c, ((colorClass g c).card:ℝ) ≤ 6*prep.h+5) : Nonempty (BalancedExterior prep) := by
  let p := prep.partition
  let orig : (nativeExterior p).Copy (nativeCompleted p) :=
    ⟨⟨Sum.inl,fun {_ _} adj => adj⟩,Sum.inl_injective⟩
  let row (i : Component p) (x : Fin (coreOrder p i)) := missingColors (nativeCompleted p) g (corePoints p i x)
  refine ⟨⟨nativeExterior p,native_le p,outside_native p,g.comp orig.toLineGraphEmbedding.toHom,
    row,?_,?_,?_⟩⟩
  · intro i x a atX hc
    have miss := (mem_missingColors _ g (corePoints p i x) _).mp hc
    apply miss
    let e := orig.toLineGraphEmbedding a
    have mem : corePoints p i x ∈ e.val := Sym2.mem_map.mpr ⟨_,atX,rfl⟩
    exact ⟨⟨e.val,e.property,mem⟩,rfl⟩
  · intro i x
    change (missingColors (nativeCompleted p) g (corePoints p i x)).card=_
    rw [card_missingColors]
    have eq := completed_degree_inside p i x
    change G.maxDegree - (nativeCompleted p).degree (.inl (insertCore p i x)) = (finiteCore p i).degree x
    omega
  · intro i
    have bound (S : Finset (Fin (coreOrder p i))) (c : Fin G.maxDegree) :
        ((S.card - CoreShape.requests (row i) S c : ℕ) : ℝ) ≤ 12*prep.h+10 := by
      have eq := requested_add_covered g (corePoints p i) S c
      change CoreShape.requests (row i) S c + covered g (corePoints p i) S c=S.card at eq
      rw [show S.card-CoreShape.requests (row i) S c=covered g (corePoints p i) S c by omega]
      have cap : (covered g (corePoints p i) S c:ℝ) ≤ 2*(colorClass g c).card := by
        exact_mod_cast covered_le_twice_class g (corePoints p i) S c
      linarith only [cap,budget c]
    cases i with
    | inl W =>
      intro c
      have eq := requested_add_covered g (corePoints p (.inl W)) univ c
      change CoreShape.requests (row (.inl W)) univ c + _ = _ at eq
      rw [card_univ,Fintype.card_fin] at eq
      obtain ⟨r,hr⟩ := even (.inl W) c
      change (coreOrder p (.inl W):ℤ)-covered g (corePoints p (.inl W)) univ c=r+r at hr
      change CoreShape.requests (row (.inl W)) univ c + covered g (corePoints p (.inl W)) univ c
        = coreOrder p (.inl W) at eq
      refine ⟨⟨r.toNat,?_⟩,?_⟩
      · change CoreShape.requests (row (.inl W)) univ c = r.toNat+r.toNat
        omega
      simpa only [card_univ] using bound univ c
    | inr W =>
      intro c
      have eq := (native_score p g W c).symm.trans (sign W c)
      exact ⟨equal_requests_of_signed_cover g (corePoints p (.inr W)) _ _ c eq,bound _ c,bound _ c⟩

/-- The complete interior-balancing input used for the critical graph in
both the general and regular arguments. -/
theorem signed_exterior_step : SignedExteriorStep := by
  intro n G _ α η b L M D prep _ ha hd f even
  let p := prep.partition
  obtain ⟨g,keep⟩ := extend_native prep ha hd f
  have missing := even_missing_after p f g keep even
  let U := univ.filter (fun v => completedTag p v=none)
  let emb : p.bipartite ↪ Option (Component p) := ⟨fun W => some (.inr W),fun _ _ eq => Sum.inr.inj (Option.some.inj eq)⟩
  let signed := (univ : Finset p.bipartite).map emb
  let goal : Option (Component p) → ℤ
    | some (.inr W) => nativeTarget p W
    | _ => 0
  have signedData (W : p.bipartite) := native_target_data p g W (missing (.inr W))
  obtain ⟨g',_,par,exactAt,spread⟩ := manuscript_signed_balancing g U (completedTag p)
    (fun v => by simp [U]) (completedSide p) signed goal
    (fun v hv => native_saturated p g (mem_filter.mp hv).2)
    (original_common p g missing)
    (by intro l hl; obtain ⟨W,_,rfl⟩ := mem_map.mp hl; exact (signedData W).1)
    (by intro l hl; obtain ⟨W,_,rfl⟩ := mem_map.mp hl; exact (signedData W).2)
  have size : Fintype.card (Option (Component p))+signed.card ≤ 5 := by
    have four := prep.four
    change p.ordinary.card+2*p.bipartite.card≤4 at four
    simp only [signed,card_map,card_univ,Fintype.card_option,Component,Fintype.card_sum,Fintype.card_coe]
    omega
  have budget := native_class_budget prep g' hd (fun c j =>
    (spread c j).trans (Nat.add_le_add_left size _))
  apply bundle_exterior prep g' _ (fun W c => exactAt _ (mem_map.mpr ⟨W,mem_univ _,rfl⟩) c) budget
  intro i c
  obtain ⟨u,hu⟩ := missing i c
  obtain ⟨v,hv⟩ := par (some i) c
  rw [native_plain,native_plain] at hv
  change (covered g' (corePoints p i) univ c:ℤ) - covered g (corePoints p i) univ c = v+v at hv
  change Even ((coreOrder p i:ℤ)-covered g' (corePoints p i) univ c)
  exact ⟨u-v,by omega⟩

/-- Theorem 1.1 now needs only the critical average-degree estimate, the
boundary colouring theorem, and the prescribed-palette theorem. -/
theorem general_of_boundary_palette (cao : CaoChen) (boundary : BoundaryColoringTheorem)
    (palette : PrescribedPaletteTheorem) : GeneralCharacterization :=
  general_of_boundary_palette_balancing cao boundary palette signed_exterior_step

end Overfull.GeneralAssembly

namespace Overfull.RegularAssembly
open GeneralAssembly

/-- Theorem 1.3 now needs only the critical average-degree estimate, the
ambient boundary theorem, and the prescribed-palette theorem. -/
theorem regular_of_ambient_palette (cao : CaoChen) (ambient : AmbientBoundaryTheorem)
    (palette : PrescribedPaletteTheorem) : RegularCharacterization :=
  regular_of_ambient_palette_exterior cao ambient palette signed_exterior_step

end Overfull.RegularAssembly
