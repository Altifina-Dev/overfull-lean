import Overfull.PhysicalUniform
import Overfull.Completion

/-! Translate both palette core shapes into the quantitative host conditions
of the universal physical absorber. -/
namespace Overfull.PhysicalAbsorber
open SimpleGraph Finset PhysicalPieces CirculationPieces
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {d : ℕ} (P : V → Finset (Fin d))

private theorem reverse_count (n : ℕ) (v w : V) :
    (G.finsetWalkLength n v w).card=(G.finsetWalkLength n w v).card := by
  let rev {x y : V} (z : G.finsetWalkLength n x y) : G.finsetWalkLength n y x :=
    ⟨z.val.reverse,mem_finsetWalkLength_iff.mpr (by simpa using mem_finsetWalkLength_iff.mp z.property)⟩
  let e : G.finsetWalkLength n v w ≃ G.finsetWalkLength n w v :=
    ⟨rev,rev,fun p => Subtype.ext (by simp [rev]),fun p => Subtype.ext (by simp [rev])⟩
  simpa only [Fintype.card_coe] using Fintype.card_congr e

omit [Fintype V] in
private theorem missing_eq (S : Finset V) (c : Fin d) :
    (S.filter (fun v => c∉P v)).card=S.card-CoreShape.requests P S c := by
  have S' : S.filter (fun v => c∉P v)=S \ S.filter (fun v => c∈P v) := by
    ext v
    simp only [mem_filter,mem_sdiff]
    tauto
  rw [S',card_sdiff,inter_eq_left.mpr (filter_subset _ _)]
  rfl

def leftShore : CoreShape V → Finset V
  | .ordinary => univ
  | .bipartite A _ => A

def rightShore : CoreShape V → Finset V
  | .ordinary => univ
  | .bipartite _ B => B

/-- The physical order and gains use the true manuscript normalization
(maximum shore size in the bipartite case). -/
structure Frame (s : CoreShape V) (b η : ℝ) (l : ℕ) (gain h : ℕ) : Prop where
  colors : b*s.size≤(d:ℝ)
  gain_big : b*s.size≤gain
  h_small : (h:ℝ)≤2*η*s.size
  row : ∀ v, (P v)ᶜ.card≤h
  column : ∀ c, (univ.filter (fun v => c∉P v)).card≤h
  maxdeg : ∀ v, G.degree v≤s.size
  walks : ∀ a∈leftShore s, ∀ v∈rightShore s, a≠v →
    b*(s.size:ℝ)^(2*l)≤((G.finsetWalkLength (2*l+1) a v).card:ℝ)
  den : HostTrails.Density (host G P) ((leftShore s).image Sum.inl) ((rightShore s).image Sum.inl)
    ((univ : Finset (Fin d)).image Sum.inr) gain h
  order : Fintype.card V≤2*s.size
  d_bound : d≤2*s.size

private theorem derive {b η : ℝ} {l m₀ : ℕ} {s : CoreShape V}
    (hyp : CompletionHypotheses b η (2*l+1) m₀ d G s P)
    (hb : 0<b) (hl : 1≤l) (he : 0≤η) (eta_small : η≤min 1 (b/8))
    (hm : 0<s.size) (large : 1≤b/4*s.size)
    (left_nonempty : (leftShore s).Nonempty) (right_nonempty : (rightShore s).Nonempty)
    (cover : leftShore s ∪ rightShore s=univ)
    (aCard : (leftShore s).card≤s.size) (bCard : (rightShore s).card≤s.size)
    (acrossA : ∀ v∈leftShore s, ∀ w, G.Adj v w → w∈rightShore s)
    (acrossB : ∀ v∈rightShore s, ∀ w, G.Adj v w → w∈leftShore s)
    (adm : ∀ a∈leftShore s, ∀ b'∈rightShore s, s.admissible a b')
    (missingA : ∀ c, ((leftShore s).filter (fun v => c∉P v)).card≤η*s.size)
    (missingB : ∀ c, ((rightShore s).filter (fun v => c∉P v)).card≤η*s.size) :
    ∃ gain h, Frame G P s (b/4) η l gain h := by
  let m := s.size
  let A := leftShore s
  let B := rightShore s
  let h := ⌊2*η*(m:ℝ)⌋₊
  let gain := ⌈b/4*(m:ℝ)⌉₊
  have hf : (h:ℝ)≤2*η*m := Nat.floor_le (by positivity)
  have gceil : b/4*(m:ℝ)≤gain := Nat.le_ceil _
  have gs : (gain:ℝ)<b/4*m+1 := Nat.ceil_lt_add_one (by positivity)
  have etab := eta_small.trans (min_le_right 1 (b/8))
  have ηm : η*m≤2*η*m := by nlinarith [mul_nonneg he (Nat.cast_nonneg m)]
  have etam : η*m≤b/8*m := mul_le_mul_of_nonneg_right etab (Nat.cast_nonneg _)
  have combined : (gain:ℝ)+h≤b*m := by dsimp only [m] at *; linarith
  have inOne (v : V) : v∈A ∨ v∈B := mem_union.mp (cover.symm ▸ mem_univ v)
  have nbs (S : Finset V) (v : V) (inc : ∀ w, G.Adj v w → w∈S) :
      S.filter (G.Adj v)=G.neighborFinset v := by
    ext w
    simp only [mem_filter,mem_neighborFinset]
    exact ⟨And.right,fun h => ⟨inc _ h,h⟩⟩
  have degA (v) (hv : v∈A) : (B.filter (G.Adj v)).card=G.degree v := by rw [nbs _ v (acrossA v hv),card_neighborFinset_eq_degree]
  have degB (v) (hv : v∈B) : (A.filter (G.Adj v)).card=G.degree v := by rw [nbs _ v (acrossB v hv),card_neighborFinset_eq_degree]
  have da (v) (hv : v∈A) : G.degree v≤B.card := (degA v hv) ▸ card_le_card (filter_subset _ _)
  have db (v) (hv : v∈B) : G.degree v≤A.card := (degB v hv) ▸ card_le_card (filter_subset _ _)
  have maxdeg (v) : G.degree v≤m := (inOne v).elim (fun h => (da v h).trans bCard) (fun h => (db v h).trans aCard)
  obtain ⟨a0,ha0⟩ := left_nonempty
  obtain ⟨b0,hb0⟩ := right_nonempty
  have full (a) (ha : a∈A) (z) (hz : z∈B) : b*(m:ℝ)^(2*l)≤((G.finsetWalkLength (2*l+1) a z).card:ℝ) := by
    simpa only [Nat.add_sub_cancel] using hyp.walks a z (adm _ ha _ hz)
  have many (v : V) : ∃ w, b*(m:ℝ)^((2*l-1)+1)≤((G.finsetWalkLength ((2*l-1)+2) v w).card:ℝ) := by
    rw [show 2*l-1+1=2*l by omega,show 2*l-1+2=2*l+1 by omega]
    rcases inOne v with ha|hb
    · exact ⟨b0,full v ha b0 hb0⟩
    · exact ⟨a0,by rw [reverse_count]; exact full a0 ha0 v hb⟩
  have minDegree (v) := degree_ge_of_many_walks G m hm maxdeg (2*l-1) b many v
  have intMin (v) : gain+h≤G.degree v := by exact_mod_cast combined.trans (minDegree v)
  have minPalette (v) : gain≤((univ : Finset (Fin d)).filter (fun c => c∈P v)).card := by
    rw [show (univ.filter (fun c => c∈P v))=P v from by ext c; simp,hyp.rowSize]
    exact (Nat.le_add_right _ _).trans (intMin v)
  have localMiss (S : Finset V) (bounds : ∀ c, ((S.filter (fun v => c∉P v)).card:ℝ)≤η*m) (c : Fin d) :
      (S.filter (fun v => c∉P v)).card≤h := Nat.le_floor ((bounds c).trans ηm)
  have den := density G P A B univ gain h ((intMin b0).trans (db b0 hb0)) ((intMin a0).trans (da a0 ha0))
    (fun v hv => by rw [degA v hv]; exact intMin v) (fun v hv => by rw [degB v hv]; exact intMin v)
    (fun v _ => minPalette v) (fun v _ => minPalette v) (fun c _ => localMiss _ missingA c) (fun c _ => localMiss _ missingB c)
  have row (v) : (P v)ᶜ.card≤h := by
    rw [card_compl,Fintype.card_fin]
    exact Nat.le_floor ((hyp.rowMissing v).trans ηm)
  have missing (c : Fin d) : (univ.filter (fun v => c∉P v)).card≤h := by
    rw [←cover,filter_union]
    apply Nat.le_floor
    calc
      _ ≤ ((A.filter (fun v => c∉P v)).card:ℝ)+((B.filter (fun v => c∉P v)).card:ℝ) := by exact_mod_cast card_union_le _ _
      _ ≤ η*m+η*m := add_le_add (missingA c) (missingB c)
      _ = _ := by ring
  have paletteMax : (P a0).card≤d := by simpa only [Fintype.card_fin] using card_le_univ (P a0)
  have cols : b/4*m≤(d:ℝ) := by
    have bound : G.degree a0≤d := hyp.rowSize a0 ▸ paletteMax
    exact gceil.trans ((show (gain:ℝ)≤G.degree a0 by exact_mod_cast (Nat.le_add_right gain h).trans (intMin a0)).trans
      (by exact_mod_cast bound))
  have oldOrder : Fintype.card V≤2*m := by
    rw [←card_univ,←cover]
    exact (card_union_le _ _).trans (by omega)
  have diff : d-(P a0).card≤m := by
    have upper : η*m≤(m:ℝ) := by simpa only [one_mul] using mul_le_mul_of_nonneg_right (eta_small.trans (min_le_left _ _)) (Nat.cast_nonneg m)
    exact_mod_cast (hyp.rowMissing a0).trans upper
  have paletteBound : (P a0).card≤m := hyp.rowSize a0 ▸ maxdeg a0
  refine ⟨gain,h,cols,gceil,hf,row,missing,maxdeg,?_,den,oldOrder,by omega⟩
  intro a ha z hz _
  exact (mul_le_mul_of_nonneg_right (show b/4≤b by linarith) (by positivity)).trans (full a ha z hz)

theorem frame {b η : ℝ} {l m₀ : ℕ} {s : CoreShape V}
    (hyp : CompletionHypotheses b η (2*l+1) m₀ d G s P)
    (hb : 0<b) (hl : 1≤l) (he : 0≤η) (eta_small : η≤min (1/2) (b/8))
    (hm : 0<s.size) (large : 1≤b/4*s.size) : ∃ gain h, Frame G P s (b/4) η l gain h := by
  have ηone := eta_small.trans (min_le_left (1/2) (b/8))
  have eweak : η≤min 1 (b/8) := le_min (by linarith) (eta_small.trans (min_le_right _ _))
  cases s with
  | ordinary =>
    have inh : (univ : Finset V).Nonempty := card_pos.mp (by simpa [CoreShape.size] using hm)
    have miss (c : Fin d) : (((univ : Finset V).filter (fun v => c∉P v)).card:ℝ)≤η*CoreShape.size (.ordinary (V:=V)) := by
      rw [missing_eq]
      exact (hyp.columns c).2
    exact derive G P hyp hb hl he eweak hm large inh inh (by simp [leftShore,rightShore])
      (by simp [leftShore,CoreShape.size]) (by simp [rightShore,CoreShape.size])
      (fun _ _ _ _ => mem_univ _) (fun _ _ _ _ => mem_univ _) (fun _ _ _ _ => trivial) miss miss
  | bipartite A B =>
    obtain ⟨dis,cover,across⟩ := hyp.shape
    let m := max A.card B.card
    let c : Fin d := ⟨0,hyp.positive⟩
    have nonempty : A.Nonempty ∧ B.Nonempty := by
      have cnt := hyp.columns c
      change CoreShape.requests P A c=CoreShape.requests P B c ∧
        ((A.card-CoreShape.requests P A c:ℕ):ℝ)≤η*m ∧ ((B.card-CoreShape.requests P B c:ℕ):ℝ)≤η*m at cnt
      have mp : (0:ℝ)<m := by exact_mod_cast hm
      have strict : η*m < (m:ℝ) := by nlinarith [mul_pos (show 0<1-η by linarith) mp]
      constructor
      · by_contra na
        have az : A=∅ := not_nonempty_iff_eq_empty.mp na
        have rA : CoreShape.requests P A c=0 := by simp [az,CoreShape.requests]
        have rB := cnt.1.symm.trans rA
        have bm : B.card=m := by simp [m,az]
        have bad := cnt.2.2
        rw [rB,Nat.sub_zero,bm] at bad
        linarith
      · by_contra nb
        have bz : B=∅ := not_nonempty_iff_eq_empty.mp nb
        have rB : CoreShape.requests P B c=0 := by simp [bz,CoreShape.requests]
        have rA := cnt.1.trans rB
        have am : A.card=m := by simp [m,bz]
        have bad := cnt.2.1
        rw [rA,Nat.sub_zero,am] at bad
        linarith
    exact derive G P hyp hb hl he eweak hm large nonempty.1 nonempty.2 cover (le_max_left _ _) (le_max_right _ _)
      (fun v hv w h => (across v w h).elim And.right (fun bad => (disjoint_left.mp dis hv bad.1).elim))
      (fun v hv w h => (across v w h).elim (fun bad => (disjoint_left.mp dis bad.1 hv).elim) And.right)
      (fun _ ha _ hb => ⟨ha,hb⟩)
      (fun c => by change ((A.filter (fun v => c∉P v)).card:ℝ)≤_; rw [missing_eq]; exact (hyp.columns c).2.1)
      (fun c => by change ((B.filter (fun v => c∉P v)).card:ℝ)≤_; rw [missing_eq]; exact (hyp.columns c).2.2)

end Overfull.PhysicalAbsorber
